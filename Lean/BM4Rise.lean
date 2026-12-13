/-
A section evaluated at first returns. Lean 4.36 with Std.
The four tags encode entries in B, L, H, J at a fixed node.
The target is the normalized word representation of BM4Names,
not an implementation of arbitrary higher-type generators.
-/
import BM4Names

namespace BM4Rise
open BM4CutWitness BM4Scan BM4Names

-- A stop stores an argument (its own section body at base m).
-- A show stores a relative level and has children at the same base.
inductive Form where
  | nil
  | stop (m t : Nat) (arg rest : Form)
  | showAt (k t : Nat) (cs rest : Form)
  deriving Repr

-- Substitute one block at a rise. Inside an argument that is
-- reopened its children are already at base b. Do not shift them.
def plug (b : Nat) : Form → Form
  | .nil => .nil
  | .stop a t arg rs =>
      if a = b then .showAt 0 t arg (plug b rs)
      else .stop a t arg (plug b rs)
  | .showAt k t cs rs => .showAt (k+1) t (plug b cs) (plug b rs)

inductive Tag where
  | old (m j : Nat)
  | same (j : Nat)
  | rise (j : Nat)
  | next

def route (b i a j : Nat) : Tag :=
  if a < b then .old a j
  else if a = b then .same j
  else if j ≤ i then .rise j else .next

def applyTag (b i : Nat) (x y : Form) : Tag → Form
  | .old a j => .stop a j x y
  | .same j => .showAt 0 j x y
  | .rise j => .showAt 1 j (plug b x) y
  | .next => .showAt 1 (i+1) (plug b x) y

variable (m t : Nat → Nat)

def nested (b i : Nat) : Forest → Form
  | .nil => .nil
  | .node v cs rs =>
    applyTag b i (nested (m v) (t v) cs) (nested b i rs)
      (route b i (m v) (t v))

-- Local hypotheses for the tag calculation. They do not assert
-- admission, sorting, or any of the comparisons to be proved.
def edges (b i : Nat) : Forest → Prop
  | .nil => True
  | .node v cs rs =>
    m v ≤ b+1 ∧ (m v = b → t v ≤ i) ∧ (m v = b+1 → t v ≤ i+1) ∧
    edges (m v) (t v) cs ∧ edges b i rs

-- Direct ordinary opening. There is no tag or substitution here.
def view (b : Nat) : Forest → Form
  | .nil => .nil
  | .node v cs rs =>
    if m v < b then .stop (m v) (t v) (view (m v) cs) (view b rs)
    else .showAt (m v-b) (t v) (view b cs) (view b rs)

theorem oneBlock (b : Nat) (f : Forest) :
    plug b (view m t (b+1) f) = view m t b f := by
  induction f with
  | nil => rfl
  | node v cs rs hc hr =>
    rcases Nat.lt_trichotomy (m v) b with h|h|h
    · simp [view,plug,h,show m v < b+1 by omega,show m v ≠ b by omega,hr]
    · simp [view,plug,h,hr]
    · simp [view,plug,show ¬m v < b+1 by omega,show ¬m v < b by omega,
        hc,hr,show m v-(b+1)+1 = m v-b by omega]

theorem evaluateNested (b i : Nat) (f : Forest) (ok : edges m t b i f) :
    nested m t b i f = view m t b f := by
  induction f generalizing b i with
  | nil => rfl
  | node v cs rs hc hr =>
    obtain ⟨le,_,up,hc',hr'⟩ := ok
    rw [nested,hc _ _ hc',hr _ _ hr',route,view]
    rcases Nat.lt_trichotomy (m v) b with h|h|h
    · simp [h,applyTag]
    · simp [h,applyTag]
    · have a : m v = b+1 := by omega
      have l := up a
      by_cases k : t v ≤ i
      · simp [a,k,show ¬b+1 < b by omega,applyTag,oneBlock]
      · simp [a,show ¬b+1 < b by omega,show ¬i+1 ≤ i by omega,applyTag,oneBlock,show t v = i+1 by omega]

def pre (d : Nat) : Forest → Word
  | .nil => []
  | .node v cs rs => (d,m v,t v) :: (pre (d+1) cs ++ pre d rs)

-- Reconstruct the original tree using only the section data.
def unfoldAt (b d : Nat) : Form → Word
  | .nil => []
  | .stop a j arg rs =>
    (d,a,j) :: (unfoldAt a (d+1) arg ++ unfoldAt b d rs)
  | .showAt k j cs rs =>
    (d,b+k,j) :: (unfoldAt b (d+1) cs ++ unfoldAt b d rs)

theorem original (b d : Nat) (f : Forest) :
    unfoldAt b d (view m t b f) = pre m t d f := by
  induction f generalizing b d with
  | nil => rfl
  | node v cs rs hc hr =>
    rw [view]; split
    · simp [unfoldAt,hc,hr,pre]
    · rename_i h
      simp [unfoldAt,hc,hr,pre,Nat.add_sub_of_le (Nat.le_of_not_gt h)]

def emit (d : Nat) : Form → RawBody
  | .nil => []
  | .stop a j arg rs =>
    .exit d a ([j] :: flat (unfoldAt a 1 arg)) :: emit d rs
  | .showAt k j cs rs =>
    .node d k j :: (emit (d+1) cs ++ emit d rs)

def key (q : Branch) : Key :=
  [m q.1] :: [t q.1] :: flat (pre m t 1 q.2)

-- Before sorting and removing duplicates: exact order and multiplicity.
theorem returnList (b d : Nat) (f : Forest) :
    args ((emit d (view m t (b+1) f)).map (classify b)) =
    (returns m b f).map (key m t) := by
  unfold args
  induction f generalizing d with
  | nil => rfl
  | node v cs rs hc hr =>
    rcases Nat.lt_trichotomy (m v) b with h|h|h
    · simp only [view,show m v < b+1 by omega,ite_true,emit,List.map_cons,
        classify,h,List.filterMap_cons,arg,returns,List.nil_append]
      exact hr d
    · simp only [view,h,Nat.lt_succ_self,ite_true,emit,List.map_cons,
        classify,Nat.lt_irrefl,ite_false,List.filterMap_cons,arg,returns,
        List.cons_append,List.nil_append,original,key]
      simp only [hr]
    · simp only [view,show ¬m v < b+1 by omega,ite_false,emit,List.map_cons,
        classify,List.filterMap_cons,arg,returns,show ¬m v < b by omega,
        show m v ≠ b by omega,List.map_append,List.filterMap_append,hc,hr]

-- Preorder bookkeeping. The next column after a whole forest
-- at depth d, if present, must have smaller depth.
def ends (d : Nat) (ys : Word) : Prop :=
  ∀ c cs, ys = c::cs → c.1 < d

theorem afterChildren (d : Nat) (rs : Forest) (ys : Word) (e : ends d ys) :
    ends (d+1) (pre m t d rs ++ ys) := by
  intro c cs h
  cases rs with
  | nil => exact Nat.lt_succ_of_lt (e c cs h)
  | node v xs zs =>
    simp [pre] at h
    rw [← h.1]; simp

theorem deep (d k : Nat) (f : Forest) (h : d < k) :
    ∀ x ∈ pre m t k f, d < x.1 := by
  induction f generalizing k with
  | nil => simp [pre]
  | node v cs rs hc hr =>
    intro x hx
    simp only [pre,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl|a|a
    · exact h
    · exact hc _ (by omega) _ a
    · exact hr _ h _ a

theorem flatAppend (xs ys : Word) : flat (xs ++ ys) = flat xs ++ flat ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [flat,ih]

theorem rebase (d k : Nat) (f : Forest) :
    (flat (pre m t (d+k) f)).map (lower d) = flat (pre m t k f) := by
  induction f generalizing k with
  | nil => rfl
  | node v cs rs hc hr =>
    simp [pre,flat,flatAppend,lower,hr,Nat.add_assoc,hc]

theorem wallPrefix (b d : Nat) (xs ys : Word)
    (h : ∀ x ∈ xs, d < x.1) (e : ends (d+1) ys) :
    mark b (wall d) (xs ++ ys) = flat xs ++ mark b clear ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons x ys =>
      obtain ⟨k,a,j⟩ := x
      have l : ¬d < k := Nat.not_lt_of_ge (Nat.le_of_lt_succ (e _ _ rfl))
      have r : push (wall d) k (decide (a < b)) =
          push clear k (decide (a < b)) := by
        funext q; unfold push wall clear; split <;> simp [l] <;> omega
      simp only [List.nil_append,flat,mark,r]
      simp [wall,clear,l]
  | cons x xs ih =>
    obtain ⟨k,a,j⟩ := x
    have l : d < k := h (k,a,j) (by simp)
    have r : push (wall d) k (decide (a < b)) = wall d := by
      funext q; unfold push wall; split <;> simp [l] <;> omega
    simp only [List.cons_append,mark,r,flat,ih (fun x hx => h _ (by simp [hx]))]
    simp [wall,l]

theorem boundary (b d : Nat) (xs ys : Word)
    (h : ∀ x ∈ xs, d < x.1) (e : ends (d+1) ys) :
    inside d (mark b (wall d) (xs ++ ys)) = (flat xs).map (lower d) ∧
    rest d (mark b (wall d) (xs ++ ys)) = mark b clear ys := by
  rw [wallPrefix b d xs ys h e]
  unfold inside rest
  induction xs with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons x ys =>
      obtain ⟨k,a,j⟩ := x
      have l : ¬d < k := Nat.not_lt_of_ge (Nat.le_of_lt_succ (e _ _ rfl))
      by_cases g : a < b <;> simp [flat,mark,clear,g,deeper,l]
  | cons x xs ih =>
    obtain ⟨k,a,j⟩ := x
    have l : d < k := h (k,a,j) (by simp)
    obtain ⟨u,v⟩ := ih (fun x hx => h _ (by simp [hx]))
    simp [flat,deeper,l,u,v]

theorem packView (b d : Nat) (f : Forest) (ys : Word) (e : ends d ys) :
    pack (mark b clear (pre m t d f ++ ys)) =
      emit d (view m t b f) ++ pack (mark b clear ys) := by
  induction f generalizing d ys with
  | nil => rfl
  | node v cs rs hc hr =>
    have a := afterChildren m t d rs ys e
    have s := hr d ys e
    simp only [pre,List.cons_append,List.append_assoc,view]
    by_cases h : m v < b
    · have l : push clear d (decide (m v < b)) = wall d := by
        funext k; simp [push,wall,clear,h]
      obtain ⟨i,r⟩ := boundary b d _ _ (deep m t d (d+1) cs (by omega)) a
      rw [rebase m t d 1 cs] at i
      rw [mark,l]
      simp only [h,decide_true,Bool.true_or,ite_true,pack,i,r,s,emit,original,List.cons_append]
    · have l : push clear d (decide (m v < b)) = clear := by
        funext k; simp [push,clear,h]
      rw [mark,l]
      have g : clear d = false := rfl
      simp only [h,decide_false,g,Bool.false_or,Bool.false_eq_true,ite_false,pack,
        hc (d+1) _ a,s,emit,List.cons_append,List.append_assoc]

-- Match a numbered child forest with the complete interval
-- read by the flat checker, including the first excluded column.
structure Complete (w : Word) (v : Nat) (f : Forest) : Prop where
  shape : numbered (depth w) (v+1) (depth w v+1) f
  fits : v+1+size f ≤ w.length
  last : v+1+size f < w.length → depth w (v+1+size f) ≤ depth w v

def indices : Forest → List Nat
  | .nil => []
  | .node v cs rs => v :: (indices cs ++ indices rs)

theorem indexRange (w : Word) (n d : Nat) (f : Forest)
    (ok : numbered (depth w) n d f) :
    indices f = List.range' n (size f) := by
  induction f generalizing n d with
  | nil => rfl
  | node v cs rs hc hr =>
    obtain ⟨rfl,_,a,c⟩ := ok
    rw [size,indices,hc _ _ a,hr _ _ c,List.range'_append_1,
      show 1+size cs+size rs = size cs+size rs+1 by omega,List.range'_succ]

theorem preCells (w : Word) (v n d : Nat) (f : Forest)
    (ok : numbered (depth w) n (depth w v+d) f) :
    (indices f).map (rel w v) = pre (level w) (colour w) d f := by
  induction f generalizing n d with
  | nil => rfl
  | node j cs rs hc hr =>
    obtain ⟨rfl,h,a,c⟩ := ok
    rw [Nat.add_assoc] at a
    rw [indices,List.map_cons,List.map_append,hc _ _ a,hr _ _ c,pre]
    simp [rel,h]

theorem interval (w : Word) (v : Nat) (f : Forest) (ok : Complete w v f) :
    subtree w v = v :: indices f := by
  let p := fun j => j == v || decide (depth w v < depth w j)
  have h : ∀ j ∈ indices f, p j = true := by
    intro j hj
    have d := deep (level w) (colour w) 0 1 f (by omega)
      (rel w v j) (by rw [← preCells w v (v+1) 1 f ok.shape]; exact List.mem_map_of_mem hj)
    simp [rel] at d
    simp [p]; omega
  have len := ok.fits
  let n := v+1+size f
  have stop : (List.range' n (w.length-n)).takeWhile p = [] := by
    cases a : w.length-n with
    | zero => rfl
    | succ k =>
      have l : n < w.length := by omega
      have g : depth w n ≤ depth w v := ok.last l
      rw [List.range'_succ,List.takeWhile_cons]
      simp [p,show n ≠ v by unfold n; omega,Nat.not_lt_of_ge g]
  unfold subtree
  rw [List.range_eq_range',List.drop_range']
  simp only [Nat.mul_one,Nat.zero_add]
  rw [show w.length-v = (size f + (w.length-n))+1 by unfold n; omega,
    List.range'_succ,← List.range'_append_1,← indexRange _ _ _ _ ok.shape]
  change (v :: (indices f ++ List.range' n (w.length-n))).takeWhile p = _
  rw [List.takeWhile_cons,List.takeWhile_append_of_pos h,stop]
  simp [p]

def headForm (w : Word) (v : Nat) (f : Forest) :=
  Form.showAt 0 (colour w v)
    (nested (level w) (colour w) (level w v) (colour w v) f) .nil

theorem realised (w : Word) (v : Nat) (f : Forest) (ok : Complete w v f)
    (law : edges (level w) (colour w) (level w v) (colour w v) f) :
    emit 0 (headForm w v f) = body w v := by
  have a : cells w v = pre (level w) (colour w) 0 (.node v f .nil) := by
    rw [cells,interval w v f ok,List.map_cons,preCells w v (v+1) 1 f ok.shape]
    simp [rel,pre]
  have e := packView (level w) (colour w) (level w v) 0 (.node v f .nil) []
    (by intro x xs h; contradiction)
  rw [body,normRead,a]
  simp [view,pack,mark] at e
  rw [headForm,evaluateNested _ _ _ _ _ law]
  exact e.symm

-- Recover the four possible tags from the actual Boolean tests.
variable {w : Word} {strict : Bool}

theorem firstRead (v : Nat) (hv : v < w.length) :
    ∃ ys, read w v false false = [0,0,level w v,colour w v] :: ys := by
  unfold BM4CutWitness.read subtree
  rw [List.drop_eq_getElem_cons (by simpa using hv),List.getElem_range,
    List.takeWhile_cons]
  simp

theorem tieBound (v u : Nat) (hv : v < w.length) (hu : u < w.length)
    (e : level w u = level w v) (g : BM4CutWitness.guard w v u false = true) :
    colour w v ≤ colour w u := by
  obtain ⟨xs,a⟩ := firstRead v hv
  obtain ⟨ys,b⟩ := firstRead u hu
  apply Classical.byContradiction; intro h
  have gt := Nat.compare_eq_gt.mpr (Nat.lt_of_not_ge h)
  simp [BM4CutWitness.guard,e,a,b,gt] at g

theorem edgeLaw (good : accepted w strict = true)
    (v u : Nat) (hv : v < w.length) (hu : u < w.length)
    (above : bottom w v = u :: bottom w u) :
    level w v ≤ level w u + 1 ∧
    (level w v = level w u → colour w v ≤ colour w u) ∧
    (level w v = level w u+1 → colour w v ≤ colour w u+1) := by
  have h := List.all_eq_true.mp good v (List.mem_range.mpr hv)
  unfold checkAt at h
  simp only [Bool.and_eq_true] at h
  have a := h.1.1.1.1.2
  have c := h.1.1.1.2
  have k := h.1.2
  simp [above] at a
  refine ⟨a.2,?_,?_⟩
  · intro e
    simp [above,minima,e] at k
    exact tieBound v u hv hu e.symm k
  · intro e
    simp [middle,above,minima,e] at c
    exact c

theorem startAt (w : Word) (u : Nat) :
    before (depth w) (u+1) (depth w u+1) = u :: bottom w u := by
  rw [beforeStep,ite_eq_left (by omega)]
  rfl

theorem legal (good : accepted w strict = true) (u n : Nat)
    (f : Forest) (hu : u < w.length)
    (ok : numbered (depth w) n (depth w u+1) f)
    (len : n + size f ≤ w.length)
    (initial : before (depth w) n (depth w u+1) = u :: bottom w u) :
    edges (level w) (colour w) (level w u) (colour w u) f := by
  induction f generalizing u n with
  | nil => trivial
  | node v cs rs hc hr =>
    obtain ⟨rfl,d,a,b⟩ := ok
    rw [size] at len
    have hv : v < w.length := by omega
    have p : bottom w v = u :: bottom w u := by
      change before (depth w) v (depth w v) = _
      rw [d,initial]
    obtain ⟨x,y,z⟩ := edgeLaw good v u hv hu p
    have r := skipBlock (depth w) cs _ _ (depth w u+1) a (by omega)
    rw [beforeStep,d,ite_eq_right (by omega),initial] at r
    rw [← d] at a
    exact ⟨x,y,z,hc v _ hv a (by omega) (startAt w v),
      hr u _ hu b (by omega) r⟩

theorem sectionBody (good : accepted w strict = true)
    (v : Nat) (f : Forest) (ok : Complete w v f) :
    emit 0 (headForm w v f) = body w v :=
  realised w v f ok (legal good v _ f (by have := ok.fits; omega)
    ok.shape ok.fits (startAt w v))

-- No supplied forest is needed. Parse until the first column
-- of depth strictly below the requested one.
def parse (w : Word) (n d : Nat) : Nat → Forest
  | 0 => .nil
  | k+1 =>
    if n < w.length ∧ d ≤ depth w n then
      let cs := parse w (n+1) (d+1) k
      .node n cs (parse w (n+1+size cs) d k)
    else .nil

theorem unitDepth (good : accepted w strict = true)
    (n : Nat) (hn : n+1 < w.length) :
    depth w (n+1) ≤ depth w n + 1 := by
  by_cases e : depth w n < depth w (n+1)
  · have a := List.all_eq_true.mp good (n+1) (List.mem_range.mpr hn)
    unfold checkAt at a
    simp only [Bool.and_eq_true] at a
    have h := a.1.1.1.1.2
    have b : bottom w (n+1) = n :: bottom w n := by
      change before (depth w) (n+1) (depth w (n+1)) = _
      rw [beforeStep,ite_eq_left e]; rfl
    simp [b] at h
    exact Nat.le_of_eq h.1
  · omega

theorem parseSpec (good : accepted w strict = true) (n d k : Nat)
    (hn : n ≤ w.length) (fuel : w.length ≤ n+k)
    (init : n < w.length → depth w n ≤ d) :
    let f := parse w n d k
    numbered (depth w) n d f ∧ n + size f ≤ w.length ∧
    (n + size f < w.length → depth w (n+size f) < d) := by
  induction k generalizing n d with
  | zero =>
    simp only [parse,numbered,size,Nat.add_zero]
    exact ⟨trivial,hn,by omega⟩
  | succ k ih =>
    rw [parse]
    split
    · rename_i h
      have e := Nat.le_antisymm (init h.1) h.2
      obtain ⟨a,b,c⟩ := ih (n+1) (d+1) (by omega) (by omega)
        (fun l => by have := unitDepth good n l; omega)
      obtain ⟨r,s,t'⟩ := ih (n+1+size (parse w (n+1) (d+1) k)) d b
        (by omega) (fun l => Nat.le_of_lt_succ (c l))
      simp only [numbered,size,← Nat.add_assoc]
      exact ⟨⟨trivial,e,a,r⟩,s,t'⟩
    · simp only [numbered,size,Nat.add_zero]
      exact ⟨trivial,hn,by omega⟩

def children (w : Word) (v : Nat) :=
  parse w (v+1) (depth w v+1) (w.length-(v+1))

theorem complete (good : accepted w strict = true) (v : Nat) (hv : v < w.length) :
    Complete w v (children w v) := by
  obtain ⟨a,b,c⟩ := parseSpec good (v+1) (depth w v+1) (w.length-(v+1))
    hv (by omega) (unitDepth good v)
  exact ⟨a,b,fun l => Nat.le_of_lt_succ (c l)⟩

def actual (w : Word) (v : Nat) :=
  emit 0 (headForm w v (children w v))

theorem exactBody (good : accepted w strict = true) (v : Nat) (hv : v < w.length) :
    actual w v = body w v :=
  sectionBody good v _ (complete good v hv)

theorem riseArguments (good : accepted w strict = true) (v b : Nat)
    (hv : v < w.length) (rise : level w v = b+1) :
    args ((actual w v).map (classify b)) =
      (returns (level w) b (children w v)).map (key (level w) (colour w)) := by
  have ok := complete good v hv
  have e := legal good v _ _ hv ok.shape ok.fits (startAt w v)
  unfold actual headForm
  rw [evaluateNested _ _ _ _ _ e,rise]
  simp only [emit,List.append_nil,List.map_cons,classify]
  exact returnList _ _ _ _ _

theorem riseTuple (good : accepted w strict = true) (v b : Nat)
    (hv : v < w.length) (rise : level w v = b+1) :
    tuple ((body w v).map (classify b)) =
      places ((returns (level w) b (children w v)).map (key (level w) (colour w))) := by
  rw [tuple,← exactBody good v hv,riseArguments good v b hv rise]

-- A returned branch is a whole subtree, not a prefix ending
-- when the argument list happens to change.
theorem returnComplete (w : Word) (b n h : Nat) (f : Forest)
    (ok : numbered (depth w) n h f)
    (fits : n+size f ≤ w.length)
    (last : n+size f < w.length → depth w (n+size f) < h)
    (q : Branch) (hq : q ∈ returns (level w) b f) :
    Complete w q.1 q.2 := by
  induction f generalizing n h with
  | nil => simp [returns] at hq
  | node v cs rs hc hr =>
    obtain ⟨rfl,d,a,c⟩ := ok
    rw [size,← Nat.add_assoc,← Nat.add_assoc] at fits last
    have e : v+1+size cs < w.length → depth w (v+1+size cs) ≤ depth w v := by
      intro l
      cases rs with
      | nil =>
        simp only [size,Nat.add_zero] at last
        have := last l
        omega
      | node r x y =>
        obtain ⟨rfl,g,_,_⟩ := c
        omega
    rw [returns,List.mem_append] at hq
    rcases hq with mem|mem
    · split at mem
      · contradiction
      · split at mem
        · have eq := List.mem_singleton.mp mem
          subst q
          exact ⟨by rw [d]; exact a,by simp; omega,e⟩
        · exact hc _ _ a (by omega) (fun l => by have := e l; omega) mem
    · exact hr _ _ c fits last mem

theorem returnPath (b : Nat) (f : Forest) (q : Branch)
    (hq : q ∈ returns m b f) :
    m q.1 = b ∧ ∃ xs, (q.1,xs) ∈ paths f ∧ ∀ j ∈ xs, b < m j := by
  induction f with
  | nil => simp [returns] at hq
  | node v cs rs hc hr =>
    rw [returns,List.mem_append] at hq
    rcases hq with mem|mem
    · split at mem
      · contradiction
      · split at mem
        · rename_i e
          have eq := List.mem_singleton.mp mem
          subst q
          exact ⟨e,[],by simp [paths],by simp⟩
        · obtain ⟨e,xs,hx,ax⟩ := hc mem
          refine ⟨e,xs ++ [v],?_,?_⟩
          · rw [paths]
            exact List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨(q.1,xs),hx,rfl⟩))
          · intro j hj
            simp at hj
            rcases hj with h|rfl
            · exact ax _ h
            · omega
    · obtain ⟨e,xs,hx,ax⟩ := hr mem
      exact ⟨e,xs,by simp [paths,hx],ax⟩

theorem skipHigh (b : Nat) (xs ys : List Nat)
    (a : ∀ j ∈ xs, b < m j) :
    minima m true b (xs ++ ys) = minima m true b ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := a x (by simp)
    rw [List.cons_append,minima,ite_eq_right (by simp; omega)]
    exact ih (fun y hy => a _ (by simp [hy]))

theorem returnColour (good : accepted w strict = true)
    (u v : Nat) (hv : v < w.length)
    (par : bottom w v = u :: bottom w u)
    (rise : level w v = level w u+1)
    (q : Branch) (hq : q ∈ returns (level w) (level w u) (children w v)) :
    colour w q.1 ≤ colour w u := by
  have ok := complete good v hv
  obtain ⟨e,xs,hx,ax⟩ := returnPath _ _ _ _ hq
  obtain ⟨_,lt,_,p⟩ := ancestorPath _ _ _ _ ok.shape _ hx
  rw [startAt,par] at p
  have below := Nat.lt_of_lt_of_le lt ok.fits
  have hu : u < w.length := by
    have a : u ∈ bottom w v := by simp [par]
    exact Nat.lt_trans (beforeLt _ _ _ _ a) hv
  have h := List.all_eq_true.mp good q.1 (List.mem_range.mpr below)
  unfold checkAt at h
  simp only [Bool.and_eq_true] at h
  have k := h.1.2
  change bottom w q.1 = xs ++ v :: u :: bottom w u at p
  simp only [p,e,skipHigh _ _ xs _ ax] at k
  rw [minima,ite_eq_right (by simp [rise]),minima,
      ite_eq_left (by simp)] at k
  exact tieBound q.1 u below hu e.symm (by simpa [e] using k)

theorem keySign (p q : Branch) :
    compare (key m t p) (key m t q) =
      compare (flat (pre m t 0 (.node p.1 p.2 .nil)))
              (flat (pre m t 0 (.node q.1 q.2 .nil))) := by
  simp [key,pre,flat,Ordering.then_assoc]

theorem originalRead (q : Branch) (ok : Complete w q.1 q.2) :
    read w q.1 false false =
      flat (pre (level w) (colour w) 0 (.node q.1 q.2 .nil)) := by
  rw [flatRead,cells,interval w _ _ ok,List.map_cons,preCells w _ _ 1 _ ok.shape]
  simp [rel,pre]

def inst (w : Word) (b v : Nat) := (actual w v).map (classify b)
def nameAt (w : Word) (b v : Nat) := abstractBody (inst w b v)

-- The two sides can occur in different trees and different
-- words. Only the old/fresh cut is shared.
theorem pairSign {z : Word} {mode : Bool}
    (good : accepted w strict = true) (other : accepted z mode = true)
    (b v j : Nat) (hv : v < w.length) (hj : j < z.length) :
    reads (nameAt w b v) (nameAt z b j)
      (compressed (inst w b v) (inst z b j)) =
      compare (read w v true false) (read z j true false) := by
  unfold nameAt inst
  rw [exactBody good _ hv,exactBody other _ hj]
  exact (commonCut b (body w v) (body z j)).trans
    (packSign _ _ (readGood _ _ _ _) (readGood _ _ _ _))

theorem returnOrder {z : Word} {mode : Bool}
    (good : accepted w strict = true) (other : accepted z mode = true)
    (b v j : Nat) (hv : v < w.length) (hj : j < z.length)
    (p q : Branch) (hp : p ∈ returns (level w) b (children w v))
    (hq : q ∈ returns (level z) b (children z j)) :
    reads (nameAt w b p.1) (nameAt z b q.1)
      (compressed (inst w b p.1) (inst z b q.1)) =
    compare (key (level w) (colour w) p) (key (level z) (colour z) q) := by
  have x := complete good v hv
  have y := complete other j hj
  have a := returnComplete w _ _ _ _ x.shape x.fits
    (fun h => Nat.lt_succ_of_le (x.last h)) p hp
  have c := returnComplete z _ _ _ _ y.shape y.fits
    (fun h => Nat.lt_succ_of_le (y.last h)) q hq
  have l := (returnPath _ _ _ _ hp).1
  have r := (returnPath _ _ _ _ hq).1
  rw [pairSign good other b _ _ (by have := a.fits; omega)
      (by have := c.fits; omega),normRead,normRead,l,r,equalBase,
      ← flatRead,← flatRead,originalRead p a,originalRead q c]
  simp [key,pre,flat,Ordering.then_assoc]

theorem opening (good : accepted w strict = true)
    (u : Nat) (hu : u < w.length) (s : Symbol)
    (used : s ∈ support (level w) (colour w) (nameAt w (level w u)) u (children w u)) :
    passes s (nameAt w (level w u) u) = true := by
  have a := complete good u hu
  obtain ⟨v,hv,rfl⟩ :=
    (intervalSupport _ _ _ _ a.shape a.fits s).mp used
  have h := Nat.lt_of_lt_of_le hv.2.1 a.fits
  have e (k : Nat) (hk : k < w.length) :
      nameAt w (level w u) k = nu w u k := by
    unfold nameAt inst
    rw [exactBody good k hk]
    rfl
  rw [e v h,e u hu]
  apply passesAll w u _ a.shape a.fits strict good
  exact (concreteSupport w u _ a.shape a.fits _).mpr ⟨v,hv,rfl⟩

-- Reabstract an already normalized symbol over a smaller old
-- block. This calculation sees only its code, not the values
-- originally placed in its fresh slots.
def expose (a : Nat) : Cell Nat → Option Key
  | .old _ ([k]::x) => if a ≤ k then some ([k]::x) else none
  | _ => none

def earlier (a : Nat) (s : Symbol) := places (s.code.filterMap (expose a))

def insertBefore (xs : List Key) : Cell Nat → Cell Nat
  | .old d x => if x ∈ xs then .slot d (xs.idxOf x) else .old d x
  | .slot d j => .slot d (j + xs.length)
  | .node d k t => .node d k t

def extend (a : Nat) (s : Symbol) : Symbol :=
  ⟨(earlier a s).length + s.arity,s.code.map (insertBefore (earlier a s))⟩

def names (a : Nat) (r : RawBody) := tuple (r.map (classify a))

theorem memNames (a : Nat) (r : RawBody) (x : Key) :
    x ∈ names a r ↔
      ∃ d k y, Raw.exit d k y ∈ r ∧ a ≤ k ∧ [k]::y = x := by
  unfold names tuple
  rw [places_mem,memArg]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨c,hc,e⟩ := List.mem_map.mp h
    cases c with
    | node => contradiction
    | exit j k y =>
      rw [classify] at e
      split at e
      · contradiction
      · exact ⟨j,k,y,hc,by omega,by injection e⟩
  · rintro ⟨d,k,y,h,l,rfl⟩
    exact ⟨d,List.mem_map.mpr ⟨_,h,by simp [classify,Nat.not_lt_of_ge l]⟩⟩

theorem memEarlier (a b : Nat) (r : RawBody) (x : Key) :
    x ∈ earlier a (symbol b r) ↔
      ∃ d k y, Raw.exit d k y ∈ r ∧ a ≤ k ∧ k < b ∧ [k]::y = x := by
  simp only [earlier,symbol,abstractBody,places_mem,List.mem_filterMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨_,⟨c,hc,rfl⟩,rfl⟩,e⟩
    cases c with
    | node => contradiction
    | exit d k y =>
      rw [classify] at e
      split at e
      · rename_i h
        simp [change,expose] at e
        exact ⟨d,k,y,hc,e.1,h,e.2⟩
      · contradiction
  · rintro ⟨d,k,y,h,l,g,rfl⟩
    exact ⟨_,⟨_,⟨_,h,rfl⟩,rfl⟩,by simp [classify,g,change,expose,l]⟩

theorem orderedBlocks (a b : Nat) (r : RawBody) (x y : Key)
    (hx : x ∈ earlier a (symbol b r)) (hy : y ∈ names b r) :
    compare x y = .lt := by
  obtain ⟨_,k,_,_,_,g,rfl⟩ := (memEarlier _ _ _ _).mp hx
  obtain ⟨_,l,_,_,h,rfl⟩ := (memNames _ _ _).mp hy
  exact below _ _ _ _ (by omega)

theorem splitTuple (a b : Nat) (h : a ≤ b) (r : RawBody) :
    names a r = earlier a (symbol b r) ++ names b r := by
  apply sortedAs
  · rw [List.nodup_append]
    refine ⟨places_nd _,places_nd _,?_⟩
    intro x hx y hy e
    have z := orderedBlocks a b r x y hx hy
    simp [e] at z
  · rw [List.pairwise_append]
    refine ⟨sorted _,sorted _,?_⟩
    intro x hx y hy
    unfold leKey
    rw [orderedBlocks a b r x y hx hy]; rfl
  · intro x
    rw [← places_mem]
    change x ∈ names a r ↔ _
    rw [List.mem_append,memNames,memEarlier,memNames]
    constructor
    · rintro ⟨d,k,y,hc,l,e⟩
      by_cases g : k < b
      · exact .inl ⟨d,k,y,hc,l,g,e⟩
      · exact .inr ⟨d,k,y,hc,by omega,e⟩
    · rintro (⟨d,k,y,hc,l,_,e⟩|⟨d,k,y,hc,l,e⟩)
      · exact ⟨d,k,y,hc,l,e⟩
      · exact ⟨d,k,y,hc,by omega,e⟩

theorem staged (a b : Nat) (h : a ≤ b) (r : RawBody) :
    extend a (symbol b r) = symbol a r := by
  change Symbol.mk ((earlier a (symbol b r)).length + (names b r).length)
    (((r.map (classify b)).map (change (names b r).idxOf)).map
      (insertBefore (earlier a (symbol b r)))) =
    Symbol.mk (names a r).length ((r.map (classify a)).map (change (names a r).idxOf))
  rw [splitTuple a b h,List.length_append,List.map_map,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  cases c with
  | node => rfl
  | exit d k y =>
    have e : [k]::y ∈ earlier a (symbol b r) ↔ a ≤ k ∧ k < b := by
      rw [memEarlier]
      constructor
      · rintro ⟨_,l,_,_,x,z,g⟩
        simp at g
        omega
      · exact fun hz => ⟨d,k,y,hc,hz.1,hz.2,rfl⟩
    by_cases g : k < a
    · simp [classify,g,show k < b by omega,change,insertBefore,e,show ¬a ≤ k by omega]
    · by_cases j : k < b
      · simp [classify,g,j,change,insertBefore,e,show a ≤ k by omega,List.idxOf_append]
      · simp [classify,g,j,change,insertBefore,e,List.idxOf_append]

-- Assemble the section starting with a known local symbol.
-- A drop from b to the earlier cut a adds exactly the used
-- intervening arguments in front of the current return block.
structure Call where
  head : Symbol
  values : List Key

def assemble (a b : Nat) (r : RawBody) (tail : List Key) : Call :=
  let s := symbol b r
  ⟨extend a s, earlier a s ++ tail⟩

def localCall (w : Word) (a b v : Nat) : Call :=
  let tail := if b < level w v then
      places ((returns (level w) b (children w v)).map (key (level w) (colour w)))
    else []
  assemble a b (actual w v) tail

theorem localExact (good : accepted w strict = true)
    (a b v : Nat) (h : a ≤ b) (hv : v < w.length)
    (step : level w v = b ∨ level w v = b+1) :
    localCall w a b v = ⟨symbol a (body w v),names a (body w v)⟩ := by
  unfold localCall assemble
  simp only [exactBody good v hv,staged a b h,splitTuple a b h]
  rcases step with e|e
  · have l : names b (body w v) = [] := by
      rw [← e]
      simp only [names,tuple,body,normRead,closed]
      simp [places,unique]
    rw [l,e]
    simp
  · have l := riseTuple good v b hv e
    unfold names
    rw [l,ite_eq_left (show b < level w v by omega)]

def compareCalls (x y : Call) :=
  reads x.head y.head (joint (atKey x.values) (atKey y.values))

theorem assembledSign {z : Word} {mode : Bool}
    (good : accepted w strict = true) (other : accepted z mode = true)
    (a b c v j : Nat) (h : a ≤ b) (k : a ≤ c)
    (hv : v < w.length) (hj : j < z.length)
    (l : level w v = b ∨ level w v = b+1)
    (r : level z j = c ∨ level z j = c+1) :
    compareCalls (localCall w a b v) (localCall z a c j) =
    compare (read w v true false) (read z j true false) := by
  rw [localExact good _ _ _ h hv l,localExact other _ _ _ k hj r]
  change reads (abstractBody _) (abstractBody _) (joint (atKey (tuple _)) (atKey (tuple _))) = _
  rw [table]
  exact (finiteTable _ _).symm.trans ((commonCut a (body w v) (body z j)).trans
    (packSign _ _ (readGood _ _ _ _) (readGood _ _ _ _)))

-- At an earlier caller take the last rise separately. For a
-- same-level return there is no intervening rise to separate.
def atCaller (w : Word) (u v : Nat) :=
  localCall w (level w u) (max (level w u) (level w v - 1)) v

theorem callerExact (good : accepted w strict = true) (u v : Nat)
    (hv : v < w.length) (le : level w u ≤ level w v) :
    (atCaller w u v).head = nu w u v ∧
    instantiate (atCaller w u v).head (atCaller w u v).values = inputs w u v := by
  unfold atCaller
  rw [localExact good _ _ _ (by omega) hv (by omega)]
  exact ⟨rfl,recover _⟩

theorem allGuards (good : accepted w strict = true)
    (u : Nat) (hu : u < w.length) (s : Symbol)
    (used : s ∈ support (level w) (colour w)
      (fun v => (atCaller w u v).head) u (children w u)) :
    passes s (atCaller w u u).head = true := by
  have a := complete good u hu
  obtain ⟨v,hv,rfl⟩ := (intervalSupport _ _ _ _ a.shape a.fits s).mp used
  have h := Nat.lt_of_lt_of_le hv.2.1 a.fits
  rw [(callerExact good u v h (selectedLevel w v u hv.2.2.2)).1,
      (callerExact good u u hu (by omega)).1]
  apply passesAll w u _ a.shape a.fits strict good
  exact (concreteSupport w u _ a.shape a.fits _).mpr ⟨v,hv,rfl⟩

#print axioms oneBlock
#print axioms exactBody
#print axioms riseArguments
#print axioms returnColour
#print axioms returnOrder
#print axioms staged
#print axioms localExact
#print axioms assembledSign
#print axioms callerExact
#print axioms allGuards
end BM4Rise
