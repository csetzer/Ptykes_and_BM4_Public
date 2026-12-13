/-
Finite open symbols for the two scans. Lean 4.36, standard library.
Build with make bm4-names. Each exit key starts with singleton
level and colour rows, then the rebased interior of the tree.
-/
import BM4Scan
namespace BM4Names
open Std BM4Scan BM4CutWitness

abbrev Key := List (List Nat)

-- Enumerate distinct arguments in increasing order.
def unique : List Key → List Key
  | [] => []
  | a::l => if a ∈ unique l then unique l else a :: unique l

@[simp] theorem unique_mem (a : Key) (l : List Key) :
    a ∈ unique l ↔ a ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons b l ih =>
    rw [unique]; split <;> simp [ih] <;> grind

theorem unique_nd (l : List Key) : (unique l).Nodup := by
  induction l with
  | nil => simp [unique]
  | cons b l ih =>
    rw [unique]; split <;> simp_all

def leKey (a b : Key) := (compare a b).isLE
def places (l : List Key) := (unique l).mergeSort leKey

@[simp] theorem places_mem (a : Key) (l : List Key) :
    a ∈ places l ↔ a ∈ l := by simp [places]

theorem places_nd (l : List Key) : (places l).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (unique_nd l)

theorem sorted (l : List Key) :
    (places l).Pairwise (fun a b => leKey a b = true) := by
  apply List.pairwise_mergeSort
  · exact fun _ _ _ => TransOrd.isLE_trans
  · intro a b
    unfold leKey
    rw [OrientedOrd.eq_swap (a:=a) (b:=b)]
    cases compare b a <;> rfl

theorem increasing (l : List Key) (i j : Nat)
    (hi : i < (places l).length) (hj : j < (places l).length)
    (h : i < j) : compare (places l)[i] (places l)[j] = .lt := by
  have a := List.pairwise_iff_getElem.mp (sorted l) i j hi hj h
  have ne : (places l)[i] ≠ (places l)[j] :=
    fun e => (Nat.ne_of_lt h) ((places_nd l).getElem_inj.mp e)
  unfold leKey at a
  cases e : compare (places l)[i] (places l)[j] with
  | lt => rfl
  | eq => exact False.elim (ne (LawfulEqOrd.compare_eq_iff_eq.mp e))
  | gt => rw [e] at a; contradiction

theorem rankSign (l : List Key) (x y : Key) (hx : x ∈ l) (hy : y ∈ l) :
    compare ((places l).idxOf x) ((places l).idxOf y) = compare x y := by
  have ix := List.idxOf_lt_length_iff.mpr ((places_mem x l).mpr hx)
  have iy := List.idxOf_lt_length_iff.mpr ((places_mem y l).mpr hy)
  have ax := List.getElem_idxOf ix
  have ay := List.getElem_idxOf iy
  rcases Nat.lt_trichotomy ((places l).idxOf x) ((places l).idxOf y) with h|h|h
  · have s := increasing l _ _ ix iy h
    rw [ax,ay] at s
    exact (Nat.compare_eq_lt.mpr h).trans s.symm
  · have e : x = y := ax.symm.trans (((places_nd l).getElem_inj.mpr h).trans ay)
    simp [e]
  · have s := increasing l _ _ iy ix h
    rw [ay,ax] at s
    rw [Nat.compare_eq_gt.mpr h,OrientedOrd.eq_swap (a:=x) (b:=y),s]
    rfl

inductive Cell (A : Type) where
  | old (d : Nat) (x : Key)
  | slot (d : Nat) (x : A)
  | node (d level colour : Nat)
  deriving DecidableEq, Repr

variable {A B : Type}

def payload (cmp : A → B → Ordering) : Cell A → Cell B → Ordering
  | .old _ x, .old _ y => compare x y
  | .old .., _ => .lt
  | _, .old .. => .gt
  | .slot _ x, .slot _ y => cmp x y
  | .slot .., .node .. => .lt
  | .node .., .slot .. => .gt
  | .node _ m t, .node _ n s => (compare m n).then (compare t s)

def dep : Cell A → Nat
  | .old d _ | .slot d _ | .node d _ _ => d

def sign (cmp : A → B → Ordering) (a : Cell A) (b : Cell B) :=
  (compare (dep a) (dep b)).then (payload cmp a b)

def change (f : A → B) : Cell A → Cell B
  | .old d x => .old d x
  | .slot d x => .slot d (f x)
  | .node d m t => .node d m t

def arg : Cell A → Option A
  | .slot _ x => some x
  | _ => none

def args (w : List (Cell A)) := w.filterMap arg

abbrev Body := List (Cell Key)
structure Symbol where
  arity : Nat
  code : List (Cell Nat)
  deriving DecidableEq, Repr

def tuple (w : Body) := places (args w)
def abstractBody (w : Body) : Symbol :=
  ⟨(tuple w).length, w.map (change (tuple w).idxOf)⟩

theorem memArg (w : List (Cell A)) (x : A) :
    x ∈ args w ↔ ∃ d, Cell.slot d x ∈ w := by
  rw [args,List.mem_filterMap]
  constructor
  · rintro ⟨c,hc,e⟩
    cases c <;> simp [arg] at e
    subst x
    exact ⟨_,hc⟩
  · rintro ⟨d,h⟩
    exact ⟨.slot d x,h,rfl⟩

theorem argsChange (w : List (Cell A)) (f : A → B) :
    args (w.map (change f)) = (args w).map f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold args at *
    cases a <;> simp only [List.map_cons, change,List.filterMap_cons,arg] <;> simp_all

theorem full (w : Body) (i : Nat) :
    i ∈ args (abstractBody w).code ↔ i < (abstractBody w).arity := by
  simp only [abstractBody,argsChange,List.mem_map,tuple]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact List.idxOf_lt_length_iff.mpr ((places_mem x _).mpr hx)
  · intro h
    exact ⟨(places (args w))[i],(places_mem _ _).mp (List.getElem_mem h),
      (places_nd _).idxOf_getElem i h⟩

def atKey (l : List Key) (i : Nat) := l[i]?.getD []

theorem recover (w : Body) :
    (abstractBody w).code.map (change (atKey (tuple w))) = w := by
  simp only [abstractBody,List.map_map]
  conv => rhs; rw [← List.map_id w]
  apply List.map_congr_left
  intro c hc
  cases c with
  | slot d x =>
    have h : x ∈ tuple w := (places_mem _ _).mpr ((memArg w x).mpr ⟨d,hc⟩)
    have h' := List.idxOf_lt_length_iff.mpr h
    simp [change,atKey,List.getElem?_eq_getElem h',List.getElem_idxOf h']
  | _ => rfl

-- The table is read only at places occurring in the two codes.
abbrev Place := Sum Nat Nat
abbrev Matrix := Place → Place → Ordering

def joint (p q : Nat → Key) : Matrix :=
  fun i j => compare (Sum.elim p q i) (Sum.elim p q j)

def reads (a b : Symbol) (M : Matrix) :=
  List.compareLex (sign (fun i j => M (.inl i) (.inr j))) a.code b.code

def direct (a b : Body) := List.compareLex (sign compare) a b

theorem onLists (a b : List (Cell A)) (f g : A → A → Ordering)
    (h : ∀ x ∈ args a, ∀ y ∈ args b, f x y = g x y) :
    List.compareLex (sign f) a b = List.compareLex (sign g) a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons c a ih =>
    cases b with
    | nil => rfl
    | cons d b =>
      rw [List.compareLex_cons_cons,List.compareLex_cons_cons]
      have h' : ∀ x ∈ args a, ∀ y ∈ args b, f x y = g x y := by
        intro x hx y hy
        obtain ⟨i,hi⟩ := (memArg _ _).mp hx
        obtain ⟨j,hj⟩ := (memArg _ _).mp hy
        exact h x ((memArg _ _).mpr ⟨i,List.mem_cons_of_mem _ hi⟩)
          y ((memArg _ _).mpr ⟨j,List.mem_cons_of_mem _ hj⟩)
      rw [ih b h']
      have e : sign f c d = sign g c d := by
        cases c <;> cases d <;> try rfl
        rename_i i x j y
        have r := h x ((memArg _ _).mpr ⟨i,by simp⟩)
          y ((memArg _ _).mpr ⟨j,by simp⟩)
        simp [sign,payload,r]
      rw [e]

theorem evaluate (a b : Symbol) (p q : Nat → Key) :
    reads a b (joint p q) =
      direct (a.code.map (change p)) (b.code.map (change q)) := by
  unfold reads direct
  generalize a.code = l
  generalize b.code = r
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons c l ih =>
    cases r with
    | nil => rfl
    | cons d r =>
      simp only [List.map_cons,List.compareLex_cons_cons,ih]
      cases c <;> cases d <;> rfl

theorem table (w v : Body) :
    reads (abstractBody w) (abstractBody v)
      (joint (atKey (tuple w)) (atKey (tuple v))) = direct w v := by
  rw [evaluate,recover,recover]

-- The joint ranks have ties across the lists and include
-- within-side comparisons. There are no independent orders.
def unionKeys (w v : Body) := args w ++ args v

def compressed (w v : Body) : Matrix :=
  let key := Sum.elim (atKey (tuple w)) (atKey (tuple v))
  let rank := (places (unionKeys w v)).idxOf
  fun i j => compare (rank (key i)) (rank (key j))

def valid (a b : Symbol) : Place → Prop
  | .inl i => i < a.arity
  | .inr j => j < b.arity

theorem present (w : Body) (i : Nat) (h : i < (abstractBody w).arity) :
    atKey (tuple w) i ∈ args w := by
  change i < (tuple w).length at h
  simp only [atKey,List.getElem?_eq_getElem h,Option.getD_some]
  exact (places_mem _ _).mp (List.getElem_mem h)

theorem matrix (w v : Body) (i j : Place)
    (hi : valid (abstractBody w) (abstractBody v) i)
    (hj : valid (abstractBody w) (abstractBody v) j) :
    compressed w v i j = joint (atKey (tuple w)) (atKey (tuple v)) i j := by
  have inside (k : Place) (hk : valid (abstractBody w) (abstractBody v) k) :
      Sum.elim (atKey (tuple w)) (atKey (tuple v)) k ∈ unionKeys w v := by
    cases k with
    | inl a => exact List.mem_append_left _ (present w a hk)
    | inr b => exact List.mem_append_right _ (present v b hk)
  exact rankSign _ _ _ (inside i hi) (inside j hj)

theorem finiteTable (w v : Body) :
    reads (abstractBody w) (abstractBody v) (compressed w v) = direct w v := by
  rw [← table w v]
  apply onLists
  intro i hi j hj
  exact matrix w v (.inl i) (.inr j) ((full w i).mp hi) ((full v j).mp hj)

-- Erase the distinction between old and new names in the
-- original tree order. When that distinction is a cut, sorting
-- the two classes separately was sound.
inductive Raw where
  | exit (d : Nat) (m : Nat) (tree : Key)
  | node (d level colour : Nat)
  deriving DecidableEq, Repr

def classify (b : Nat) : Raw → Cell Key
  | .node d m t => .node d m t
  | .exit d m x => if m < b then .old d ([m]::x) else .slot d ([m]::x)

theorem below (m n : Nat) (x y : Key) (h : m < n) :
    compare ([m]::x) ([n]::y) = .lt := by
  simp only [List.compare_cons_cons,Nat.compare_eq_lt.mpr h]
  rfl

theorem splitSign (b : Nat) (x y : Raw) :
    sign compare (classify b x) (classify b y) =
      sign compare (classify 0 x) (classify 0 y) := by
  cases x <;> cases y <;> simp only [classify,Nat.not_lt_zero,ite_false] <;>
    (repeat' first | split) <;> try rfl
  all_goals
    simp only [sign,dep,payload]
    first
    | rw [below _ _ _ _ (by omega)]
    | rw [OrientedOrd.eq_swap (a:= [_]::_) (b:= [_]::_),below _ _ _ _ (by omega)]; rfl

abbrev RawBody := List Raw
def symbol (b : Nat) (w : RawBody) := abstractBody (w.map (classify b))

theorem commonCut (b : Nat) (w v : RawBody) :
    reads (symbol b w) (symbol b v)
      (compressed (w.map (classify b)) (v.map (classify b))) =
    direct (w.map (classify 0)) (v.map (classify 0)) := by
  unfold symbol
  rw [finiteTable]
  unfold direct
  induction w generalizing v with
  | nil => cases v <;> rfl
  | cons x w ih =>
    cases v with
    | nil => rfl
    | cons y v =>
      simp only [List.map_cons,List.compareLex_cons_cons,ih,splitSign b]

-- Compact the actual words of BM4CutWitness.read. At an exit
-- keep the root level, root colour and all deeper columns up
-- to the next depth at most d. Rebase their depths at d.
def deeper (d : Nat) (x : List Nat) := decide (d < x.headD 0)
def lower (d : Nat) : List Nat → List Nat
  | [] => []
  | n::xs => (n-d)::xs
def inside (d : Nat) (xs : Key) := (xs.takeWhile (deeper d)).map (lower d)
def rest (d : Nat) (xs : Key) := xs.dropWhile (deeper d)

theorem tailBound (d : Nat) (xs : Key) : (rest d xs).length ≤ xs.length :=
  (List.dropWhile_sublist _).length_le

theorem shift (a b d : Nat) (ha : d < a) (hb : d < b) :
    compare (a-d) (b-d) = compare a b := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]
  · subst b; simp
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]

-- In particular, leaving one exit earlier decides the comparison
-- even when more columns follow on the side that left it.
theorem cutSign (d : Nat) (xs ys : Key) :
    compare xs ys = (compare (inside d xs) (inside d ys)).then
      (compare (rest d xs) (rest d ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      by_cases hy : deeper d y = true <;>
        simp [inside,rest,hy]
  | cons x xs ih =>
    cases ys with
    | nil =>
      by_cases hx : deeper d x = true <;>
        simp [inside,rest,hx]
    | cons y ys =>
      by_cases hx : deeper d x = true
      · by_cases hy : deeper d y = true
        · cases x with
          | nil => simp [deeper] at hx
          | cons a as =>
            cases y with
            | nil => simp [deeper] at hy
            | cons b bs =>
              have ha : d < a := of_decide_eq_true hx
              have hb : d < b := of_decide_eq_true hy
              unfold inside rest at *
              simp only [List.takeWhile_cons,List.dropWhile_cons,hx,hy,ite_true,
                List.map_cons,lower,List.compare_cons_cons,shift a b d ha hb,
                Ordering.then_assoc]
              rw [ih]
        · have g : compare x y = .gt := by
            cases x <;> cases y <;> simp [deeper] at hx hy ⊢
            rw [Nat.compare_eq_gt.mpr (by omega)]
            rfl
          simp [inside,rest,hx,hy,
            List.compare_cons_cons,g]
      · by_cases hy : deeper d y = true
        · have g : compare x y = .lt := by
            cases x <;> cases y <;> simp [deeper] at hx hy ⊢
            rw [Nat.compare_eq_lt.mpr (by omega)]
            rfl
          simp [inside,rest,hx,hy,
            List.compare_cons_cons,g]
        · simp [inside,rest,hx,hy]

def pack : Key → RawBody
  | [] => []
  | [d,0,m,t]::xs => .exit d m ([t]::inside d xs) :: pack (rest d xs)
  | [d,1,m,t]::xs => .node d m t :: pack xs
  | _::xs => pack xs
termination_by xs => xs.length
decreasing_by all_goals simp; try exact Nat.lt_succ_of_le (tailBound _ _)

def Good (xs : Key) := ∀ a ∈ xs, ∃ d m t : Nat,
  a = [d,0,m,t] ∨ a = [d,1,m,t]

theorem packSign (xs ys : Key) (gx : Good xs) (gy : Good ys) :
    direct ((pack xs).map (classify 0)) ((pack ys).map (classify 0)) =
    compare xs ys := by
  match xs, ys with
  | [], [] => simp [pack,direct] <;> rfl
  | [], y::ys =>
    obtain ⟨d,m,t,e|e⟩ := gy y (by simp) <;> subst y <;> simp [pack,direct] <;> rfl
  | x::xs, [] =>
    obtain ⟨d,m,t,e|e⟩ := gx x (by simp) <;> subst x <;> simp [pack,direct] <;> rfl
  | x::xs, y::ys =>
    have ax : Good xs := fun _ h => gx _ (List.mem_cons_of_mem _ h)
    have ay : Good ys := fun _ h => gy _ (List.mem_cons_of_mem _ h)
    obtain ⟨d,m,t,ex⟩ := gx x (by simp)
    obtain ⟨e,n,s,ey⟩ := gy y (by simp)
    have hx : Good (rest d xs) := fun _ h =>
      ax _ ((List.dropWhile_sublist (deeper d)).subset h)
    have hy : Good (rest e ys) := fun _ h =>
      ay _ ((List.dropWhile_sublist (deeper e)).subset h)
    have rec1 := packSign (rest d xs) (rest e ys) hx hy
    have rec2 := packSign xs ys ax ay
    unfold direct at rec1 rec2 ⊢
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;>
      simp [List.compareLex_cons_cons,pack,classify,sign,dep,payload,Ordering.then_assoc,rec1,rec2]
    all_goals try rfl
    rcases Nat.lt_trichotomy d e with h|rfl|h
    · rw [Nat.compare_eq_lt.mpr h]; rfl
    · rw [← cutSign]
    · rw [Nat.compare_eq_gt.mpr h]; rfl
termination_by xs.length
decreasing_by all_goals simp; try exact Nat.lt_succ_of_le (tailBound _ _)

theorem readGood (w : Word) (v : Nat) (a b : Bool) :
    Good (read w v a b) := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  simp only
  split <;> grind

-- A left-to-right reading of exactly the checker's ordinary
-- normalization. h k records a stopped proper ancestor for
-- a hypothetical next column of relative depth k.
abbrev Mask := Nat → Bool
def clear : Mask := fun _ => false
def push (h : Mask) (d : Nat) (low : Bool) : Mask :=
  fun k => if d < k then low || h d else h k

def flat : Word → Key
  | [] => []
  | (d,m,t)::xs => [d,0,m,t]::flat xs

def mark (b : Nat) (h : Mask) : Word → Key
  | [] => []
  | (d,m,t)::xs =>
    let low := decide (m < b)
    (if low || h d then [d,0,m,t] else [d,1,m-b,t]) ::
      mark b (push h d low) xs

def rel (w : Word) (v j : Nat) : Column :=
  (depth w j - depth w v,level w j,colour w j)

def cells (w : Word) (v : Nat) := (subtree w v).map (rel w v)

def lowAt (w : Word) (v j : Nat) := decide (v < j) && decide (level w j < level w v)

def prior (w : Word) (v j : Nat) : Mask :=
  fun k => (before (depth w) j (depth w v + k)).any (lowAt w v)

theorem initial (w : Word) (v : Nat) : prior w v v = clear := by
  funext k
  apply List.any_eq_false.mpr
  intro j hj
  have h := beforeLt _ _ _ _ hj
  simp [lowAt]; omega

theorem nextMask (w : Word) (v j : Nat) (hv : v ≤ j)
    (hd : depth w v ≤ depth w j) :
    prior w v (j+1) =
    push (prior w v j) (depth w j-depth w v) (decide (level w j < level w v)) := by
  funext k
  have l : lowAt w v j = decide (level w j < level w v) := by
    rcases Nat.eq_or_lt_of_le hv with rfl|e <;> simp [lowAt, *]
  unfold prior push
  rw [beforeStep]
  by_cases a : depth w j < depth w v + k
  · simp [a,show depth w j-depth w v < k by omega,l, Nat.add_sub_of_le hd]
  · simp [a,show ¬depth w j-depth w v < k by omega]

def atColumn (w : Word) (v j : Nat) : List Nat :=
  let showIt := !(j :: bottom w j).any (lowAt w v)
  [depth w j - depth w v,if showIt then 1 else 0,
    if showIt then level w j - level w v else level w j,colour w j]

theorem marked (w : Word) (v j n : Nat) (xs : List Nat)
    (hv : v ≤ j) (pre : xs <+: List.range' j n)
    (hd : ∀ k ∈ xs, depth w v ≤ depth w k) :
    xs.map (atColumn w v) = mark (level w v) (prior w v j) (xs.map (rel w v)) := by
  induction xs generalizing j n with
  | nil => rfl
  | cons k ks ih =>
    cases n with
    | zero => simp at pre
    | succ n =>
      rw [List.range'_succ,List.cons_prefix_cons] at pre
      obtain ⟨rfl,hp⟩ := pre
      have a := hd k (by simp)
      have b : lowAt w v k = decide (level w k < level w v) := by
        rcases Nat.eq_or_lt_of_le hv with rfl|e <;> simp [lowAt, *]
      have c : prior w v k (depth w k-depth w v) =
          (bottom w k).any (lowAt w v) := by
        unfold prior
        rw [Nat.add_sub_of_le a]
        rfl
      have e := ih (k+1) n (by omega) hp (fun l h => hd l (by simp [h]))
      rw [nextMask w v k hv a] at e
      simp only [List.map_cons,e,rel,mark,atColumn,List.any_cons,c,b]
      split <;> simp_all

theorem normRead (w : Word) (v : Nat) :
    read w v true false = mark (level w v) clear (cells w v) := by
  have p : subtree w v <+: List.range' v (w.length-v) := by
    unfold subtree
    rw [List.range_eq_range',List.drop_range']
    simp only [Nat.mul_one,Nat.zero_add]
    exact List.takeWhile_prefix _
  have a : ∀ j ∈ subtree w v, depth w v ≤ depth w j := by
    intro j hj
    unfold subtree at hj
    have e := List.all_eq_true.mp List.all_takeWhile j hj
    simp at e
    rcases e with rfl|h <;> omega
  have e := marked w v v _ _ (by omega) p a
  rw [initial] at e
  rw [cells,← e]
  unfold BM4CutWitness.read
  apply List.map_congr_left
  intro j _
  simp [atColumn,lowAt]

theorem flatRead (w : Word) (v : Nat) :
    read w v false false = flat (cells w v) := by
  unfold BM4CutWitness.read cells
  induction subtree w v with
  | nil => rfl
  | cons j js ih => simp [flat,rel] at *; exact ih

theorem equalBase (b : Nat) (h : Mask) (xs ys : Word) :
    compare (mark b h xs) (mark b h ys) = compare (flat xs) (flat ys) := by
  induction xs generalizing h ys with
  | nil => cases ys <;> simp [mark,flat]
  | cons x xs ih =>
    obtain ⟨d,m,t⟩ := x
    cases ys with
    | nil => simp [mark,flat]
    | cons y ys =>
      obtain ⟨e,n,s⟩ := y
      rcases Nat.lt_trichotomy d e with l|rfl|l
      · simp only [mark,flat]; split <;> split <;>
          simp [Nat.compare_eq_lt.mpr l]
      · by_cases a : h d = true
        · by_cases p : m < b <;> by_cases q : n < b
          · simp [mark,flat,a,p,q,ih]
          · simp [mark,flat,a,p,q,Nat.compare_eq_lt.mpr (show m < n by omega)]
          · simp [mark,flat,a,p,q,Nat.compare_eq_gt.mpr (show n < m by omega)]
          · simp [mark,flat,a,p,q,ih]
        · by_cases p : m < b <;> by_cases q : n < b
          · simp [mark,flat,a,p,q,ih]
          · simp [mark,flat,a,p,q,Nat.compare_eq_lt.mpr (show m < n by omega)]; rfl
          · simp [mark,flat,a,p,q,Nat.compare_eq_gt.mpr (show n < m by omega)]; rfl
          · have e : compare (m-b) (n-b) = compare m n := by
              rcases Nat.lt_trichotomy m n with l|rfl|l
              · rw [Nat.compare_eq_lt.mpr l,Nat.compare_eq_lt.mpr (by omega)]
              · simp
              · rw [Nat.compare_eq_gt.mpr l,Nat.compare_eq_gt.mpr (by omega)]
            simp [mark,flat,a,p,q,e,ih]
      · simp only [mark,flat]; split <;> split <;>
          simp [Nat.compare_eq_gt.mpr l]

theorem ordinary (w : Word) (v u : Nat) (le : level w u ≤ level w v) :
    (compare (read w v true false) (read w u true false) == .lt) =
      BM4CutWitness.guard w v u false := by
  unfold BM4CutWitness.guard
  rcases Nat.eq_or_lt_of_le le with e|e
  · simp only [e, Nat.lt_irrefl,decide_false,normRead,flatRead,equalBase]
  · simp [e]

def body (w : Word) (v : Nat) := pack (read w v true false)
def nu (w : Word) (u v : Nat) := symbol (level w u) (body w v)
def inputs (w : Word) (u v : Nat) :=
  (body w v).map (classify (level w u))
def diagram (w : Word) (u v z : Nat) :=
  compressed (inputs w u v) (inputs w u z)

theorem comparison (w : Word) (u v z : Nat) :
    reads (nu w u v) (nu w u z) (diagram w u v z) =
    compare (read w v true false) (read w z true false) :=
  (commonCut (level w u) (body w v) (body w z)).trans
    (packSign _ _ (readGood _ _ _ _) (readGood _ _ _ _))

-- An exit at d blocks all deeper nodes. Once the exit has
-- ended the initial mask can be restored.
def wall (d : Nat) : Mask := fun k => decide (d < k)

theorem leave (d b : Nat) (xs : Word) :
    ∃ ys : Word, ys.length ≤ xs.length ∧
      rest d (mark b (wall d) xs) = mark b clear ys := by
  induction xs with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨e,m,t⟩ := x
    by_cases h : d < e
    · have stay : push (wall d) e (decide (m < b)) = wall d := by
        funext k
        unfold push wall
        split <;> simp [h] <;> omega
      obtain ⟨ys,hy,r⟩ := ih
      refine ⟨ys,by simp; omega,?_⟩
      rw [mark,stay]
      change List.dropWhile _ _ = _
      rw [List.dropWhile_cons]
      simpa [wall,h,deeper,rest] using (show rest d (mark b (wall d) xs) = _ from r)
    · have resume : push (wall d) e (decide (m < b)) =
          push clear e (decide (m < b)) := by
        funext k
        unfold push wall clear
        split <;> simp [h] <;> omega
      refine ⟨(e,m,t)::xs,by simp,?_⟩
      simp only [mark,resume,rest,List.dropWhile_cons]
      by_cases a : m < b <;> simp [a,wall,clear,deeper,h]

theorem closed (b : Nat) (xs : Word) :
    args ((pack (mark b clear xs)).map (classify b)) = [] := by
  match xs with
  | [] => simp [mark,pack,args]
  | (d,m,t)::xs =>
    by_cases h : m < b
    · have eq : push clear d (decide (m < b)) = wall d := by
        funext j
        simp [push,clear,wall,h]
      obtain ⟨ys,hy,e⟩ := leave d b xs
      have ih := closed b ys
      rw [mark,eq]
      simp only [h,decide_true,Bool.true_or,ite_true,pack,e,List.map_cons,classify]
      unfold args at *
      simp only [List.filterMap_cons,arg]; exact ih
    · have eq : push clear d (decide (m < b)) = clear := by
        funext j
        simp [push,clear,h]
      have ih := closed b xs
      rw [mark,eq]
      have e : clear d = false := rfl
      simp only [h,decide_false,e,Bool.false_or,Bool.false_eq_true,ite_false,pack,List.map_cons,classify]
      unfold args at *
      simp only [List.filterMap_cons,arg]; exact ih
termination_by xs.length
decreasing_by all_goals simp <;> omega

theorem noRight (w : Word) (u : Nat) : (nu w u u).arity = 0 := by
  simp only [nu,symbol,abstractBody,tuple,body,normRead,closed]
  simp [places,unique]

theorem independent (w : Word) (u v : Nat) (M : Matrix) :
    reads (nu w u v) (nu w u u) M =
      compare (read w v true false) (read w u true false) := by
  rw [← comparison w u v u]
  apply onLists
  intro i _ j hj
  have a := (full (inputs w u u) j).mp hj
  change j < (nu w u u).arity at a
  rw [noRight] at a
  omega

theorem selectedLevel (w : Word) (v u : Nat) (sel : caller w v = some u) :
    level w u ≤ level w v := by
  have h := List.mem_of_find?_eq_some sel
  suffices ∀ b : Nat, ∀ xs : List Nat,
      u ∈ minima (level w) true b xs → level w u ≤ b from this _ _ h
  intro b xs
  induction xs generalizing b with
  | nil => simp [minima]
  | cons j xs ih =>
    rw [minima]
    split
    · rename_i e
      simp only [Bool.true_and,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e
      intro hx
      rcases List.mem_cons.mp hx with rfl|a
      · omega
      · exact Nat.le_trans (ih _ a) (by omega)
    · exact ih b

-- Every input can be identified with the same name when the
-- normalized code and arity agree. Opening uses no cross entry
-- against the nullary right code.
def passes (s r : Symbol) :=
  reads s r (joint (fun i => [[i]]) (fun j => [[j]])) == .lt

theorem guardSign (w : Word) (v u : Nat) (sel : caller w v = some u) :
    passes (nu w u v) (nu w u u) = BM4CutWitness.guard w v u false := by
  unfold passes
  rw [independent,ordinary w v u (selectedLevel w v u sel)]

theorem concreteSupport (w : Word) (u : Nat) (f : Forest)
    (ok : numbered (depth w) (u+1) (depth w u+1) f)
    (len : u + 1 + size f ≤ w.length) (s : Symbol) :
    s ∈ support (level w) (colour w) (nu w u) u f ↔
      ∃ v, reports w u f v ∧ nu w u v = s :=
  intervalSupport _ _ _ _ ok len _

theorem strictSmaller (w : Word) (u : Nat) (strict : Bool) :
    (compare (read w u true strict) (read w u true false)).isLE = true := by
  let stop := fun k => decide (u < k) && (decide (level w k < level w u)
    || (strict && level w k == level w u))
  have sub (j : Nat) : (j::bottom w j).any (lowAt w u) = true →
      (j::bottom w j).any stop = true := by
    intro h
    obtain ⟨k,hk,e⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨k,hk,by simp [lowAt] at e; simp [stop,e]⟩
  let row := fun (s : Nat → Bool) (j : Nat) =>
    if (j::bottom w j).any s then [depth w j-depth w u,0,level w j,colour w j]
    else [depth w j-depth w u,1,level w j-level w u,colour w j]
  have readEq (b : Bool) :
      read w u true b = (subtree w u).map (row (fun k =>
        decide (u < k) && (decide (level w k < level w u) ||
        (b && level w k == level w u)))) := by
    unfold BM4CutWitness.read
    apply List.map_congr_left
    intro j _
    unfold row
    dsimp only
    generalize (j :: bottom w j).any _ = z
    cases z <;> rfl
  rw [readEq,readEq]
  simp only [Bool.false_and,Bool.or_false]
  change (compare ((subtree w u).map (row stop))
    ((subtree w u).map (row (lowAt w u)))).isLE = true
  induction subtree w u with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.compare_cons_cons]
    by_cases h : (j::bottom w j).any (lowAt w u) = true
    · have eq : row stop j = row (lowAt w u) j := by unfold row; rw [ite_eq_left (sub j h),ite_eq_left h]
      rw [eq]; simpa using ih
    · by_cases s : (j::bottom w j).any stop = true
      · simp only [row,ite_eq_right h,ite_eq_left s,List.compare_cons_cons]; simp; rfl
      · have eq : row stop j = row (lowAt w u) j := by unfold row; rw [ite_eq_right h,ite_eq_right s]
        rw [eq]; simpa using ih

theorem passesAll (w : Word) (u : Nat) (f : Forest)
    (ok : numbered (depth w) (u+1) (depth w u+1) f)
    (len : u + 1 + size f ≤ w.length) (strict : Bool)
    (good : accepted w strict = true) (s : Symbol)
    (used : s ∈ support (level w) (colour w) (nu w u) u f) :
    passes s (nu w u u) = true := by
  obtain ⟨v,hv,rfl,g⟩ := BM4Scan.checked _ _ _ _ ok len strict good s used
  rw [guardSign _ _ _ hv.2.2.2]
  unfold BM4CutWitness.guard at *
  dsimp only at g ⊢
  cases e : decide (level w u < level w v) with
  | false =>
    rw [e] at g
    simpa [BM4CutWitness.read] using g
  | true =>
    rw [e] at g
    exact beq_iff_eq.mpr (TransCmp.lt_of_lt_of_isLE (beq_iff_eq.mp g)
      (strictSmaller w u strict))

#print axioms full
#print axioms recover
#print axioms matrix
#print axioms evaluate
#print axioms comparison
#print axioms concreteSupport
#print axioms noRight
#print axioms guardSign
#print axioms passesAll
end BM4Names

namespace BM4Names
open Std BM4Scan BM4CutWitness

-- Checking table of a symbol: use all places, exactly once
-- in the argument list, with arbitrary repetition in the body.
def accepts (s : Symbol) (xs : List Key) : Prop :=
  xs.length = s.arity ∧ xs.Nodup ∧ xs.Pairwise (fun a b => leKey a b = true)

theorem ownTuple (w : Body) : accepts (abstractBody w) (tuple w) :=
  ⟨rfl,places_nd _,sorted _⟩

def instantiate (s : Symbol) (xs : List Key) :=
  s.code.map (change (atKey xs))

theorem anti (x y : Key) (a : leKey x y = true) (b : leKey y x = true) : x = y := by
  apply LawfulEqOrd.compare_eq_iff_eq.mp
  unfold leKey at *
  rw [OrientedOrd.eq_swap] at b
  cases h : compare x y <;> simp_all

theorem realisedTuple (w : Body) (xs : List Key) (h : accepts (abstractBody w) xs) :
    tuple (instantiate (abstractBody w) xs) = xs := by
  unfold tuple
  refine List.Perm.eq_of_pairwise (fun a b _ _ => anti a b) (sorted _) h.2.2 ?_
  rw [List.perm_ext_iff_of_nodup (places_nd _) h.2.1]
  intro a
  rw [places_mem,instantiate,argsChange,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have e : i < xs.length := h.1.symm ▸ (full w i).mp hi
    simp only [atKey,List.getElem?_eq_getElem e,Option.getD_some]
    exact List.getElem_mem e
  · intro ha
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
    exact ⟨i,(full w i).mpr (by rw [← h.1]; exact hi),
      by simp [atKey,List.getElem?_eq_getElem hi]⟩

theorem canonical (w : Body) (xs : List Key) (h : accepts (abstractBody w) xs) :
    abstractBody (instantiate (abstractBody w) xs) = abstractBody w := by
  generalize e : abstractBody w = s at *
  have a : tuple (instantiate s xs) = xs := by
    subst s; exact realisedTuple w xs h
  have b : ∀ i ∈ args s.code, i < xs.length := by
    intro i hi
    rw [h.1,← e]
    exact (full w i).mp (e.symm ▸ hi)
  have c : (instantiate s xs).map (change xs.idxOf) = s.code := by
    rw [instantiate,List.map_map]
    conv => rhs; rw [← List.map_id s.code]
    apply List.map_congr_left
    intro cell hc
    cases cell with
    | slot d i =>
      have lt := b i ((memArg _ _).mpr ⟨d,hc⟩)
      simp [change,atKey,List.getElem?_eq_getElem lt,h.2.1.idxOf_getElem i lt]
    | _ => rfl
  change Symbol.mk (tuple (instantiate s xs)).length
    ((instantiate s xs).map (change (tuple (instantiate s xs)).idxOf)) = s
  rw [a,c,h.1]

theorem directEq (x y : Body) : direct x y = .eq ↔ x = y := by
  have cellEq (a b : Cell Key) : sign compare a b = .eq ↔ a = b := by
    cases a <;> cases b <;>
      simp [sign,dep,payload,Ordering.then_eq_eq] <;> grind
  unfold direct
  induction x generalizing y with
  | nil => cases y <;> simp [List.compareLex]
  | cons a xs ih =>
    cases y with
    | nil => simp [List.compareLex]
    | cons b ys =>
      rw [List.compareLex_cons_cons]
      simp [Ordering.then_eq_eq,cellEq,ih]

theorem samePlacement (x y : Body) (xs : List Key)
    (hx : accepts (abstractBody x) xs) (hy : accepts (abstractBody y) xs) :
    reads (abstractBody x) (abstractBody y) (joint (atKey xs) (atKey xs)) = .eq ↔
      abstractBody x = abstractBody y := by
  rw [evaluate,directEq]
  constructor
  · intro h
    exact (canonical x xs hx).symm.trans
      ((congrArg abstractBody h).trans (canonical y xs hy))
  · intro h; rw [h]

-- The last two histories in BM4Support.lean, copied as words
-- to avoid importing their generation proofs for this check.
def w2 : Word := [(0,0,0),(1,1,1),(2,2,2),(3,3,0),(4,2,0),
  (5,1,0),(4,1,0),(4,0,0)]
def w3 : Word := [(0,0,0),(1,1,1),(2,2,2),(3,3,0),(4,2,0),
  (5,1,0),(4,1,0),(5,0,0),(4,0,0)]
def overlap := compressed (inputs w2 0 3) (inputs w3 0 3)

theorem sortedAs (xs ys : List Key) (nd : ys.Nodup)
    (ord : ys.Pairwise (fun a b => leKey a b = true))
    (same : ∀ a, a ∈ xs ↔ a ∈ ys) : places xs = ys := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ => anti a b) (sorted _) ord ?_
  rw [List.perm_ext_iff_of_nodup (places_nd _) nd]
  simpa using same

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem sharedEnds :
    (nu w2 0 3).arity = 3 ∧ nu w2 0 3 = nu w3 0 3 ∧
    overlap (.inl 0) (.inr 0) = .eq ∧
    overlap (.inl 1) (.inr 1) = .lt ∧
    overlap (.inl 2) (.inr 2) = .eq ∧
    reads (nu w2 0 3) (nu w3 0 3) overlap = .lt := by
  have a : body w2 3 = [.node 0 0 0, .exit 1 2 [[0],[1,0,1,0]],
      .exit 1 1 [[0]], .exit 1 0 [[0]]] := by
    unfold body
    have e : read w2 3 true false = [[0,1,0,0],[1,0,2,0],[2,0,1,0],[1,0,1,0],[1,0,0,0]] := by decide +kernel
    rw [e]; simp [pack,inside,rest,deeper,lower]
  have b : body w3 3 = [.node 0 0 0, .exit 1 2 [[0],[1,0,1,0]],
      .exit 1 1 [[0],[1,0,0,0]], .exit 1 0 [[0]]] := by
    unfold body
    have e : read w3 3 true false = [[0,1,0,0],[1,0,2,0],[2,0,1,0],[1,0,1,0],[2,0,0,0],[1,0,0,0]] := by decide +kernel
    rw [e]; simp [pack,inside,rest,deeper,lower]
  unfold overlap inputs nu
  rw [a,b]
  let x : Key := [[0],[0]]
  let y : Key := [[1],[0]]
  let z : Key := [[1],[0],[1,0,0,0]]
  let r : Key := [[2],[0],[1,0,1,0]]
  have l : places [r,y,x] = [x,y,r] := by
    apply sortedAs
    · simp only [x,y,r]; decide +kernel
    · simp only [x,y,r]; decide +kernel
    · simp; grind
  have h : places [r,z,x] = [x,z,r] := by
    apply sortedAs
    · simp only [x,z,r]; decide +kernel
    · simp only [x,z,r]; decide +kernel
    · simp; grind
  have j : places [r,y,x,r,z,x] = [x,y,z,r] := by
    apply sortedAs
    · simp only [x,y,z,r]; decide +kernel
    · simp only [x,y,z,r]; decide +kernel
    · simp; grind
  have c : level w2 0 = 0 := rfl
  have d : level w3 0 = 0 := rfl
  simp only [symbol,abstractBody,compressed,tuple,unionKeys,c,d,
    args,List.map_cons,List.map_nil,classify,Nat.not_lt_zero,ite_false,
    List.filterMap_cons,List.filterMap_nil,arg,List.cons_append,List.nil_append]
  simp only [x,y,z,r] at l h j
  rw [l,h,j]
  decide +kernel

#print axioms canonical
#print axioms samePlacement
#print axioms sharedEnds
end BM4Names
