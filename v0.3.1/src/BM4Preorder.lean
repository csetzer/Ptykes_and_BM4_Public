import BM4Wrapper

/- A comparison with the source of the Unit forest theorem.
   The equations follow BM4View.native, BM4Forest.shape and
   BM4Scan.Mode.push at 71ff848. The tree itself carries no
   indices into the original word. This is an independent
   Lean construction, not an import of a Unit proof. -/
namespace BM4Preorder
open BM4CutWitness BM4Names BM4Scan BM4Rise BM4Tie.Side
open BM4Support.Prune

inductive Grove where
  | nil
  | node (level colour : Nat) (children siblings : Grove)

def forget (w : Word) : Forest → Grove
  | .nil => .nil
  | .node i c r => .node (level w i) (colour w i) (forget w c) (forget w r)

def encode (d : Nat) : Grove → Word
  | .nil => []
  | .node m t c r => (d,m,t) :: (encode (d+1) c ++ encode d r)

def native : Grove → Grove → Ordering
  | .nil, .nil => .eq
  | .nil, .node .. => .lt
  | .node .., .nil => .gt
  | .node m t c r, .node n u a b =>
    ((compare m n).then (compare t u)).then ((native c a).then (native r b))

def parseWord (w : Word) := forget w (BM4Wrapper.roots w)
variable {w z : Word} {s t : Bool} {d i n r : Nat} {c f : Forest}

theorem forgetEncode (w : Word) (f : Forest) (d : Nat) :
    encode d (forget w f) = serial w d f := by
  induction f generalizing d with
  | nil => rfl
  | node i c a h k => simp only [forget,encode,h,k,serial,pre]

theorem faithful (ok : accepted w s = true) :
    encode 0 (parseWord w) = w := by
  rw [parseWord,forgetEncode,BM4Wrapper.reconstruct ok]

theorem sign (w z : Word) (f g : Forest) :
    compare (row w f) (row z g) = native (forget w f) (forget z g) := by
  induction f generalizing g with
  | nil => cases g <;> rfl
  | node i c r hc hr =>
    cases g with
    | nil => rfl
    | node j a b =>
      have F := forestSign w z c a 1 [] [] (by intro _ _ h; contradiction)
        (by intro _ _ h; contradiction)
      have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
      simp only [List.append_nil,Std.compare_self,E,serial] at F
      simp only [row,root,serial,pre,flat,List.append_nil,List.compare_cons_cons,
        F,hc,hr,Std.compare_self,Ordering.eq_then,E,Ordering.then_assoc,forget,native]

theorem treeSign (w z : Word) (i j : Nat) (c a : Forest) :
    compare (root w i c) (root z j a) =
    native (forget w (.node i c .nil)) (forget z (.node j a .nil)) := by
  have H := sign w z (.node i c .nil) (.node j a .nil)
  simp only [row,List.compare_cons_cons] at H
  rw [← H]
  cases compare (root w i c) (root z j a) <;> rfl

theorem comparison (a : accepted w s = true) (b : accepted z t = true) :
    native (parseWord w) (parseWord z) = compare (flat w) (flat z) := by
  rw [parseWord,parseWord,← sign,← BM4Wrapper.native a b,
    BM4Wrapper.wrap,BM4Wrapper.wrap,BM4Wrapper.signs a b
      (BM4Wrapper.parsed a).1 (BM4Wrapper.parsed b).1]

#print axioms comparison

/- Query state of a proper ancestor path. A single tree is
   carried as a preorder word with relative depths. 'opened'
   uses the same serialization of an exit as BM4CutWitness:
   the entire hidden subtree is raw, not only its first node. -/
structure Head where
  m : Nat
  t : Nat
  data : Word

def headAt (m t : Nat) (a : Grove) : Head :=
  ⟨m,t,encode 0 (.node m t a .nil)⟩

def atCol (w : Word) (i : Nat) : Head :=
  ⟨level w i, colour w i, cells w i⟩

theorem headEq (I : Complete w i c) :
    headAt (level w i) (colour w i) (forget w c) = atCol w i := by
  unfold headAt atCol
  rw [cellsEq I,← forgetEncode]; rfl

def opened (x : Head) (strict : Bool) : Key :=
  Cross.render x.m (x.m + strict.toNat) clear true x.data

def queryTest (strict : Bool) (x y : Head) :=
  compare (opened x false) (opened y (strict && !(y.m == x.m))) == .lt

theorem queryEq {j : Nat} (L : level w j ≤ level w i) :
    queryTest s (atCol w i) (atCol w j) = BM4CutWitness.guard w i j s := by
  unfold queryTest opened atCol
  simp only [← Cross.renderRead]
  rcases Nat.eq_or_lt_of_le L with h|h
  · simp only [h,beq_self_eq_true,Bool.not_true,Bool.and_false]
    rw [normRead,normRead,h,equalBase]
    have raw : BM4CutWitness.read w j false s = flat (cells w j) := by
      rw [← flatRead]
      simp [BM4CutWitness.read]
    simp [BM4CutWitness.guard,h,raw,flatRead]
  · have p : (level w j == level w i) = false := by simp; omega
    simp [BM4CutWitness.guard,h,p]

structure Env where
  cap : Nat
  bound : Nat → Nat
  tie : Head → Bool
  ask : Nat → Head → Bool

def empty : Env := ⟨0,fun _ => 0, fun _ => true, fun _ _ => true⟩

-- Incoming x has its original level even when b has fallen.
def pushEnv (s : Bool) (y : Head) (e : Env) : Env where
  cap := y.m + 1
  bound m := if y.m < m then y.t+1 else e.bound m
  tie x := if y.m < x.m then true else if y.m = x.m then
             compare (flat x.data) (flat y.data) == .lt else e.tie x
  ask b x := if b < y.m then e.ask b x else
             if x.t < y.t then e.ask y.m x else
             if y.t = x.t then queryTest s x y else true

def path (s : Bool) (w : Word) : List Nat → Env
  | [] => empty
  | i::is => pushEnv s (atCol w i) (path s w is)

theorem capEq (s : Bool) (w : Word) (xs : List Nat) :
    (path s w xs).cap = (xs.head?.map (fun j => level w j + 1)).getD 0 := by
  cases xs <;> rfl

theorem boundEq (s : Bool) (w : Word) (m : Nat) (xs : List Nat) :
    (path s w xs).bound m =
    ((minima (level w) false m xs).head?.map (fun j => colour w j + 1)).getD 0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : level w j < m <;> simp [path,pushEnv,atCol,minima,h,ih]

def tieAt (w : Word) (i : Nat) : Option Nat → Bool
  | none => true
  | some j => level w j != level w i || BM4CutWitness.guard w i j false

theorem tieEq (s : Bool) (w : Word) (i : Nat) (xs : List Nat) :
    (path s w xs).tie (atCol w i) =
    tieAt w i (minima (level w) true (level w i) xs).head? := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [path,minima]
    rcases Nat.lt_trichotomy (level w j) (level w i) with h|h|h
    · simp [h,pushEnv,atCol,tieAt,Nat.ne_of_lt h]
    · simp [h,pushEnv,atCol,tieAt,BM4CutWitness.guard,flatRead]
    · simp [pushEnv,atCol,Nat.not_lt.mpr (Nat.le_of_lt h),Ne.symm (Nat.ne_of_lt h)]
      exact ih

def askAt (s : Bool) (w : Word) (i : Nat) : Option Nat → Bool
  | none => true
  | some j => colour w j != colour w i || BM4CutWitness.guard w i j s

theorem askEq (s : Bool) (w : Word) (i b : Nat) (xs : List Nat) (h : b ≤ level w i) :
    (path s w xs).ask b (atCol w i) =
    askAt s w i (select (level w) (colour w) (colour w i) b xs) := by
  induction xs generalizing b with
  | nil => rfl
  | cons j xs ih =>
    rw [path,BM4Scan.step]
    by_cases l : b < level w j
    · simpa [pushEnv,atCol,l] using ih b h
    have L : level w j ≤ level w i := by omega
    by_cases k : colour w i < colour w j
    · simpa [pushEnv,atCol,l,k] using ih _ L
    have E := queryEq (s:=s) L
    by_cases p : colour w j = colour w i
    · simpa [pushEnv,atCol,l,k,p,askAt] using E
    · simp [pushEnv,atCol,l,k,p,askAt]

def sorted (x : Grove) : Grove → Prop
  | .nil => True
  | .node m t c _ => native x (.node m t c .nil) ≠ .lt

def valid (s : Bool) (r : Nat) : Env → Grove → Prop
  | _, .nil => True
  | e, .node m t c a =>
    let x := headAt m t c
    (m ≤ e.cap ∧ t ≤ r ∧ t ≤ m ∧ t ≤ e.bound m ∧ e.tie x = true ∧ e.ask m x = true) ∧
    sorted (.node m t c .nil) a ∧ valid s r (pushEnv s x e) c ∧ valid s r e a

def domain (s : Bool) (r : Nat) := valid s r empty

theorem localTests (ok : accepted w s = true) (B : bounded r w) (I : i < w.length) :
    let e := path s w (bottom w i)
    let m := level w i
    let t := colour w i
    m ≤ e.cap ∧ t ≤ r ∧ t ≤ m ∧ t ≤ e.bound m ∧
      e.tie (atCol w i) = true ∧ e.ask m (atCol w i) = true := by
  have H := List.all_eq_true.mp ok _ (List.mem_range.mpr I)
  unfold checkAt at H
  simp only [Bool.and_eq_true] at H
  dsimp only
  rw [capEq,boundEq,tieEq,askEq _ _ _ _ _ (Nat.le_refl _)]
  refine ⟨?_,B i I,of_decide_eq_true H.1.1.1.1.1,?_,?_,?_⟩
  · have L := H.1.1.1.1.2
    cases E : (bottom w i).head? <;> simp [E] at L ⊢ <;> omega
  · have L := H.1.1.1.2
    have := of_decide_eq_true H.1.1.1.1.1
    unfold middle at L
    cases E : (minima (level w) false (level w i) (bottom w i)).head? <;>
      simp [E] at L ⊢ <;> omega
  · have L := H.1.2
    cases E : (minima (level w) true (level w i) (bottom w i)).head? <;>
      rw [E] at L <;> exact L
  · have L := H.2
    unfold select
    split at L <;> rename_i E <;> rw [E] <;> exact L

theorem validForest (ok : accepted w s = true) (B : bounded r w)
    (F : Fits w n d f) :
    valid s r (path s w (before (depth w) n d)) (forget w f) := by
  induction f generalizing n d with
  | nil => trivial
  | node i cs rs hc hr =>
    obtain ⟨rfl,rfl,I,R⟩ := parts F
    have W : i < w.length := by have := I.fits; omega
    rw [forget,valid]
    rw [headEq I]
    refine ⟨localTests ok B W,?_,?_,?_⟩
    · cases rs with
      | nil => trivial
      | node j a b =>
        have G := adjacent ok I R
        rw [treeSign] at G
        exact G
    · have H := hc (children I)
      rw [beforeStep,ite_eq_left (Nat.lt_succ_self _),path] at H
      exact H
    · have H := hr R
      rw [skipBlock _ cs _ _ _ I.shape (by omega),beforeStep,ite_eq_right (Nat.lt_irrefl _)] at H
      exact H

theorem interpret (ok : accepted w s = true) (B : bounded r w) :
    domain s r (parseWord w) :=
  validForest ok B (BM4Wrapper.parsed ok).1

theorem diagonalMap (h : Below w (diagonal (r+1))) :
    domain true r (parseWord w) ∧ encode 0 (parseWord w) = w :=
  ⟨interpret (generatedBound h).1 (generatedBound h).2,faithful (generatedBound h).1⟩

#print axioms interpret
#print axioms diagonalMap

/- Structural views. These definitions use a single exit
   with its native tree as key, as in BM4View and BM4Open.
   We verify this convention against the serialized keys. -/
inductive View where
  | nil
  | exit (m t : Nat) (c : Grove) (rs : View)
  | showAt (m t : Nat) (c rs : View)

def view (b k : Nat) : Grove → View
  | .nil => .nil
  | .node m t a z =>
    if m < k then .exit m t a (view b k z)
    else .showAt (m-b) t (view b k a) (view b k z)

def display (m t : Nat) (c : Grove) (s : Bool) : View :=
  .showAt 0 t (view m (m+s.toNat) c) .nil

def order : View → View → Ordering
  | .nil,.nil => .eq
  | .nil,_ => .lt
  | _,.nil => .gt
  | .exit m i c r,.exit n j a l =>
      (native (.node m i c .nil) (.node n j a .nil)).then (order r l)
  | .exit ..,.showAt .. => .lt
  | .showAt ..,.exit .. => .gt
  | .showAt m i c r,.showAt n j a l =>
      ((compare m n).then (compare i j)).then ((order c a).then (order r l))

def out (d : Nat) : View → Key
  | .nil => []
  | .exit m i c r => [d,0,m,i] :: (flat (encode (d+1) c) ++ out d r)
  | .showAt m i c r => [d,1,m,i] :: (out (d+1) c ++ out d r)

def lowerTail (d : Nat) : Key → Prop
  | [] => True
  | a:: _ => ∃ h t, a = h :: t ∧ h < d

theorem nextRaw (d : Nat) (a : Grove) (x : Key) (h : lowerTail d x) :
    lowerTail (d+1) (flat (encode d a) ++ x) := by
  cases a with
  | nil =>
    cases x with
    | nil => trivial
    | cons i xs => obtain ⟨k,v,e,l⟩ := h; exact ⟨k,v,e,by omega⟩
  | node => exact ⟨d,_,rfl,by omega⟩

theorem nextView (d : Nat) (a : View) (x : Key) (h : lowerTail d x) :
    lowerTail (d+1) (out d a ++ x) := by
  cases a with
  | nil => exact nextRaw d .nil x h
  | exit | showAt => exact ⟨d,_,rfl,by omega⟩

theorem lessTail {x : Key} (h : lowerTail d x) (u : List Nat) (v : Key) :
    compare x ((d::u)::v) = .lt := by
  cases x with
  | nil => rfl
  | cons i xs =>
    obtain ⟨a,b,rfl,l⟩ := h
    rw [List.compare_cons_cons,List.compare_cons_cons,Nat.compare_eq_lt.mpr l]
    rfl

theorem moreTail {x : Key} (h : lowerTail d x) (u : List Nat) (v : Key) :
    compare ((d::u)::v) x = .gt := by
  rw [Std.OrientedOrd.eq_swap,lessTail h]; rfl

theorem rawSign (f g : Grove) (d : Nat) (x y : Key)
    (X : lowerTail d x) (Y : lowerTail d y) :
    compare (flat (encode d f) ++ x) (flat (encode d g) ++ y) =
      (native f g).then (compare x y) := by
  induction f generalizing g d x y with
  | nil =>
    cases g with
    | nil => rfl
    | node => exact lessTail X _ _
  | node m i a r hc hr =>
    cases g with
    | nil => exact moreTail Y _ _
    | node n j b l =>
      have H := hc b (d+1) _ _ (nextRaw d r x X) (nextRaw d l y Y)
      simp only [encode,flat,flatAppend,List.cons_append,List.append_assoc,
        List.compare_cons_cons,H,hr l d x y X Y,native,Std.compare_self,
        Ordering.eq_then,Ordering.then_assoc]

theorem viewSign (f g : View) (d : Nat) (x y : Key)
    (X : lowerTail d x) (Y : lowerTail d y) :
    compare (out d f ++ x) (out d g ++ y) =
      (order f g).then (compare x y) := by
  induction f generalizing g d x y with
  | nil =>
    cases g with
    | nil => rfl
    | exit | showAt => exact lessTail X _ _
  | exit m i a r hr =>
    cases g with
    | nil => exact moreTail Y _ _
    | showAt => simp [out,List.compare_cons_cons,order]; rfl
    | exit n j b l =>
      have H := rawSign a b (d+1) _ _ (nextView d r x X) (nextView d l y Y)
      simp only [out,List.cons_append,List.append_assoc,List.compare_cons_cons,
        H,hr l d x y X Y,order,native,Std.compare_self,Ordering.eq_then,Ordering.then_assoc]
  | showAt m i a r hc hr =>
    cases g with
    | nil => exact moreTail Y _ _
    | exit => simp [out,List.compare_cons_cons,order]; rfl
    | showAt n j b l =>
      have H := hc b (d+1) _ _ (nextView d r x X) (nextView d l y Y)
      simp only [out,List.cons_append,List.append_assoc,List.compare_cons_cons,
        H,hr l d x y X Y,order,Std.compare_self,Ordering.eq_then,Ordering.then_assoc]

open BM4Names.Cross (render line)

theorem restore {h g : Mask} (b k : Nat) (x : Word) (X : ends d x)
    (H : ∀ i, i < d → h i = g i) :
    render b k h false x = render b k g false x := by
  cases x with
  | nil => rfl
  | cons a xs =>
    obtain ⟨e,m,t⟩ := a
    have L : e < d := X _ _ rfl
    have P : push h e (decide (m < k)) = push g e (decide (m < k)) := by
      funext i
      by_cases p : e < i
      · simp [push,p,H e L]
      · simp [push,p,H i (by omega)]
    simp [render,P,H e L]

theorem after (d : Nat) (r : Grove) (x : Word) (X : ends d x) :
    ends (d+1) (encode d r ++ x) := by
  cases r with
  | nil => exact fun _ _ e => Nat.lt_succ_of_lt (X _ _ e)
  | node => intro y ys E; simp [encode] at E; rw [← E.1]; simp

theorem renderOut (b k : Nat) (f : Grove) (d : Nat) (h : Mask) (x : Word)
    (X : ends d x) :
    render b k h false (encode d f ++ x) =
    (if h d then flat (encode d f) else out d (view b k f)) ++ render b k h false x := by
  induction f generalizing d h x with
  | nil => simp [encode,flat,view,out]
  | node m i a r hc hr =>
    let g := push h d (decide (m < k))
    have H := hc (d+1) g _ (after d r x X)
    have J := hr d g x X
    have P : render b k g false x = render b k h false x :=
      restore b k x X (by intro j L; simp [g,push,Nat.not_lt.mpr (Nat.le_of_lt L)])
    rw [P] at J
    rw [J] at H
    rw [encode,List.cons_append,List.append_assoc,render]
    simp only [Bool.not_false,Bool.true_and]
    rw [H]
    cases D : h d <;> by_cases L : m < k <;>
      simp [g,push,D,L,line,view,out,flat,flatAppend,List.append_assoc]

theorem displayed (m i : Nat) (a : Grove) (strict : Bool) :
    opened (headAt m i a) strict = out 0 (display m i a strict) := by
  have H := renderOut m (m+strict.toNat) a 1 clear [] (by intro _ _ e; contradiction)
  simp [clear, render] at H
  have P : push clear 0 false = clear := by funext i; simp [push,clear]
  simp [opened,headAt,encode,display,out,render,line,P,clear] at *
  exact H

theorem exitComparison (m i n j : Nat) (a b : Grove) (s t : Bool) :
    compare (opened (headAt m i a) s) (opened (headAt n j b) t) =
      order (display m i a s) (display n j b t) := by
  rw [displayed,displayed]
  have H := viewSign (display m i a s) (display n j b t) 0 [] [] trivial trivial
  simpa using H

#print axioms exitComparison

/- All indices into the original word and all serializations
   disappear from the target predicate. -/
structure State where
  cap : Nat
  bound : Nat → Nat
  tie : Nat → Grove → Prop
  ask : Nat → Nat → Nat → View → Prop

def startState : State := ⟨0, fun _ => 0, fun _ _ => True, fun _ _ _ _ => True⟩

def under (s : Bool) (m i : Nat) (c : Grove) (e : State) : State where
  cap := m+1
  bound j := if m < j then i+1 else e.bound j
  tie j v := if m < j then True else if m = j then
               native v (.node m i c .nil) = .lt else e.tie j v
  ask b t n v := if b < m then e.ask b t n v else if t < i then e.ask m t n v else
                 if i = t then order v (display m i c (s && !(m == n))) = .lt else True

def passes (s : Bool) (r : Nat) : State → Grove → Prop
  | _,.nil => True
  | e,.node m i c a =>
    (m ≤ e.cap ∧ i ≤ r ∧ i ≤ m ∧ i ≤ e.bound m ∧
      e.tie m (.node m i c .nil) ∧ e.ask m i m (display m i c false)) ∧
    sorted (.node m i c .nil) a ∧ passes s r (under s m i c e) c ∧ passes s r e a

structure Same (e : Env) (g : State) : Prop where
  cap : e.cap = g.cap
  bound : e.bound = g.bound
  tie : ∀ m i c, e.tie (headAt m i c) = true ↔ g.tie m (.node m i c .nil)
  ask : ∀ b m i c, e.ask b (headAt m i c) = true ↔ g.ask b i m (display m i c false)

theorem start : Same empty startState :=
  ⟨rfl,rfl,by intros; simp [empty,startState],by intros; simp [empty,startState]⟩

theorem raw (m i n j : Nat) (a b : Grove) :
    compare (flat (headAt m i a).data) (flat (headAt n j b).data) =
    native (.node m i a .nil) (.node n j b .nil) := by
  have H := rawSign (.node m i a .nil) (.node n j b .nil) 0 [] [] trivial trivial
  simpa only [headAt,List.append_nil,Std.compare_self,Ordering.then_eq] using H

-- Unit tests next ≤ current, with the empty remainder least.
def first : Grove → Grove
  | .nil => .nil
  | .node m i a _ => .node m i a .nil

theorem sortedIff (m i : Nat) (a b : Grove) :
    sorted (.node m i a .nil) b ↔
      (native (first b) (.node m i a .nil)).isLE = true := by
  cases b with
  | nil => simp [sorted,first,native]
  | node n j c r =>
    rw [first,sorted,← raw,← raw,Std.OrientedOrd.eq_swap]
    cases compare (flat (headAt n j c).data) (flat (headAt m i a).data) <;> decide

theorem next {e : Env} {g : State} (E : Same e g)
    (s : Bool) (m i : Nat) (c : Grove) :
    Same (pushEnv s (headAt m i c) e) (under s m i c g) := by
  refine ⟨rfl,by simp only [pushEnv,under,headAt,E.bound],?_,?_⟩
  · intro n j a
    simp only [pushEnv,under,show (headAt m i c).m = m from rfl,
      show (headAt n j a).m = n from rfl,raw]
    split <;> simp [E.tie]
  · intro b n j a
    simp only [pushEnv,under,queryTest,show (headAt m i c).m = m from rfl,
      show (headAt n j a).m = n from rfl,show (headAt m i c).t = i from rfl,
      show (headAt n j a).t = j from rfl,exitComparison]
    by_cases l : b < m
    · simp only [ite_eq_left l,E.ask]
    simp only [ite_eq_right l]
    by_cases q : j < i
    · simp only [ite_eq_left q,E.ask]
    simp only [ite_eq_right q]
    by_cases p : i = j <;> simp [p]

theorem equivalent (s : Bool) (r : Nat) (a : Grove) {e : Env} {g : State}
    (E : Same e g) : valid s r e a ↔ passes s r g a := by
  induction a generalizing e g with
  | nil => rfl
  | node m i c a hc ha =>
    simp only [valid,passes,E.cap,E.bound,E.tie,E.ask,hc (next E s m i c),ha E]

def Trees (r : Nat) (s : Bool) := {a : Grove // passes s r startState a}
def earlier {r : Nat} {s : Bool} (a b : Trees r s) := native a.val b.val = .lt

theorem source (ok : accepted w s = true) (B : bounded r w) :
    passes s r startState (parseWord w) :=
  (equivalent s r _ start).mp (interpret ok B)

def fromSegment (x : BM4Wrapper.Segment r) : Trees r true :=
  ⟨parseWord x.val,source (generatedBound x.property).1 (generatedBound x.property).2⟩

theorem exact (x y : BM4Wrapper.Segment r) :
    native (fromSegment x).val (fromSegment y).val = compare (flat x.val) (flat y.val) :=
  comparison (generatedBound x.property).1 (generatedBound y.property).1

theorem injective {x y : BM4Wrapper.Segment r} (E : fromSegment x = fromSegment y) :
    x = y := by
  apply Subtype.ext
  have H := congrArg (fun a : Trees r true => encode 0 a.val) E
  exact (diagonalMap x.property).2.symm.trans (H.trans (diagonalMap y.property).2)

theorem segment (H : WellFounded (earlier (r:=r) (s:=true))) :
    WellFounded (fun x y : BM4Wrapper.Segment r => Below x.val y.val) := by
  apply XiForward.Tables.pull (fromSegment (r:=r)) _ H
  intro x y h
  unfold earlier
  rw [exact]
  exact BM4Wrapper.historyLt h

#print axioms sortedIff
#print axioms injective
#print axioms source
#print axioms exact
#print axioms segment
end BM4Preorder

namespace BM4Preorder

/- The weakening corresponding to BM4Theorem.Bound.inclusion
   holds on all structural trees. It requires no assumption
   that a tree has been parsed from an accepted word. -/
theorem viewLE (b k l : Nat) (h : k ≤ l) (a : Grove) :
    (order (view b l a) (view b k a)).isLE = true := by
  induction a with
  | nil => rfl
  | node m i c r hc hr =>
    by_cases low : m < k
    · simp only [view,ite_eq_left low,ite_eq_left (Nat.lt_of_lt_of_le low h),
        order,← raw,Std.compare_self,Ordering.eq_then,hr]
    by_cases mid : m < l
    · simp only [view,ite_eq_left mid,ite_eq_right low,order]; rfl
    simp only [view,ite_eq_right low,ite_eq_right mid,order,Std.compare_self,Ordering.eq_then]
    cases e : order (view b l c) (view b k c) with
    | lt => rfl
    | eq => exact hr
    | gt => rw [e] at hc; contradiction

theorem displayLE (m i : Nat) (c : Grove) (s : Bool) :
    (order (display m i c s) (display m i c false)).isLE = true := by
  simp only [display,order,Std.compare_self,Ordering.eq_then,Ordering.then_eq]
  exact viewLE m _ _ (by simp) c

theorem orderOut (a b : View) : compare (out 0 a) (out 0 b) = order a b := by
  simpa only [List.append_nil,Std.compare_self,Ordering.then_eq] using
    viewSign a b 0 [] [] trivial trivial

theorem relaxRight (v : View) (m i : Nat) (c : Grove) (s : Bool)
    (h : order v (display m i c s) = .lt) :
    order v (display m i c false) = .lt := by
  have e := displayLE m i c s
  rw [← orderOut] at h e ⊢
  exact Std.TransCmp.lt_of_lt_of_isLE h e

structure Weakens (e f : State) : Prop where
  cap : e.cap = f.cap
  bound : e.bound = f.bound
  tie : ∀ j v, e.tie j v → f.tie j v
  ask : ∀ b t n v, e.ask b t n v → f.ask b t n v

theorem Weakens.child {e f : State} (h : Weakens e f) (m i : Nat) (c : Grove) :
    Weakens (under true m i c e) (under false m i c f) := by
  refine ⟨rfl,by simp only [under,h.bound],?_,?_⟩
  · intro j v
    simp only [under]
    split
    · exact id
    split
    · exact id
    exact h.tie j v
  · intro b t n v
    simp only [under,Bool.false_and]
    split
    · exact h.ask b t n v
    split
    · exact h.ask m t n v
    split
    · exact relaxRight v m i c _
    exact id

theorem weakenPasses (r : Nat) (a : Grove) {e f : State} (h : Weakens e f)
    (p : passes true r e a) : passes false r f a := by
  induction a generalizing e f with
  | nil => trivial
  | node m i c a hc ha =>
    rw [passes] at p ⊢
    obtain ⟨⟨u,v,w,x,y,z⟩,o,q,t⟩ := p
    exact ⟨⟨h.cap ▸ u,v,w,h.bound ▸ x,h.tie _ _ y,h.ask _ _ _ _ z⟩,o,
      hc (h.child m i c) q,ha h t⟩

variable {r : Nat}

def inclusion (a : Trees r true) : Trees r false :=
  ⟨a.val,weakenPasses r a.val (e := startState)
    ⟨rfl,rfl,fun _ _ => id,fun _ _ _ _ => id⟩ a.property⟩

theorem inclusionIff (a b : Trees r true) :
    earlier (inclusion a) (inclusion b) ↔ earlier a b := Iff.rfl

theorem inclusionInj {a b : Trees r true} (h : inclusion a = inclusion b) : a = b :=
  Subtype.ext (congrArg (fun x : Trees r false => x.val) h)

theorem ordinarySegment (H : WellFounded (earlier (r:=r) (s:=false))) :
    WellFounded (fun x y : BM4Wrapper.Segment r => BM4Support.Prune.Below x.val y.val) :=
  segment (XiForward.Tables.pull inclusion (fun _ _ h => h) H)

#print axioms viewLE
#print axioms weakenPasses
#print axioms ordinarySegment
end BM4Preorder

namespace BM4Preorder
open BM4CutWitness BM4Rise BM4Scan BM4Names

def shallower (d : Nat) : Word → Prop
  | [] => True
  | a::_ => a.1 < d

theorem parseAt (a : Grove) (d n k : Nat) (w x : Word)
    (D : w.drop n = encode d a ++ x) (X : shallower d x)
    (L : (encode d a).length ≤ k) :
    forget w (parse w n d k) = a ∧ size (parse w n d k) = (encode d a).length := by
  induction a generalizing d n k x with
  | nil =>
    cases k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k =>
      have N : ¬ (n < w.length ∧ d ≤ depth w n) := by
        intro h
        have H := congrArg List.head? D
        simp only [List.head?_drop,encode,List.nil_append,List.getElem?_eq_getElem h.1] at H
        cases x with
        | nil => contradiction
        | cons i x =>
          have e : w[n] = i := Option.some.inj H
          simp only [depth,List.getElem?_eq_getElem h.1,e,Option.getD_some] at h
          exact Nat.not_lt.mpr h.2 X
      rw [parse,ite_eq_right N]
      exact ⟨rfl,rfl⟩
  | node m i c a hc ha =>
    simp only [encode,List.cons_append,List.append_assoc] at D
    simp only [encode,List.length_cons,List.length_append] at L
    cases k with
    | zero => omega
    | succ k =>
      have H := congrArg List.head? D
      simp only [List.head?_drop,List.head?_cons] at H
      have N : n < w.length ∧ d ≤ depth w n := by
        exact ⟨List.getElem?_eq_some_iff.mp H |>.choose,by simp [depth,H]⟩
      have C := congrArg List.tail D
      rw [List.tail_drop,List.tail_cons] at C
      have X' : shallower (d+1) (encode d a ++ x) := by
        cases a with
        | nil =>
          cases x with
          | nil => trivial
          | cons i x => exact Nat.lt_succ_of_lt X
        | node => exact Nat.lt_succ_self d
      obtain ⟨ce,cs⟩ := hc (d+1) (n+1) k _ C X' (by omega)
      have R := congrArg (List.drop (encode (d+1) c).length) C
      rw [List.drop_drop,List.drop_left] at R
      obtain ⟨ae,az⟩ := ha d _ k x R X (by omega)
      simp only [parse,ite_eq_left N,forget,level,colour,H,Option.getD_some,cs,ce,ae,
        size,az,encode,List.length_cons,List.length_append]
      exact ⟨trivial,by omega⟩

theorem parseEncode (a : Grove) : parseWord (encode 0 a) = a :=
  (parseAt a 0 0 _ (encode 0 a) [] (by simp) trivial (Nat.le_refl _)).1

#print axioms parseEncode
end BM4Preorder

namespace BM4Preorder
open BM4CutWitness BM4Names BM4Scan BM4Rise BM4Tie.Side
open BM4Support.Prune
variable {w : Word} {i n d r : Nat} {s : Bool} {f : Forest}

/- Reconstruct the occurrence indices independently of validity.
   The induction below remembers a level-zero ancestor on
   nonempty paths, so a positive level has a middle parent. -/
theorem numberedCopy (a : Grove) (w : Word) (d n : Nat) (x : Word)
    (D : w.drop n = encode d a ++ x) :
    ∃ f, numbered (depth w) n d f ∧ forget w f = a ∧ size f = (encode d a).length := by
  induction a generalizing n d x with
  | nil => exact ⟨.nil,trivial,rfl,rfl⟩
  | node m t c a hc ha =>
    simp only [encode,List.cons_append,List.append_assoc] at D
    have H := congrArg List.head? D
    simp only [List.head?_drop,List.head?_cons] at H
    have C := congrArg List.tail D
    rw [List.tail_drop,List.tail_cons] at C
    obtain ⟨cs,P,E,L⟩ := hc (d+1) (n+1) _ C
    have R := congrArg (List.drop (encode (d+1) c).length) C
    rw [List.drop_drop,List.drop_left] at R
    obtain ⟨rs,Q,F,M⟩ := ha d _ x R
    refine ⟨.node n cs rs,⟨rfl,by simp [depth,H],P,by rw [L]; exact Q⟩,?_,?_⟩
    · simp [forget,E,F,level,colour,H]
    · simp only [size,L,M,encode,List.length_cons,List.length_append]; omega

def orderedAt (w : Word) (i : Nat) : Prop :=
  ∀ j, near w i = some j → depth w j = depth w i →
    compare (BM4CutWitness.read w i false false) (BM4CutWitness.read w j false false) ≠ .gt

def lineage (w : Word) (d : Nat) (xs : List Nat) : Prop :=
  match xs with
  | [] => d = 0
  | j::js => d = depth w j + 1 ∧ ∃ k ∈ j::js, level w k = 0

theorem noLower (xs : List Nat) (m : Nat)
    (H : (minima (level w) false m xs).head? = none) :
    ∀ j ∈ xs, m ≤ level w j := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    by_cases l : level w k < m
    · simp [minima,l] at H
    simp [minima,l] at H
    intro j e
    rcases List.mem_cons.mp e with rfl|e
    · omega
    exact ih (by simp [H]) j e

theorem checkedAt (P : lineage w (depth w i) (bottom w i))
    (O : orderedAt w i)
    (V : let e := path s w (bottom w i)
         let m := level w i
         let t := colour w i
         m ≤ e.cap ∧ t ≤ r ∧ t ≤ m ∧ t ≤ e.bound m ∧
           e.tie (atCol w i) = true ∧ e.ask m (atCol w i) = true) :
    checkAt w s i = true ∧ colour w i ≤ r := by
  dsimp only at V
  rw [capEq,boundEq,tieEq,askEq _ _ _ _ _ (Nat.le_refl _)] at V
  obtain ⟨A,B,C,D,E,F⟩ := V
  unfold checkAt
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨decide_eq_true C,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,B⟩
  · cases L : bottom w i <;> simp [L,lineage] at A P ⊢ <;> grind
  · unfold middle
    cases L : (minima (level w) false (level w i) (bottom w i)).head? with
    | some => simp [L] at D ⊢; exact D
    | none =>
      have T := noLower _ _ L
      cases J : bottom w i with
      | nil => simp [J] at A ⊢; exact A
      | cons k xs =>
        rw [J] at P T
        obtain ⟨_,j,h,e⟩ := P
        have := T j h
        simp; omega
  · unfold orderedAt near at O
    split
    · rfl
    · rename_i j e
      by_cases G : depth w j = depth w i
      · simpa [G] using O j e G
      · simp [G]
  · cases L : (minima (level w) true (level w i) (bottom w i)).head? <;>
      rw [L] at E <;> exact E
  · unfold select at F
    split <;> rename_i L <;> rw [L] at F <;> exact F

theorem checkForest (F : Fits w n d f)
    (P : lineage w d (before (depth w) n d))
    (O : orderedAt w n)
    (V : valid s r (path s w (before (depth w) n d)) (forget w f)) :
    ∀ i, n ≤ i → i < n + size f → checkAt w s i = true ∧ colour w i ≤ r := by
  induction f generalizing n d with
  | nil => intro i L U; simp [size] at U; omega
  | node i cs rs hc hr =>
    obtain ⟨rfl,rfl,I,R⟩ := parts F
    rw [forget,valid,headEq I] at V
    obtain ⟨A,B,C,D⟩ := V
    intro j L U
    rw [size] at U
    by_cases J : j = i
    · subst j; exact checkedAt P O A
    by_cases K : j < i+1+size cs
    · apply hc (children I) _ _ _ j (by omega) K
      · rw [beforeStep,ite_eq_left (Nat.lt_succ_self _),lineage]
        refine ⟨rfl,?_⟩
        have M := A.1
        rw [capEq] at M
        cases H : before (depth w) i (depth w i) with
        | nil => exact ⟨i,by simp,by simpa [H] using M⟩
        | cons k xs =>
          rw [H] at P
          obtain ⟨_,v,h,e⟩ := P
          exact ⟨v,List.mem_cons_of_mem _ h,e⟩
      · intro k h e
        have G : depth w (i+1) = depth w i+1 := by
          cases cs with
          | nil => simp [size] at K; omega
          | node => obtain ⟨rfl,G,_⟩ := parts (children I); exact G
        simp [near,List.range_succ,G] at h
        subst k; omega
      · rw [beforeStep,ite_eq_left (Nat.lt_succ_self _),path]; exact C
    · have T := skipBlock _ cs _ _ _ I.shape (Nat.le_succ _)
      rw [beforeStep,ite_eq_right (Nat.lt_irrefl _)] at T
      apply hr R (by rw [T]; exact P) _ (by rw [T]; exact D) j (by omega) (by omega)
      cases rs with
      | nil => simp [size] at U; omega
      | node k a b =>
        obtain ⟨rfl,E,Q,_⟩ := parts R
        intro p h _
        rw [previous I.shape E] at h
        cases h
        rw [originalRead (_,a) Q,originalRead (_,cs) I,Std.OrientedOrd.eq_swap]
        change (compare (root w i cs) (root w _ a)).swap ≠ .gt
        rw [treeSign]
        exact fun e => B (by simpa [forget] using congrArg Ordering.swap e)

theorem acceptance {a : Grove} (h : passes s r startState a) :
    accepted (encode 0 a) s = true ∧ bounded r (encode 0 a) := by
  obtain ⟨g,N,E,L⟩ := numberedCopy a (encode 0 a) 0 0 [] (by simp)
  have F : Fits (encode 0 a) 0 0 g := ⟨N,by omega,by omega⟩
  have V := (equivalent s r a start).mpr h
  rw [← E] at V
  have T := checkForest F rfl (by simp [orderedAt,near]) V
  rw [Nat.zero_add,L] at T
  exact ⟨List.all_eq_true.mpr (fun i e => (T i (Nat.zero_le _) (List.mem_range.mp e)).1),
    fun i e => (T i (Nat.zero_le _) e).2⟩

#print axioms acceptance

def toTrees (x : XiForward.Forests r s) : Trees r s :=
  ⟨parseWord x.val,source x.property.1 x.property.2⟩

def toWords (a : Trees r s) : XiForward.Forests r s :=
  ⟨encode 0 a.val,acceptance a.property⟩

theorem recoverWords (x : XiForward.Forests r s) : toWords (toTrees x) = x :=
  Subtype.ext (faithful x.property.1)

theorem recoverTrees (a : Trees r s) : toTrees (toWords a) = a :=
  Subtype.ext (parseEncode a.val)

theorem earlierIff (x y : XiForward.Forests r s) :
    earlier (toTrees x) (toTrees y) ↔ XiForward.earlier x y := by
  simp only [earlier,toTrees,comparison x.property.1 y.property.1,XiForward.earlier]

theorem wordsIff (a b : Trees r s) :
    XiForward.earlier (toWords a) (toWords b) ↔ earlier a b := by
  rw [← earlierIff,recoverTrees,recoverTrees]

theorem sameWellFounded (r : Nat) (s : Bool) :
    WellFounded (XiForward.earlier (r:=r) (mode:=s)) ↔
      WellFounded (earlier (r:=r) (s:=s)) :=
  ⟨fun h => XiForward.Tables.pull toWords (fun a b => (wordsIff a b).mpr) h,
   fun h => XiForward.Tables.pull toTrees (fun x y => (earlierIff x y).mpr) h⟩

#print axioms recoverWords
#print axioms recoverTrees
#print axioms sameWellFounded
end BM4Preorder
