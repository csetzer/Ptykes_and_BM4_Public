import PtyxSuccessor

/- Codex, with access from an OpenAI grant.
   Paper II, Sections 2.3 and 7.1. Specialize the closed
   collapse to 1 + E(0). There are no labels and every
   bracket has arity zero. The two tree constructors are
   justified by inverse maps to all normalized applications.
   This file does not assume a general collapse theorem. -/
namespace PtyxTwo.Successor.Closed
open BM4Four (emptyOrder Null)

inductive Tree where
  | base
  | next (body : Tree)
  deriving DecidableEq

open Tree
abbrev Signs := Tree → Tree → Ordering

-- These facts precede any choice of the body generator.
-- No positive-arity component or label can be requested.
theorem noPoints (s : Symbol rules) : s.points.size = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨i,_⟩ := s.points.onto ⟨0,h⟩
  exact nomatch i

theorem noBinders (s : Symbol rules) (j : Fin s.names.size) :
    s.phi.ar j = 0 := by
  obtain ⟨i,rfl⟩ := StructuredPlaces.coversSlot s.names j
  exact congrFun s.arity i

/-- A tentative comparison of bodies supplies all the
    cells at arity zero. Every opening keeps the body. -/
def components (c : Signs) : Generator Tree where
  ar _ := 0
  cmp x y _ := c x y

abbrev Head (c : Signs) := App rules emptyOrder (components c).fragment

def body (c : Signs) : Tree → Option (Null (components c))
  | base => none
  | next x => some ⟨x,rfl⟩

def build (c : Signs) : Option (Null (components c)) → Tree
  | none => base
  | some x => next x.val

def head (c : Signs) (x : Tree) : Head c :=
  normalize (encode emptyOrder (body c x))

def tree {c : Signs} (z : Head c) : Tree :=
  build c (decode (expand z))

theorem treeHead (c : Signs) (x : Tree) : tree (head c x) = x := by
  rw [tree,head,expand_normalize,left]
  cases x <;> rfl

theorem headTree {c : Signs} (z : Head c) : head c (tree z) = z := by
  have e (u : Option (Null (components c))) : body c (build c u) = u := by
    cases u <;> rfl
  rw [head,tree,e,right,normalize_expand]

theorem cells {c : Signs} (z : Head c) (i j : Fin z.sym.names.size) :
    z.sym.phi.table i j = BM4Four.nullCell (c (z.v i) (z.v j)) := by
  rw [← z.fits]
  rfl

-- This reads exactly the generator places of the
-- normalized symbol. In particular there are no hidden
-- extra guard obligations at the constant.
theorem slots (c : Signs) (x : Tree) (B : Tree → Prop) :
    (∀ j, B ((head c x).v j)) ↔
      match x with
      | base => True
      | next y => B y := by
  rw [← guards,head,expand_normalize]
  cases x with
  | base => exact ⟨fun _ => trivial,fun _ i => nomatch i⟩
  | next y => exact ⟨fun f => f (),fun h _ => h⟩

def step (c : Signs) : Signs := fun x y => sign (head c x) (head c y)

theorem stepEq (c : Signs) (x y : Tree) :
    step c x y = match x,y with
      | base,base => .eq
      | base,next _ => .lt
      | next _,base => .gt
      | next u,next v => c u v := by
  rw [step,head,head,normalizeSign]
  cases x <;> cases y <;> rfl

/-- Compute comparisons by height. No admission premise
    enters the table calculation. -/
def depth : Tree → Nat
  | base => 0
  | next x => depth x + 1

def stage (seed : Signs) : Nat → Signs
  | 0 => seed
  | n+1 => step (stage seed n)

theorem stageSign (seed : Signs) (n : Nat) (x y : Tree)
    (hx : depth x < n) (hy : depth y < n) :
    stage seed n x y = compare (depth x) (depth y) := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    rw [stage,stepEq]
    cases x <;> cases y <;> simp only [depth] at *
    · rfl
    · exact (Nat.compare_eq_lt.mpr (by omega)).symm
    · exact (Nat.compare_eq_gt.mpr (by omega)).symm
    · rw [ih _ _ (by omega) (by omega)]
      simp [Nat.compare_eq_ite_lt]

def cmp : Signs := fun x y =>
  stage (fun _ _ => .eq) (max (depth x) (depth y) + 1) x y

theorem value (x y : Tree) : cmp x y = compare (depth x) (depth y) :=
  stageSign _ _ _ _ (by omega) (by omega)

/-- One step using the actual component table now returns
    the same comparison as the bounded computation. -/
theorem comparison (x y : Tree) :
    sign (head cmp x) (head cmp y) = cmp x y := by
  change step cmp x y = _
  rw [stepEq,value]
  cases x <;> cases y <;> simp only [depth]
  · rfl
  · exact (Nat.compare_eq_lt.mpr (by omega)).symm
  · exact (Nat.compare_eq_gt.mpr (by omega)).symm
  · rw [value]
    simp [Nat.compare_eq_ite_lt]

-- No alternative interpretation of the comparison rules
-- can give a different order, even without order laws.
theorem unique (c : Signs) (h : ∀ x y, sign (head c x) (head c y) = c x y) :
    c = cmp := by
  have stable (n : Nat) : stage c n = c := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stage,ih]
      exact funext fun x => funext (h x)
  funext x y
  have t := stageSign c (max (depth x) (depth y) + 1) x y (by omega) (by omega)
  rw [stable] at t
  exact t.trans (value x y).symm

theorem allComparisons (z w : Head cmp) :
    sign z w = cmp (tree z) (tree w) := by
  rw [← comparison,headTree,headTree]

def numeral : Nat → Tree
  | 0 => base
  | n+1 => next (numeral n)

theorem depthNumeral (n : Nat) : depth (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem numeralDepth (x : Tree) : numeral (depth x) = x := by
  induction x with
  | base => rfl
  | next x ih => exact congrArg next ih

theorem cmpLinear : Linear cmp := by
  constructor
  · intro x y
    rw [value,Nat.compare_eq_eq]
    exact (Function.LeftInverse.injective numeralDepth).eq_iff
  · intro x y
    rw [value,value,Nat.compare_swap]
  · intro x y z
    rw [value,value,value,Nat.compare_eq_lt,Nat.compare_eq_lt,Nat.compare_eq_lt]
    exact Nat.lt_trans

-- The final component table satisfies the order laws.
-- There is no such requirement on an arbitrary seed.
theorem componentLaws : (components cmp).Lawful := by
  intro X o
  have inj : Function.Injective (Term.name (G:=components cmp) (o:=o)) := by
    rintro ⟨a,u,h⟩ ⟨b,v,k⟩ e
    change a = b at e
    subst b
    have uv : u = v := funext fun i => Fin.elim0 i
    subst v
    rfl
  constructor
  · intro x y
    exact (cmpLinear.eq x.name y.name).trans inj.eq_iff
  · intro x y
    exact cmpLinear.rev x.name y.name
  · intro x y z
    exact cmpLinear.trans x.name y.name z.name

/-- At arity zero the opened component is unchanged.
    Test it against the retained application z. -/
def Guard (z : Head cmp) : Prop :=
  ∀ j, sign (head cmp (z.v j)) z = .lt

inductive Admitted : Head cmp → Prop where
  | intro (z : Head cmp)
      (prior : ∀ j, Admitted (head cmp (z.v j)))
      (guard : Guard z) : Admitted z

def Candidate (z : Head cmp) : Prop :=
  ∀ j, Admitted (head cmp (z.v j))

theorem admission (z : Head cmp) :
    Admitted z ↔ Candidate z ∧ Guard z := by
  constructor
  · rintro ⟨_,p,q⟩
    exact ⟨p,q⟩
  · exact fun h => .intro z h.1 h.2

theorem allAdmitted (x : Tree) : Admitted (head cmp x) := by
  induction x with
  | base =>
    apply Admitted.intro
    · rw [slots cmp base (fun u => Admitted (head cmp u))]
      trivial
    · unfold Guard
      rw [slots cmp base (fun u => sign (head cmp u) (head cmp base) = .lt)]
      trivial
  | next y ih =>
    apply Admitted.intro
    · rw [slots cmp (next y) (fun u => Admitted (head cmp u))]
      exact ih
    · unfold Guard
      rw [slots cmp (next y) (fun u => sign (head cmp u) (head cmp (next y)) = .lt)]
      change sign (head cmp y) (head cmp (next y)) = .lt
      rw [comparison,value,Nat.compare_eq_lt]
      exact Nat.lt_succ_self _

theorem exhaustive (z : Head cmp) : Admitted z := by
  have h := allAdmitted (tree z)
  rw [headTree] at h
  exact h

abbrev ClosedTerm := { z : Head cmp // Admitted z }
def closedSign (x y : ClosedTerm) := sign x.val y.val
def rank (x : ClosedTerm) := depth (tree x.val)
def term (n : Nat) : ClosedTerm :=
  ⟨head cmp (numeral n),allAdmitted _⟩

theorem rankTerm (n : Nat) : rank (term n) = n := by
  change depth (tree (head cmp (numeral n))) = n
  rw [treeHead,depthNumeral]

theorem termRank (x : ClosedTerm) : term (rank x) = x := by
  apply Subtype.ext
  change head cmp (numeral (depth (tree x.val))) = x.val
  rw [numeralDepth,headTree]

theorem closedOrder (x y : ClosedTerm) :
    closedSign x y = compare (rank x) (rank y) :=
  (allComparisons _ _).trans (value _ _)

theorem closedWF : WF closedSign := by
  refine pullWF (s:=Reindex.indices.sign) rank closedOrder ?_
  change WellFounded (fun x y : Nat => compare x y = .lt)
  simp only [Nat.compare_eq_lt]
  exact Nat.lt_wfRel.wf

-- After admission, the table of bodies used by the
-- algorithm is exactly the table of closed terms.
def asBody (z : ClosedTerm) : BM4Four.Null (components cmp) :=
  ⟨tree z.val,rfl⟩

def asClosed (u : BM4Four.Null (components cmp)) : ClosedTerm :=
  ⟨head cmp u.val,allAdmitted _⟩

theorem bodyClosed (u : BM4Four.Null (components cmp)) :
    asBody (asClosed u) = u := Subtype.ext (treeHead cmp u.val)

theorem closedBody (z : ClosedTerm) :
    asClosed (asBody z) = z := Subtype.ext (headTree z.val)

theorem closedCells (x y : ClosedTerm) :
    (components cmp).fragment.table (asBody x).val (asBody y).val =
      BM4Four.nullCell (closedSign x y) := by
  rw [closedSign,allComparisons]
  rfl

#print axioms noPoints
#print axioms noBinders
#print axioms cells
#print axioms unique
#print axioms bodyClosed
#print axioms closedBody
#print axioms closedCells
#print axioms treeHead
#print axioms headTree
#print axioms slots
#print axioms stageSign
#print axioms allComparisons
#print axioms componentLaws
#print axioms admission
#print axioms exhaustive
#print axioms rankTerm
#print axioms termRank
#print axioms closedOrder
#print axioms closedWF
end PtyxTwo.Successor.Closed
