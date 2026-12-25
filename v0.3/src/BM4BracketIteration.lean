import BM4BracketBudget

/- Compare the iterated empty-bracket rules with the
   previous implementation on old tables. Equality of
   the two comparisons holds on raw candidates before
   the admission tests are compared. -/
namespace BM4Table.Brackets
open BM4Tower
variable {A I : Type} [DecidableEq (Node A I)]
    (d : Nat) (ra : A → A → Ordering) (ci : I → I → Ordering)

theorem onList (i : Nat) (D : Context A I) (v : List (Node A I)) :
    give i D v (cmp d ra ci i (signs D)) = extendBy d ra ci plain i D v := by
  have h (f : Node A I → Node A I → Ordering) : indexed v f = fill v f := by
    funext a b
    exact indexedEq v f a b
  rw [give,h,plainEmpty]
  rfl

theorem nextSign (i : Nat) (P : Rules A I)
    (k : ∀ E, P.sign E = cmp d ra ci (i+1) (signs E)) (D : Context A I) :
    compareHead d i P D = cmp d ra ci i (signs D) := by
  apply determined
  intro x y
  rw [k,onList]
  exact (compareEq d ra ci plain i D x y).symm

variable [DecidableEq A] (U : BM4Relabel.Word A I → Prop)

theorem stageSign (n i : Nat) (a : i + n = d+1) (D : Context A I) :
    (stages d ra ci U n i).sign D = cmp d ra ci i (signs D) := by
  induction n generalizing i D with
  | zero =>
    change i = d+1 at a
    subst i
    rfl
  | succ n ih => exact nextSign d ra ci i _ (ih (i+1) (by omega)) D

omit [DecidableEq A] in
theorem asOpen (i : Nat) (P : Rules A I) (D : Context A I)
    (k : compareHead d i P D = cmp d ra ci i (signs D))
    (x : Node A I) :
    Pass d i P D x ↔ Open d ra ci plain i D P.test x := by
  have q (y : Node A I) :
      give i D (symbols d i y) (compareHead d i P D) =
      newContext d ra ci plain i D y := by rw [k,onList]; rfl
  have g (b y : Node A I) :
      compareHead d i P D b y = compareIn d ra ci plain i D b y := by
    rw [k,compareEq]
  constructor
  · intro h
    induction h with
    | @head y _ t l ih =>
      rw [q] at t
      exact .head ih t fun b m => (g b y).symm.trans (l b m)
  · intro h
    induction h with
    | @head y _ t l ih =>
      rw [← q] at t
      exact .head ih t fun b m => (g b y).trans (l b m)

theorem stageTest (n i : Nat) (a : i+n = d+1) (D : Context A I) (x : Node A I) :
    (stages d ra ci U n i).test D x ↔
      iter d ra ci (seed d ci U) n i (domain D) (signs D) x := by
  induction n generalizing i D x with
  | zero => rfl
  | succ n ih =>
    have k := stageSign d ra ci U (n+1) i a D
    exact (asOpen d ra ci i (stages d ra ci U n (i+1)) D k x).trans
      (reduce d ra ci plain i D (naturalIter ra ci d U n (i+1) (by omega))
        (ih (i+1) (by omega)) x)

#print axioms stageSign
#print axioms stageTest
end BM4Table.Brackets
