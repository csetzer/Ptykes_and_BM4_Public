import BM4TableSlot
import BM4TableEmbedding

/- Admission with arbitrary additional symbols at every
   stage. The provider is required to implement exactly
   the requested empty applications and their pair signs
   on the requested fragment. It need not expose the same
   surrounding table on different calls. -/
namespace BM4Table
open BM4Tower
variable {A I : Type}

theorem renameId (d i : Nat) (x : Node A I) :
    rename d i (fun _ => id) x = x := by
  induction x using rename.induct
    (motive_2 := fun u => renameWords d i (fun _ => id) u = u)
  case case1 => rfl
  case case2 j x ih => simp [renameBody,ih]
  case case3 _ ih => exact congrArg Node.word ih
  case case4 => rfl
  case case5 a x u ih h => simp [renameWords,h,ih]

variable [DecidableEq (Node A I)] (d : Nat)
    (ra : A → A → Ordering) (ci : I → I → Ordering)
    (G : Provider A I) (i : Nat) (D : Context A I)

def extendBy (v : List (Node A I)) :=
  replace D i (G.make i v (fill v (cmp d ra ci i (signs D))))

theorem visible (v : List (Node A I)) (a b : Node A I) (m : a ∈ v) (k : b ∈ v) :
    signs (extendBy d ra ci G i D v) i a b = cmp d ra ci i (signs D) a b := by
  unfold signs extendBy
  rw [same,G.entry i v _ a m b k,fillOn m k]
  rfl

def newContext (x : Node A I) := extendBy d ra ci G i D (symbols d i x)

-- On the visible names of the head, the ambient and
-- the restricted fragments have exactly the same data.
theorem headMatch (x : Node A I) :
    Match d (i+1) (supplyAt d i (domain D) x) (domain (newContext d ra ci G i D x))
      (matrixAt d ra ci i (signs D) x) (signs (newContext d ra ci G i D x))
      (fun _ => id) x := by
  constructor
  · intro j a u
    by_cases h : j = i
    · subst j
      have m := (used d i x a).mpr u.uses
      simp only [domain,newContext,extendBy,same,supplyAt,assign,ite_true,id_eq]
      exact iff_of_true (G.admits i _ _ a m) m
    · simp only [domain,newContext,extendBy,other _ _ h,supplyAt,assign,ite_eq_right h,id_eq]
  · intro j a b u v
    by_cases h : j = i
    · subst j
      have m := (used d i x a).mpr u.uses
      have k := (used d i x b).mpr v.uses
      simp only [matrixAt,put,ite_true,id_eq,fillOn m k]
      exact visible d ra ci G i D _ _ _ m k
    · simp only [matrixAt,put,ite_eq_right h,signs,newContext,extendBy,other _ _ h,id_eq]

def pairList (x y : Node A I) :=
  distinct (listing d i x ++ listing d i y)

def compareIn (x y : Node A I) :=
  cmp d ra ci (i+1) (signs (extendBy d ra ci G i D (pairList d i x y))) x y

theorem compareEq (x y : Node A I) :
    compareIn d ra ci G i D x y = cmp d ra ci i (signs D) x y := by
  refine Eq.trans ?_ (step d ra ci i (signs D) x y)
  apply cmpLocal
  intro j a b u v
  by_cases h : j = i
  · subst j
    rw [put,ite_eq_left rfl]
    exact visible d ra ci G i D _ _ _
      (jointLeft _ ((used d i x a).mpr u.uses)) (jointRight _ ((used d i y b).mpr v.uses))
  · simp only [signs,extendBy,other _ _ h,put,ite_eq_right h]

abbrev Operation (A I : Type) := Context A I → Node A I → Prop

inductive Open (F : Operation A I) : Node A I → Prop where
  | head {x}
      (bodies : ∀ b ∈ symbols d i x, Open F b)
      (record : F (newContext d ra ci G i D x) x)
      (guard : ∀ b ∈ symbols d i x, compareIn d ra ci G i D b x = .lt) :
      Open F x

def project (F : Check A I) : Operation A I := fun E => F (domain E) (signs E)

def repeatOp (F : Operation A I) : Nat → Nat → Operation A I
  | 0, _ => F
  | n+1, j => fun E => Open d ra ci G j E (repeatOp F n (j+1))

theorem reduce {F : Check A I} {H : Operation A I}
    (a : Natural d (i+1) F) (k : ∀ E x, H E x ↔ project F E x)
    (x : Node A I) :
    Open d ra ci G i D H x ↔ Bracket d ra ci i F (domain D) (signs D) x := by
  have e (y : Node A I) : H (newContext d ra ci G i D y) y ↔
      F (supplyAt d i (domain D) y) (matrixAt d ra ci i (signs D) y) y := by
    have h := a _ _ _ _ _ _ (headMatch d ra ci G i D y)
    rw [renameId] at h
    exact (k _ _).trans h
  constructor
  · intro h
    induction h with
    | @head y _ f g ih =>
      refine .intro ih ((e y).mp f) ?_
      intro b m
      rw [jointEq,← compareEq d ra ci G]
      exact g b m
  · intro h
    induction h with
    | @intro y _ f g ih =>
      refine .head ih ((e y).mpr f) ?_
      intro b m
      rw [compareEq,← jointEq]
      exact g b m

variable [DecidableEq A]

theorem restriction (U : BM4Relabel.Word A I → Prop)
    (n i : Nat) (a : i+n = d+1) (E : Context A I) (x : Node A I) :
    repeatOp d ra ci G (project (seed d ci U)) n i E x ↔
      iter d ra ci (seed d ci U) n i (domain E) (signs E) x := by
  induction n generalizing i E x with
  | zero => rfl
  | succ n ih =>
    rw [repeatOp,iter]
    exact reduce d ra ci G i E (naturalIter ra ci d U n (i+1) (by omega))
      (ih _ (by omega)) x

#print axioms headMatch
#print axioms compareEq
#print axioms restriction
end BM4Table
