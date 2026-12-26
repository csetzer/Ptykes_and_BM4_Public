import Std

/- Definition 2.1(a), normalized pre-ordinal generators.
   Each list of distinct labels is in increasing order.
   Thus indices determine its internal signs. Reversing
   a cross sign supplies the opposite mixed entry, even
   when the two tuples share a label. Empty tuples work
   without exceptions. The reconstruction uses just two
   laws of a linear comparison, with no well-order premise.
   No claim that every rectangular table is realizable. -/
namespace NormalizedCross
variable {n m : Nat} {X : Type}

abbrev Cross (n m : Nat) := Fin n → Fin m → Ordering
abbrev Joint (n m : Nat) := (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → Ordering

def expand (t : Cross n m) : Joint n m
  | .inl i, .inl j => compare i.val j.val
  | .inl i, .inr j => t i j
  | .inr j, .inl i => (t i j).swap
  | .inr i, .inr j => compare i.val j.val

def restrict (a : Joint n m) : Cross n m := fun i j => a (.inl i) (.inr j)

theorem restrictExpand (t : Cross n m) : restrict (expand t) = t := rfl

variable (c : X → X → Ordering) (x : Fin n → X) (y : Fin m → X)

def increasing := ∀ i j, i < j → c (x i) (x j) = .lt

def matrix : Joint n m := fun i j => c (Sum.elim x y i) (Sum.elim x y j)

variable (self : ∀ a, c a a = .eq) (rev : ∀ a b, c b a = (c a b).swap)

include self rev in
theorem internal (h : increasing c x) (i j : Fin n) :
    compare i.val j.val = c (x i) (x j) := by
  rcases Nat.lt_trichotomy i.val j.val with a|a|a
  · exact (Nat.compare_eq_lt.mpr a).trans (h i j a).symm
  · rw [Nat.compare_eq_eq.mpr a, Fin.ext a, self]
  · rw [Nat.compare_eq_gt.mpr a, rev (x j) (x i), h j i a]
    rfl

include self rev in
theorem reconstruct (h : increasing c x) (k : increasing c y) :
    expand (restrict (matrix c x y)) = matrix c x y := by
  funext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact internal c x self rev h i j
    | inr _ => rfl
  | inr i =>
    cases j with
    | inl j => exact (rev (x j) (y i)).symm
    | inr j => exact internal c y self rev k i j

include self rev in
theorem factor {Y : Type} (F : Joint n m → Y)
    (h : increasing c x) (k : increasing c y) :
    F (expand (fun i j => c (x i) (y j))) = F (matrix c x y) :=
  congrArg F (reconstruct c x y self rev h k)

#print axioms expand
#print axioms restrictExpand
#print axioms reconstruct
#print axioms factor
end NormalizedCross
