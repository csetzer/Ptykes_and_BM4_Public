import AppliedNatural
import AppliedSeed

/- Evaluate a pair table from two placements in an
   arbitrary common ambient fragment. This works for
   mixed and positive arities as well as arity zero. -/
namespace BM4Applied
open BM4Table BM4Table.Brackets BM4Tower
variable {A I Z : Type}

variable {s : Shapes Z} {i : Nat} {H K : Shape i}

def lookup (P : Panel A I s i) (x y : Term A I Z)
    (p : Place (ar s i x) H) (q : Place (ar s i y) H) :=
  P.read x y (union p q)

theorem larger (P : Panel A I s i) (x y : Term A I Z)
    (p : Place (ar s i x) H) (q : Place (ar s i y) H) (r : Place H K) :
    lookup P x y (p.thenPlace r) (q.thenPlace r) = lookup P x y p q := by
  rw [lookup,natural,lookup]

theorem old (E : Env A I s) (x y : Node A I) (p q : Place (zero i) H) :
    lookup (E i) (.inl x) (.inl y) p q = matrix E i x y := by
  exact congrArg ((E i).read (.inl x) (.inl y)) (uniqueJoint (union p q))

variable [DecidableEq (Node A I)] [DecidableEq Z]
theorem openedAt (S : Syntax A I s) (P : Rule A I s) (E : Env A I s)
    (v : List (Term A I Z)) {x y} (a : x ∈ v) (b : y ∈ v)
    (p : Place (ar s i x) H) (q : Place (ar s i y) H) :
    let t := union p q
    lookup (putPanel i E v (answers S i E (sign S i P)) i) x y p q =
      sign S i P (S.add i E t.target) (S.inst i x t.left) (S.inst i y t.right) := by
  simp only [lookup,putPanel,dite_true,ite_eq_left (And.intro a b),answers]

#print axioms larger
#print axioms old
#print axioms openedAt
end BM4Applied
