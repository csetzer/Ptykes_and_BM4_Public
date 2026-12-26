import BM4TableResult

/- A name is its literal body. Compare the syntax for
   equality without consulting a comparison of bodies. -/
namespace BM4Table.Brackets
open BM4Tower BM4Tower.Node
variable {A I : Type} [DecidableEq A] [DecidableEq I]

mutual
def sameTree : Node A I → Node A I → Bool
  | atom a, atom b => decide (a = b)
  | mark j a, mark k b => decide (j = k) && sameTree a b
  | word u, word v => sameWord u v
  | atom _, mark _ _ | atom _, word _ | mark _ _, atom _ => false
  | mark _ _, word _ | word _, atom _ | word _, mark _ _ => false
def sameWord : List (A × Node A I) → List (A × Node A I) → Bool
  | [], [] => true
  | (a,x)::u, (b,y)::v => decide (a = b) && sameTree x y && sameWord u v
  | [], _::_ | _::_, [] => false
end

theorem sameTreeEq (x y : Node A I) : sameTree x y = true ↔ x = y := by
  induction x, y using sameTree.induct
      (motive_2 := fun (u v : List (A × Node A I)) => sameWord u v = true ↔ u = v) <;>
    simp_all [sameTree,sameWord,and_assoc]

def syntaxEq : DecidableEq (Node A I) :=
  fun x y => decidable_of_iff _ (sameTreeEq x y)

#print axioms syntaxEq
end BM4Table.Brackets
