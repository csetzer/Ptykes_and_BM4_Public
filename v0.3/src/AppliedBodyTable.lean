import AppliedTyped

/- Evaluate at the actual higher tables on the joint
   support. The two keys may be old or new. -/
namespace BM4Applied
open BM4Table BM4Table.Brackets BM4Tower
variable {A I Z : Type}

variable {i : Nat} {b : Sizes i} {s : Shapes Z}
    [DecidableEq (Node A I)] [DecidableEq Z]
    (S : Syntax A I s) (P : Rule A I s) (E : Env A I s)
    (D : Tuple b) (v : List (Term A I Z)) {x y : Term A I Z}
    (a : x ∈ v) (c : y ∈ v)

include a c in
theorem readBodies (p : Place (ar s i x) (encode D)) (q : Place (ar s i y) (encode D)) :
    let t := union p q
    let T := part D (both p q)
    total (H:=encode D) (putPanel i E v (answers S i E (sign S i P)) i) x y p.pos q.pos =
      sign S i P (S.add i E (encode T)) (S.inst i x t.left) (S.inst i y t.right) := by
  intro t T
  have h : encode T = t.target := sliceCode D _
  rw [totalAt,h]
  exact openedAt S P E v a c p q

variable {B : Bindings Z} (G : Syntax A I (codes B)) (R : Rule A I (codes B))
    (F : Env A I (codes B))

theorem newGuard {u : Term A I Z} (ok : Accept G i R F u)
    (z : Z) (m : Sum.inr z ∈ G.list i u) :
    let H := encode (B i z).contents
    Accept G i R (G.add i F H) (body G i (.inr z)) ∧
      sign G i R (G.add i F H) (body G i (.inr z)) (G.keep i H u) = .lt := by
  cases ok with
  | head _ children _ guard => exact ⟨children _ m,guard _ m⟩

#print axioms readBodies
#print axioms newGuard
end BM4Applied
