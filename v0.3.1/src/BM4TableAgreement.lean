import BM4TableCorrect
import BM4TableLocal
import BM4TableFit

/- A partial table on the old names need only be right
   where the supplied names occur. In particular it need
   not be a linear order off the finite fragment. -/
namespace BM4Table
open BM4Tower BM4Relabel BM4JointTable
variable {A I : Type} (d : Nat)

def Covers (i : Nat) (B : Supply A I) (x : Node A I) :=
  ∀ j b, j < i → Uses d x j b → B j b

def Agrees (L : Node A I → Node A I → Prop)
    (i : Nat) (B : Supply A I) (T : Tables A I) :=
  ∀ j, j < i → ∀ a b, B j a → B j b → Accurate L (T j) a b

theorem unique {l : Node A I → Node A I → Prop} {f g : Node A I → Node A I → Ordering}
    {x y} (a : Accurate l f x y) (b : Accurate l g x y) : f x y = g x y :=
  signEq (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm)

variable {r : A → A → Prop} {c : I → I → Prop}
    {ra : A → A → Ordering} {ci : I → I → Ordering}
    (R : Correct r ra) (C : Correct c ci)
    {i : Nat} {B : Supply A I} {T : Tables A I}

include R C in
theorem accurate {x y : Node A I}
    (H : Agrees (BM4Tower.lt r c) i B T)
    (X : Covers d i B x) (Y : Covers d i B y) :
    Accurate (BM4Tower.lt r c) (cmp d ra ci i T) x y := by
  let S : Tables A I := fun _ => cmp d ra ci 0 T
  have good : ∀ j, Correct (BM4Tower.lt r c) (S j) := fun _ => correctZero d R C T
  have e := cmpLocal d ra ci i T S x y (fun j u v a b =>
    unique (H j a.lt u v (X j u a.lt a.uses) (Y j v b.lt b.uses)) (good j u v))
  unfold Accurate
  rw [e]
  exact correct d R C i S (fun j _ => good j) x y

variable [DecidableEq A]

-- The head first requests its immediate names. The word
-- test consults only comparisons between those names.
def seed (ci : I → I → Ordering) (U : Word A I → Prop)
    (B : Supply A I) (T : Tables A I) (x : Node A I) :=
  (∀ j b, Edge d x j b → B j b) ∧
  match x with
  | .atom _ => True
  | .mark j _ => j < d
  | .word w => ∃ u, U u ∧ fits ci (T d) u w = true

include C in
theorem seedEq [DecidableEq I] (U : Word A I → Prop) (H : Agrees (BM4Tower.lt r c) (d+1) B T)
    (x : Node A I) : seed d ci U B T x ↔ initial d r c U B x := by
  unfold seed initial start
  rw [and_comm]
  apply and_congr_left
  intro e
  cases x with
  | atom => rfl
  | mark => rfl
  | word w =>
    exact imageTest C U w (fun _ x a _ y b =>
      H d (Nat.lt_succ_self _) x y (e _ _ (.word a)) (e _ _ (.word b)))

#print axioms accurate
#print axioms seedEq
end BM4Table
