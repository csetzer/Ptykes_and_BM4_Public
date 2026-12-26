import AppliedRule

/- The budget bounds the rank of each instantiated
   child at every joint placement. Either child can
   come from either head. The recursive equation and
   its uniqueness use no admission or order laws. -/
namespace BM4Applied
open BM4Tower
variable {A I Z : Type} {s : Shapes Z}
    [DecidableEq (Node A I)] [DecidableEq Z]

theorem panelEq {i : Nat} {E : Env A I s} {v : List (Term A I Z)}
    {f g : Reply A I s i}
    (h : ∀ a ∈ v, ∀ b ∈ v, ∀ q, f a b q = g a b q) :
    putPanel i E v f = putPanel i E v g := by
  have e : (fun a b q => if a ∈ v ∧ b ∈ v then f a b q else .eq) =
      (fun a b q => if a ∈ v ∧ b ∈ v then g a b q else .eq) := by
    funext a b q
    split
    · rename_i m
      exact h a m.1 b m.2 q
    · rfl
  unfold putPanel
  rw [e]

variable (S : Syntax A I s) (i : Nat) (P : Rule A I s)

omit [DecidableEq (Node A I)] [DecidableEq Z] in
theorem inner {x y a : Term A I Z}
    (m : a ∈ S.list i x ++ S.list i y) {H : Shape i}
    (p : Place (ar s i a) H) :
    S.rank i (S.inst i a p) < max (S.rank i x) (S.rank i y) := by
  rcases List.mem_append.mp m with u|u
  · exact Nat.lt_of_lt_of_le (S.smaller i x a u H p) (Nat.le_max_left _ _)
  · exact Nat.lt_of_lt_of_le (S.smaller i y a u H p) (Nat.le_max_right _ _)

theorem stable (n m : Nat) (E : Env A I s) (x y : Term A I Z)
    (h : max (S.rank i x) (S.rank i y) < n)
    (k : max (S.rank i x) (S.rank i y) < m) :
    evaluate S i P n E x y = evaluate S i P m E x y := by
  induction n generalizing m E x y with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ k)
    | succ m =>
      rw [evaluate,evaluate]
      refine congrArg (fun D => P.cmp D x y) (panelEq ?_)
      intro a u b v q
      have l := Nat.max_lt.mpr ⟨inner S i u q.left,inner S i v q.right⟩
      exact ih m (S.add i E q.target) _ _
        (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ h))
        (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ k))

theorem equation (E : Env A I s) (x y : Term A I Z) :
    sign S i P E x y =
      P.cmp (putPanel i E (S.list i x ++ S.list i y)
        (answers S i E (sign S i P))) x y := by
  unfold sign
  rw [evaluate]
  refine congrArg (fun D => P.cmp D x y) (panelEq ?_)
  intro a u b v q
  exact stable S i P _ _ (S.add i E q.target) _ _
    (Nat.max_lt.mpr ⟨inner S i u q.left, inner S i v q.right⟩)
    (Nat.lt_succ_self _)

theorem determined (f : Env A I s → Term A I Z → Term A I Z → Ordering)
    (eqn : ∀ E x y, f E x y =
      P.cmp (putPanel i E (S.list i x ++ S.list i y) (answers S i E f)) x y) :
    sign S i P = f := by
  suffices ∀ n E x y, max (S.rank i x) (S.rank i y) < n →
      evaluate S i P n E x y = f E x y by
    funext E x y
    exact this _ _ _ _ (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ l => False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    intro E x y h
    rw [evaluate,eqn E x y]
    refine congrArg (fun D => P.cmp D x y) (panelEq ?_)
    intro a u b v q
    exact ih (S.add i E q.target) _ _ (Nat.lt_of_lt_of_le
      (Nat.max_lt.mpr ⟨inner S i u q.left,inner S i v q.right⟩)
      (Nat.le_of_lt_succ h))

#print axioms panelEq
#print axioms inner
#print axioms stable
#print axioms equation
#print axioms determined
end BM4Applied
