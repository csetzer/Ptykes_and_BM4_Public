import BM4BracketRule

/- Independence of the height budget and the defining
   equation of the comparison, for arbitrary head rules.
   No locality or order hypothesis on P is used. -/
namespace BM4Table.Brackets
open BM4Tower
variable {A I : Type} [DecidableEq (Node A I)]
    {d i : Nat} {D : Context A I}
    {v : List (Node A I)} {f g : Node A I → Node A I → Ordering}

theorem giveEq (h : ∀ a ∈ v, ∀ b ∈ v, f a b = g a b) :
    give i D v f = give i D v g := by
  have e : indexed v f = indexed v g := by
    funext a b
    rw [indexedEq,indexedEq]
    split
    · rename_i u
      exact h _ u.1 _ u.2
    · rfl
  rw [give,give,e]

theorem inner {x y a : Node A I} (m : a ∈ pairList d i x y) :
    height d i a < max (height d i x) (height d i y) := by
  rcases jointMem.mp m with u|u
  · exact Nat.lt_of_lt_of_le (shorter ((used d i x a).mp u)) (Nat.le_max_left _ _)
  · exact Nat.lt_of_lt_of_le (shorter ((used d i y a).mp u)) (Nat.le_max_right _ _)

variable (d i : Nat) (P : Rules A I) (D : Context A I)

theorem stable (n m : Nat) (x y : Node A I)
    (h : max (height d i x) (height d i y) < n)
    (k : max (height d i x) (height d i y) < m) :
    compareAt d i P D n x y = compareAt d i P D m x y := by
  induction n generalizing m x y with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ k)
    | succ m =>
      rw [compareAt,compareAt]
      refine congrArg (fun E => P.sign E x y) (giveEq ?_)
      intro a u b v
      have l := Nat.max_lt.mpr ⟨inner u,inner v⟩
      exact ih m a b (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ h))
        (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ k))

theorem equation (x y : Node A I) :
    compareHead d i P D x y =
      P.sign (give i D (pairList d i x y) (compareHead d i P D)) x y := by
  unfold compareHead
  rw [compareAt]
  refine congrArg (fun E => P.sign E x y) (giveEq ?_)
  intro a u b v
  exact stable d i P D _ _ a b (Nat.max_lt.mpr ⟨inner u,inner v⟩)
    (Nat.lt_succ_self _)

-- In particular a proposed table calculation can be
-- verified by just checking the one-step equation.
theorem determined (f : Node A I → Node A I → Ordering)
    (e : ∀ x y, f x y = P.sign (give i D (pairList d i x y) f) x y) :
    compareHead d i P D = f := by
  suffices ∀ n x y, max (height d i x) (height d i y) < n →
      compareAt d i P D n x y = f x y by
    funext x y
    exact this _ _ _ (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ l => False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    intro x y h
    rw [compareAt,e x y]
    refine congrArg (fun E => P.sign E x y) (giveEq ?_)
    intro a u b v
    exact ih a b (Nat.lt_of_lt_of_le (Nat.max_lt.mpr ⟨inner u,inner v⟩)
      (Nat.le_of_lt_succ h))

#print axioms determined
#print axioms giveEq
#print axioms stable
#print axioms equation
end BM4Table.Brackets
