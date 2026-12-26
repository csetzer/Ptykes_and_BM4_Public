import AppliedRule

/- The interface concerns syntax only. In particular
   it makes no assumption about any comparison, guard,
   candidate or admission in the iterated operation. -/
namespace BM4Applied
open BM4Table BM4Table.Brackets BM4Tower
variable {A I Z : Type}
variable {s : Shapes Z} {d : Nat} {S : Syntax A I s}
    [DecidableEq (Node A I)] [DecidableEq Z]

structure Plain (d : Nat) (S : Syntax A I s) : Prop where
  requests : ∀ i x, S.list i (.inl x) = (listing d i x).map Sum.inl
  rank : ∀ i x, S.rank i (.inl x) = height d i x
  ready : ∀ i E x, S.ready i E (.inl x)
  empty : ∀ i E, S.add i E (zero i) = E
  keep : ∀ i x, S.keep i (zero i) (.inl x) = .inl x
  inst : ∀ i x, S.inst i (.inl x) (vacant (zero i)) = .inl x

structure Extends (P : Rule A I s) (Q : Rules A I) : Prop where
  ok : ∀ E x, P.ok E (.inl x) ↔ Q.test (restrict E) x
  cmp : ∀ E x y, P.cmp E (.inl x) (.inl y) = Q.sign (restrict E) x y

variable (h : Plain d S) (i : Nat) {P : Rule A I s} {Q : Rules A I}
    (e : Extends P Q)

include h
omit [DecidableEq (Node A I)] [DecidableEq Z] in
theorem emptyRead (E : Env A I s) (f : Env A I s → Term A I Z → Term A I Z → Ordering)
    (x y : Node A I) (q : Joint (zero i) (zero i)) :
    answers S i E f (.inl x) (.inl y) q = f E (.inl x) (.inl y) := by
  rw [uniqueJoint q]
  change f (S.add i E (zero i)) (S.inst i (.inl x) (vacant (zero i)))
    (S.inst i (.inl y) (vacant (zero i))) = _
  rw [h.empty,h.inst,h.inst]

include e
theorem budgets (k : Nat) (E : Env A I s) (x y : Node A I) :
    evaluate S i P k E (.inl x) (.inl y) = compareAt d i Q (restrict E) k x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [evaluate,compareAt,e.cmp]
    refine congrArg (fun D => Q.sign D x y) (putEq _ _ _ _ _ _ ?_ ?_)
    · intro a
      simp only [h.requests,List.mem_append,List.mem_map,Sum.inl.injEq,
        exists_eq_right,pairList,distinctMem]
    · intro a b
      rw [emptyRead h]
      exact ih a b

theorem signs (E : Env A I s) (x y : Node A I) :
    sign S i P E (.inl x) (.inl y) = compareHead d i Q (restrict E) x y := by
  rw [sign,h.rank,h.rank,budgets h i e]
  rfl

#print axioms signs
end BM4Applied
