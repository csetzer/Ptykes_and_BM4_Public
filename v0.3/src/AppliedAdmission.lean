import AppliedComparison

/- Projection at a single head, then induction on the
   old height. The guard uses the union of both request
   lists, even when a child asks for further names. -/
namespace BM4Applied
open BM4Table BM4Table.Brackets BM4Tower
variable {A I Z : Type}
variable {s : Shapes Z} {d : Nat} {S : Syntax A I s}
    [DecidableEq (Node A I)] [DecidableEq Z]

variable (h : Plain d S) (i : Nat) {P : Rule A I s} {Q : Rules A I}
    (e : Extends P Q)

include h
omit [DecidableEq (Node A I)] [DecidableEq Z] in
theorem fresh (b : Node A I) : body S i (.inl b) = .inl b := by
  unfold body
  rw [show identityPlace (ar s i (Sum.inl (β:=Z) b)) = vacant (zero i) from uniquePlace _]
  exact h.inst i b

include e
theorem record (E : Env A I s) (x : Node A I) :
    P.ok (putPanel i E (S.list i (.inl x)) (answers S i E (sign S i P))) (.inl x) ↔
    Q.test (give i (restrict E) (symbols d i x) (compareHead d i Q (restrict E))) x := by
  rw [e.ok]
  refine iff_of_eq (congrArg (fun D => Q.test D x) (putEq _ _ _ _ _ _ ?_ ?_))
  · intro a
    simp only [h.requests,List.mem_map,Sum.inl.injEq,exists_eq_right,symbols,distinctMem]
  · intro a b
    rw [emptyRead h,signs h i e]

theorem opened (E : Env A I s) (b x : Node A I) :
    sign S i P (S.add i E (ar s i (.inl b))) (body S i (.inl b))
      (S.keep i (ar s i (.inl b)) (.inl x)) = compareHead d i Q (restrict E) b x := by
  simp only [ar,h.empty,fresh h,h.keep,signs h i e]

theorem acceptsIff (E : Env A I s) (x : Node A I) :
    Accept S i P E (.inl x) ↔ Pass d i Q (restrict E) x := by
  have go (k : Nat) (y : Node A I) (l : height d i y < k) :
      Accept S i P E (.inl y) ↔ Pass d i Q (restrict E) y := by
    induction k generalizing y with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ k ih =>
      have sub (b : Node A I) (m : b ∈ listing d i y) :
          Accept S i P (S.add i E (ar s i (.inl b))) (body S i (.inl b)) ↔
            Pass d i Q (restrict E) b := by
        rw [ar,h.empty,fresh h]
        exact ih b (Nat.lt_of_lt_of_le (shorter ((listed d i y b).mp m)) (Nat.le_of_lt_succ l))
      constructor
      · rintro ⟨_,c,t,g⟩
        rw [h.requests] at c g
        exact .head (fun b m => (sub b (distinctMem.mp m)).mp
          (c _ (List.mem_map.mpr ⟨b,distinctMem.mp m,rfl⟩))) ((record h i e E y).mp t)
          fun b m => (opened h i e E b y).symm.trans
            (g _ (List.mem_map.mpr ⟨b,distinctMem.mp m,rfl⟩))
      · rintro ⟨c,t,g⟩
        refine .head (h.ready _ _ _) ?_ ((record h i e E y).mpr t) ?_
        · rw [h.requests]
          intro a m
          obtain ⟨b,z,rfl⟩ := List.mem_map.mp m
          exact (sub b z).mpr (c b (distinctMem.mpr z))
        · rw [h.requests]
          intro a m
          obtain ⟨b,z,rfl⟩ := List.mem_map.mp m
          exact (opened h i e E b y).trans (g b (distinctMem.mpr z))
  exact go _ x (Nat.lt_succ_self _)

omit e in
theorem iterations (base : Extends P Q) (k j : Nat) :
    Extends (iterate S P k j) (repeatFrom d Q k j) := by
  induction k generalizing j with
  | zero => exact base
  | succ k ih =>
    exact ⟨acceptsIff h j (ih (j+1)), signs h j (ih (j+1))⟩

#print axioms fresh
#print axioms record
#print axioms opened
#print axioms acceptsIff
#print axioms iterations
end BM4Applied
