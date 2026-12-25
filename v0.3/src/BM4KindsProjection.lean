import BM4Kinds

/- Uniform projection. The support of the result is
   exactly the history restricted to levels still open.
   A higher kind erased from an intermediate stage leaves
   a trace of every one of its slots. No order on the
   symbols, table laws or opening comparisons are used. -/
namespace BM4Kinds
variable {n : Nat} {v h : List Kind} {k : Kind}

theorem projection (d : Trace n v h) (q : Kind) :
    q ∈ v ↔ q ∈ h ∧ q.level ≤ n := by
  induction d with
  | empty => simp
  | single l p =>
    exact ⟨fun m => ⟨m,(valid (.single l p)).level _ m⟩,And.left⟩
  | merge _ _ a b =>
    rw [List.mem_append,List.mem_append,a,b,or_and_right]
  | relist _ e ih => exact (e q).symm.trans ih
  | @collapse n old bs h upper low high bodies a r =>
    have t := valid upper
    rw [List.mem_append]
    constructor
    · intro m
      rcases List.mem_append.mp m with p|p
      · exact ⟨.inl (a.mp (List.mem_append_left _ p)).1,low q p⟩
      obtain ⟨b,j,e⟩ := List.mem_flatMap.mp p
      have m := (r b j).mp (List.mem_append_right _ e)
      exact ⟨.inr (List.mem_flatMap.mpr ⟨b,j,m.1⟩),m.2⟩
    · rintro ⟨p|p,l⟩
      · exact List.mem_append_left _ (lower high (a.mpr ⟨p,Nat.le_succ_of_le l⟩) l)
      obtain ⟨b,j,e⟩ := List.mem_flatMap.mp p
      exact retainedBody t high j ((r b j).mpr ⟨e,l⟩)

theorem erased (d : Trace n v h) (m : k ∈ h) (l : n < k.level) :
    Proper k ∧ k.slots ⊆ h := by
  induction d with
  | empty => contradiction
  | single b p =>
    exact False.elim (Nat.not_lt_of_ge ((valid (.single b p)).level _ m) l)
  | merge _ _ a b =>
    rcases List.mem_append.mp m with e|e
    · exact ⟨(a e l).1,fun _ g => List.mem_append_left _ ((a e l).2 g)⟩
    · exact ⟨(b e l).1,fun _ g => List.mem_append_right _ ((b e l).2 g)⟩
  | relist _ _ ih => exact ih m l
  | @collapse n old bs h upper low high bodies a r =>
    rcases List.mem_append.mp m with e|e
    · have t : Proper k ∧ k.slots ⊆ h := by
        rcases Nat.eq_or_lt_of_le l with f|f
        · have p := (projection upper k).mpr ⟨e,Nat.le_of_eq f.symm⟩
          refine ⟨(valid upper).proper _ p,?_⟩
          intro j s
          exact ((projection upper j).mp ((valid upper).top p f.symm (.tail _ s))).1
        · exact a e f
      exact ⟨t.1,fun _ g => List.mem_append_left _ (t.2 g)⟩
    obtain ⟨b,j,f⟩ := List.mem_flatMap.mp e
    have t := r b j f l
    exact ⟨t.1,fun _ g => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b,j,t.2 g⟩)⟩

-- Close the property of visible kinds under adjoining
-- a higher centre with these lower slots.
theorem propagate (d : Trace n v h) (P : Kind → Prop)
    (base : ∀ q ∈ v, P q)
    (step : ∀ q, n < q.level → (∀ u ∈ q.slots, P u) → P q) :
    ∀ q ∈ h, P q := by
  suffices ∀ j, ∀ q ∈ h, q.level ≤ j → P q from fun q m => this _ q m (Nat.le_refl _)
  intro j
  induction j with
  | zero =>
    intro q m e
    exact base _ ((projection d q).mpr ⟨m,Nat.le_trans e (Nat.zero_le _)⟩)
  | succ j ih =>
    intro q m e
    rcases Nat.lt_or_ge n q.level with l|l
    · obtain ⟨p,t⟩ := erased d m l
      exact step q l fun u a => ih u (t a) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (p _ a) e))
    · exact base q ((projection d q).mpr ⟨m,l⟩)

inductive PointFree : Kind → Prop where
  | node {k : Kind} (positive : 0 < k.level)
      (children : ∀ u ∈ k.slots, PointFree u) : PointFree k

theorem noSlots (p : Proper k) (e : k.level = 1)
    (a : ∀ q ∈ k.slots, 0 < q.level) : k.slots = [] := by
  cases s : k.slots with
  | nil => rfl
  | cons q qs =>
    have m : q ∈ k.slots := s.symm ▸ List.mem_cons_self
    have l := p q m
    rw [e] at l
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ l) (a q m))

theorem finalInput (d : Trace 1 v h) (empty : ∀ q ∈ v, 0 < q.level)
    (m : k ∈ v) : k.level = 1 ∧ k.slots = [] := by
  have a := valid d
  have l := Nat.le_antisymm (a.level _ m) (empty _ m)
  exact ⟨l,noSlots (a.proper _ m) l (fun _ j => empty _ (a.top m l (.tail _ j)))⟩

-- Includes both the last remaining generator input
-- and the completely closed term (n = 0).
theorem hereditary (d : Trace n v h) (small : n ≤ 1)
    (empty : ∀ q ∈ v, 0 < q.level) : ∀ q ∈ h, PointFree q := by
  apply propagate d
  · intro q m
    have l := (valid d).level q m
    have pos := empty q m
    have e : n = 1 := Nat.le_antisymm small (Nat.le_trans pos l)
    subst n
    exact .node pos (by rw [(finalInput d empty m).2]; simp)
  · exact fun _ l t => .node (Nat.lt_of_le_of_lt (Nat.zero_le _) l) t

theorem closed (d : Trace 0 [] h) : ∀ q ∈ h, PointFree q :=
  hereditary d (by decide) (by simp)

theorem nullary (d : Trace 0 [] h) (m : k ∈ h) (e : k.level = 1) :
    k.slots = [] := by
  have p := erased d m (by omega)
  refine noSlots p.1 e ?_
  intro q t
  cases closed d q (p.2 t) with
  | node pos _ => exact pos

#print axioms projection
#print axioms erased
#print axioms propagate
#print axioms finalInput
#print axioms hereditary
#print axioms closed
#print axioms nullary
end BM4Kinds
