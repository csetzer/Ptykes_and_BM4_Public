import AppliedArityRectangles

/- Codex and Anton Setzer. OpenAI grant-supported work.
   A joint display with no unused point has a unique
   size and ranking for each realizable rectangle. -/
namespace BM4Applied.ArityLocalLaws
open NormalizedCross

theorem exhaustiveRanks {K : Type} {n m : Nat}
    (f : K → Fin n) (g : K → Fin m)
    (ontoF : ∀ p, ∃ x, f x = p) (ontoG : ∀ p, ∃ x, g x = p)
    (same : ∀ x y, f x < f y ↔ g x < g y) :
    n = m ∧ ∀ x, (f x).val = (g x).val := by
  have rankEq (d : Nat) : ∀ x, (f x).val = d → (g x).val = d := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x fx
      rcases Nat.lt_trichotomy (g x).val d with less | eq | more
      · let p : Fin n := ⟨(g x).val,Nat.lt_trans less (fx ▸ (f x).isLt)⟩
        obtain ⟨y,fy⟩ := ontoF p
        have fv : (f y).val = (g x).val := congrArg Fin.val fy
        have lt : f y < f x := by change (f y).val < (f x).val; rw [fv,fx]; exact less
        have glt := (same y x).mp lt
        exact False.elim ((Nat.ne_of_lt glt) (ih _ less y fv))
      · exact eq
      · let p : Fin m := ⟨d,Nat.lt_trans more (g x).isLt⟩
        obtain ⟨y,gy⟩ := ontoG p
        have gv : (g y).val = d := congrArg Fin.val gy
        have lt : g y < g x := by change (g y).val < (g x).val; rw [gv]; exact more
        have flt : (f y).val < d := fx ▸ (same y x).mpr lt
        have lower := ih _ flt y rfl
        omega
  have val (x : K) : (f x).val = (g x).val := (rankEq _ x rfl).symm
  refine ⟨?_,val⟩
  rcases Nat.lt_trichotomy n m with less | eq | more
  · obtain ⟨x,e⟩ := ontoG ⟨n,less⟩
    have v := congrArg Fin.val e
    change (g x).val = n at v
    have bound := (f x).isLt
    rw [val x,v] at bound
    exact (Nat.lt_irrefl n bound).elim
  · exact eq
  · obtain ⟨x,e⟩ := ontoF ⟨m,more⟩
    have v := congrArg Fin.val e
    change (f x).val = m at v
    have bound := (g x).isLt
    rw [← val x,v] at bound
    exact (Nat.lt_irrefl m bound).elim

#print axioms exhaustiveRanks

private theorem pointsLt (n : Nat) (x y : Fin n) :
    (points n).sign x y = .lt ↔ x < y := by
  change ForestPlaced.cmp x.val y.val = .lt ↔ x.val < y.val
  unfold ForestPlaced.cmp
  by_cases h : x.val < y.val
  · simp [h]
  · by_cases k : y.val < x.val <;> simp [h,k]

theorem uniqueRectangle {a b n m : Nat}
    (u : IncreasingMap a n) (v : IncreasingMap b n)
    (u' : IncreasingMap a m) (v' : IncreasingMap b m)
    (onto : ∀ p, ∃ z, Sum.elim u.val v.val z = p)
    (onto' : ∀ p, ∃ z, Sum.elim u'.val v'.val z = p)
    (same : makeRect u v = makeRect u' v') :
    n = m ∧ (∀ i, (u.val i).val = (u'.val i).val) ∧
      (∀ j, (v.val j).val = (v'.val j).val) := by
  have cross := congrArg Subtype.val same
  have left := reconstruct (points n).sign u.val v.val
      (points n).self (points n).rev u.property v.property
  have right := reconstruct (points m).sign u'.val v'.val
      (points m).self (points m).rev u'.property v'.property
  have full : NormalizedCross.matrix (points n).sign u.val v.val =
      NormalizedCross.matrix (points m).sign u'.val v'.val :=
    left.symm.trans ((congrArg expand cross).trans right)
  have lt (i j : Fin a ⊕ Fin b) :
      Sum.elim u.val v.val i < Sum.elim u.val v.val j ↔
      Sum.elim u'.val v'.val i < Sum.elim u'.val v'.val j := by
    rw [← pointsLt, ← pointsLt]
    change NormalizedCross.matrix (points n).sign u.val v.val i j = .lt ↔
      NormalizedCross.matrix (points m).sign u'.val v'.val i j = .lt
    rw [full]
  obtain ⟨size,ranks⟩ := exhaustiveRanks _ _ onto onto' lt
  exact ⟨size,fun i => ranks (.inl i),fun j => ranks (.inr j)⟩

private theorem pointCompare (n : Nat) (x y : Fin n) :
    (points n).sign x y = compare x.val y.val := by
  change ForestPlaced.cmp x.val y.val = compare x.val y.val
  unfold ForestPlaced.cmp
  rcases Nat.lt_trichotomy x.val y.val with lt | eq | gt
  · rw [ite_eq_left lt, Nat.compare_eq_lt.mpr lt]
  · rw [eq, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)]
    exact (Nat.compare_eq_eq.mpr rfl).symm
  · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)), ite_eq_left gt]
    exact (Nat.compare_eq_gt.mpr gt).symm

theorem exhaustiveRectangle {a b : Nat} (r : PtyxTwo.Rect a b) :
    ∃ n ≤ a+b, ∃ u : IncreasingMap a n, ∃ v : IncreasingMap b n,
      (∀ p, ∃ z, Sum.elim u.val v.val z = p) ∧ makeRect u v = r := by
  obtain ⟨c,X,o,u,v,hu,hv,hc⟩ := r
  letI := PtyxTwo.pointEq o
  let listing : StructuredPlaces.Listing (Fin a ⊕ Fin b) :=
    ⟨(List.finRange a).map Sum.inl ++ (List.finRange b).map Sum.inr,
      fun z => by
        cases z with
        | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
        | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)⟩
  let q := Sum.elim u v
  let t := OrderedPlaces.normalize o listing q
  have size : t.shape.size ≤ a+b := by
    change (OrderedPlaces.sorted o listing q).length ≤ a+b
    rw [OrderedPlaces.sorted,(List.mergeSort_perm _ _).length_eq]
    have len := (BM4Table.distinctSublist (listing.order.map q)).length_le
    change (BM4Table.distinct (listing.order.map q)).length ≤ a+b
    simpa only [listing,List.length_map,List.length_append,List.length_finRange] using len
  have same (i j : Fin a ⊕ Fin b) :
      (points t.shape.size).sign (t.shape.slot i) (t.shape.slot j) =
        o.sign (q i) (q j) := by
    rw [pointCompare]
    change OrderedPlaces.internal t.shape i j = _
    rw [OrderedPlaces.internalSign, OrderedPlaces.read_normalize]
  let l : IncreasingMap a t.shape.size :=
    ⟨fun i => t.shape.slot (.inl i),fun i j h =>
      (same (.inl i) (.inl j)).trans (hu i j h)⟩
  let v' : IncreasingMap b t.shape.size :=
    ⟨fun i => t.shape.slot (.inr i),fun i j h =>
      (same (.inr i) (.inr j)).trans (hv i j h)⟩
  refine ⟨_,size,l,v',?_,?_⟩
  · intro p
    obtain ⟨i,e⟩ := t.shape.onto p
    exact ⟨i,by cases i <;> exact e⟩
  · apply Subtype.ext
    funext i j
    exact (same (.inl i) (.inr j)).trans (congrFun (congrFun hc i) j).symm

#print axioms exhaustiveRectangle
#print axioms uniqueRectangle
end BM4Applied.ArityLocalLaws
