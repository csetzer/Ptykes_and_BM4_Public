import BM4KindsNames

/- Change the starting level of a support calculation.
   Here we use it to replace type-one nullary names by
   points, and also in reverse. This is a result on
   supports, not on the order of the marker summands. -/
namespace BM4Kinds
def shift (f : Nat → Nat) : Kind → Kind
  | .mk n v => .mk (f n) (v.map (shift f))

variable {f : Nat → Nat} {k : Kind} {n : Nat} {v h : List Kind}

theorem shiftLevel (f) (k) : (shift f k).level = f k.level := by
  cases k; rw [shift]; rfl

theorem shiftSlots (f) (k) : (shift f k).slots = k.slots.map (shift f) := by
  cases k; rw [shift]; rfl

theorem shiftStar (f) (k) : (star k).map (shift f) = star (shift f k) := by
  rw [star,star,shiftSlots,List.map_cons]

def Branch.shifted (f : Nat → Nat) (b : Branch) : Branch :=
  ⟨shift f b.name,b.retained.map (shift f),b.history.map (shift f)⟩

theorem shiftedBody (f) (b : Branch) :
    (b.shifted f).body = b.body.map (shift f) := by
  unfold Branch.body Branch.shifted
  simp only [shiftSlots,List.map_append]

-- On a given derivation the map must preserve the
-- strict inequalities which occur in its arities and
-- commute with successor from the root level upwards.
theorem transport (d : Trace n v h)
    (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (succ : ∀ i, n ≤ i → f (i+1) = f i + 1)
    (strict : ∀ k ∈ h, ∀ q ∈ k.slots, q.level < k.level → f q.level < f k.level) :
    Trace (f n) (v.map (shift f)) (h.map (shift f)) := by
  induction d with
  | empty => exact .empty
  | @single n k l ok =>
    rw [shiftStar]
    refine .single (by rw [shiftLevel]; exact mono _ _ l) ?_
    intro i t j p
    rw [← shiftStar] at t
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp t
    rw [shiftSlots] at p
    obtain ⟨b,u,rfl⟩ := List.mem_map.mp p
    rw [shiftLevel,shiftLevel]
    exact strict a m b u (ok a m b u)
  | merge _ _ a b =>
    rw [List.map_append,List.map_append]
    exact .merge (a succ fun k m => strict k (List.mem_append_left _ m))
      (b succ fun k m => strict k (List.mem_append_right _ m))
  | relist _ same ih =>
    apply Trace.relist (ih succ strict)
    intro q
    rw [List.mem_map,List.mem_map]
    exact exists_congr fun i => and_congr_left' (same i)
  | @collapse n old bs h _ low high _ a r =>
    have u := a (fun i e => succ i (Nat.le_of_succ_le e))
      (fun k m => strict k (List.mem_append_left _ m))
    rw [succ n (Nat.le_refl _),head,List.map_append,List.map_map] at u
    have top : Trace (f n + 1)
        (head (old.map (shift f)) (bs.map (Branch.shifted f))) (h.map (shift f)) := by
      rw [head,List.map_map]
      exact u
    have t := Trace.collapse top
      (by
        intro k m
        obtain ⟨j,p,rfl⟩ := List.mem_map.mp m
        rw [shiftLevel]
        exact mono _ _ (low j p))
      (by
        intro b m
        obtain ⟨j,p,rfl⟩ := List.mem_map.mp m
        change (shift f j.name).level = _
        rw [shiftLevel,high j p,succ n (Nat.le_refl _)])
      (by
        intro b m
        obtain ⟨j,p,rfl⟩ := List.mem_map.mp m
        rw [shiftedBody]
        exact r j p succ fun k e => strict k (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨j,p,e⟩)))
    simp only [result,List.flatMap_map] at t
    simp only [result,List.map_append,List.map_flatMap]
    exact t

def down := shift Nat.pred
def up := shift Nat.succ

theorem raiseTrace (d : Trace n v h) : Trace (n+1) (v.map up) (h.map up) :=
  transport (f := Nat.succ) d (fun _ _ => Nat.succ_le_succ)
    (fun _ _ => rfl) (fun _ _ _ _ => Nat.succ_lt_succ)

theorem lowerTrace (d : Trace (n+1) v h) (pf : ∀ k ∈ h, PointFree k) :
    Trace n (v.map down) (h.map down) := by
  apply transport (f := Nat.pred) d (by intros; simp only [Nat.pred_eq_sub_one]; omega) (by intros; simp only [Nat.pred_eq_sub_one]; omega)
  intro k m q p l
  cases pf k m with
  | node _ child =>
    cases child q p with
    | node pos _ => simp only [Nat.pred_eq_sub_one]; omega

theorem restore (pf : PointFree k) : up (down k) = k := by
  induction pf with
  | @node k pos _ ih =>
    cases k with
    | mk i s =>
      change 0 < i at pos
      unfold up down
      rw [shift,shift,List.map_map,Nat.succ_pred_eq_of_pos pos]
      exact congrArg (Kind.mk i) (List.map_congr_left (g := id)
        (fun x m => ih x m) |>.trans (List.map_id _))

theorem restoreList (pf : ∀ k ∈ h, PointFree k) :
    (h.map down).map up = h := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) (fun x m => restore (pf x m))).trans (List.map_id _)

theorem lowerIff (pv : ∀ k ∈ v, PointFree k) (ph : ∀ k ∈ h, PointFree k) :
    Trace (n+1) v h ↔ Trace n (v.map down) (h.map down) := by
  refine ⟨fun d => lowerTrace d ph,fun d => ?_⟩
  have e := raiseTrace d
  rw [restoreList pv,restoreList ph] at e
  exact e

-- Each derivation read above the last binding in a
-- closed word can be lowered, including its history.
theorem lowerInside {w : List Kind} (outer : Named 0 [] w)
    (inner : Trace (n+1) v h) (sub : h ⊆ w) :
    Trace n (v.map down) (h.map down) ∧
    (v.map down).map up = v ∧ (h.map down).map up = h := by
  have p : ∀ k ∈ h, PointFree k := fun k m => namedClosed outer k (sub m)
  exact ⟨lowerTrace inner p,restoreList (fun k m => p k ((projection inner k).mp m).1),
    restoreList p⟩

#print axioms transport
#print axioms lowerIff
#print axioms lowerInside
end BM4Kinds
