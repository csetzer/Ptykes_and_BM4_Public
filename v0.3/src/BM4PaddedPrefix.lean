import BM4Padded

/- Prefix laws for the padded BM4 operation. Copy zero
   retains the entire block, even at a cut below the top
   row. Index zero therefore deletes just the last column.
   Every prefix is reachable by a finite string of these
   steps, allowing a string of length zero. -/
namespace BM4PaddedPrefix
open BM4Padded BM4Palette

theorem shiftZero (n : Nat) (w : Mat) (z m p u : Nat) (a : List Nat) :
    shift n w z m p 0 u a = a := by
  refine List.ext_getElem ?_ (fun _ _ _ => ?_) <;>
    simp only [shift,List.length_mapIdx,
      BM4ConstructiveList.atIndex,Nat.zero_mul,Nat.add_zero,ite_self]

theorem copyZero (n : Nat) (w : Mat) (z m p : Nat) (b : Mat) :
    b.mapIdx (fun i a => (shift n w z m p 0 i a.1,a.2)) = b := by
  refine List.ext_getElem ?_ (fun _ _ _ => ?_) <;>
    simp only [List.length_mapIdx,
      BM4ConstructiveList.atIndex,shiftZero]

theorem expandZero (n : Nat) (stem : Mat) (last : Col) :
    expand n stem last 0 = stem := by
  unfold expand
  dsimp only
  split
  · rfl
  · simp only [copies,List.range_succ_eq_map,List.range_zero,List.map_nil,List.map_cons,
      copyZero,List.flatten_cons,List.flatten_nil,List.append_nil,List.take_append_drop]

theorem «prefix» (n : Nat) (stem : Mat) (last : Col) (k : Nat) :
    stem <+: expand n stem last k := by
  unfold expand
  dsimp only
  split
  · exact ⟨[],List.append_nil _⟩
  · simp only [copies,List.range_succ_eq_map,List.map_cons,copyZero,List.flatten_cons,
      ← List.append_assoc,List.take_append_drop]
    exact List.prefix_append _ _

theorem truncate {n : Nat} {u v : Mat} (h : u <+: v) : Reach n v u := by
  obtain ⟨l,rfl⟩ := h
  induction l generalizing u with
  | nil => rw [List.append_nil]; exact .same
  | cons z l ih =>
    have K := Reach.step (stem:=u) (last:=z) 0 (ih (u:=u ++ [z]))
    rw [expandZero,List.append_assoc] at K
    exact K

theorem diagPrefix {n t u : Nat} (h : t ≤ u) : diag n t <+: diag n u := by
  unfold diag diagonal
  apply List.IsPrefix.map
  induction h with
  | refl => exact ⟨[],List.append_nil _⟩
  | step _ ih =>
    rw [List.range_succ (n:=_+1)]
    exact ih.trans (List.prefix_append _ _)

#print axioms «prefix»
#print axioms expandZero
#print axioms truncate
#print axioms diagPrefix

end BM4PaddedPrefix
