import BM4Padded

/- First expansions in the padded BM4 calculation.
   At the two-column seed the only possible parent is
   found in every row. Copy s changes each lower zero
   to s and leaves the final row zero. The last theorem
   identifies the result before trimming with the next
   diagonal padded by this row. -/
namespace BM4SeedExpansion
open BM4Padded BM4Palette

def seed (n : Nat) : Mat :=
  [(List.replicate n 0,0),(List.replicate n 1,1)]

theorem zero (n j : Nat) : value n (seed n) j 0 = 0 := by
  simp [value,seed,List.getElem?_replicate]
  split <;> simp

theorem one {n j : Nat} (h : j ≤ n) : value n (seed n) j 1 = 1 := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · simp [value,seed]
  · simp [value,seed,l,Nat.ne_of_lt l]

theorem ancestors {n i : Nat} (h : i ≤ n+1) : chain n (seed n) 1 i = [0] := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [chain,ih (by omega),one (Nat.le_of_succ_le_succ h),minima,zero]
    rfl

theorem cutSeed (n : Nat) : cut n (seed n) 1 = some (n,0) := by
  unfold cut
  rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.findSome?_cons,ancestors (Nat.le_refl _)]
  rfl

theorem shiftSeed (n s : Nat) :
    shift n (seed n) 1 n 0 s 0 (List.replicate n 0) = List.replicate n s := by
  apply List.ext_getElem
  · simp only [shift,List.length_mapIdx,List.length_replicate]
  intro j _ h
  rw [List.length_replicate] at h
  simp only [shift,BM4ConstructiveList.atIndex,List.getElem_replicate,
    decide_eq_true h,Bool.true_and,zero,one (Nat.le_of_lt h),
    Nat.sub_zero,Nat.mul_one,Nat.zero_add]
  rfl

theorem first (n t : Nat) :
    expand n [(List.replicate n 0,0)] (List.replicate n 1,1) t =
      (List.range (t+1)).map fun i => (List.replicate n i,0) := by
  unfold expand
  simp only [List.length_singleton,List.singleton_append]
  rw [show [(List.replicate n 0,0),(List.replicate n 1,1)] = seed n from rfl,cutSeed]
  simp only [List.take_zero,List.drop_zero,List.nil_append,copies,BM4ConstructiveList.singleton,
    shiftSeed]
  induction List.range (t+1) with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]

theorem expansion (n t : Nat) :
    expand (n+1) [(List.replicate (n+1) 0,0)] (List.replicate (n+1) 1,1) t =
      (diag n t).map (fun z => (z.1 ++ [z.2],0)) := by
  rw [first,diag,diagonal,List.map_map]
  simp only [List.replicate_succ',Function.comp_def]

#print axioms cutSeed
#print axioms shiftSeed
#print axioms first
#print axioms expansion

end BM4SeedExpansion
