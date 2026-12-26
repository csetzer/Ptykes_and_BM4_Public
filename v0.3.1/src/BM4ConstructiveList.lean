import Std

/- In Lean 4.36 the standard proofs of several mapIdx
   lemmas depend on Classical.choice. Unfold the actual
   accumulator once and use the constructive zipIdx laws.
   The calculations still use Lean's original List.mapIdx. -/
namespace BM4ConstructiveList
variable {A B : Type} {f : Nat → A → B} {xs : List A} {a : A}

private theorem go (f : Nat → A → B) (xs : List A) (acc : Array B) :
    List.mapIdx.go f xs acc = acc.toList ++
      (xs.zipIdx acc.size).map (fun p => f p.2 p.1) := by
  induction xs generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons _ _ ih =>
    rw [List.mapIdx.go,ih,Array.toList_push,Array.size_push,List.append_assoc,
      List.zipIdx_cons,List.map_cons]
    rfl

private theorem viaZip : xs.mapIdx f = xs.zipIdx.map (fun p => f p.2 p.1) :=
  go f xs #[]

theorem atIndex {i : Nat} {h : i < (xs.mapIdx f).length} :
    (xs.mapIdx f)[i] =
      f i (xs[i]'(by simpa only [List.length_mapIdx] using h)) := by
  simp only [viaZip,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]

theorem member {b : B} (h : b ∈ xs.mapIdx f) : ∃ i h, f i (xs[i]'h) = b := by
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp h
  rw [atIndex] at e
  exact ⟨i,_,e⟩

theorem cons : (a :: xs).mapIdx f = f 0 a :: xs.mapIdx (fun i => f (i+1)) := by
  rw [viaZip,viaZip,List.zipIdx_cons,List.map_cons,List.zipIdx_succ,List.map_map]
  rfl

theorem singleton : [a].mapIdx f = [f 0 a] := rfl

theorem snoc : (xs ++ [a]).mapIdx f = xs.mapIdx f ++ [f xs.length a] := by
  rw [viaZip,viaZip,List.zipIdx_append,List.map_append,Nat.zero_add]
  rfl

#print axioms atIndex
#print axioms member
#print axioms cons
#print axioms snoc
end BM4ConstructiveList
