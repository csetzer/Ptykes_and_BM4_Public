import BM4TowerGuard

/- Enumerate the bodies opened at slot i, in traversal
   order. Keep duplicate occurrences so that constructing
   the list needs no equality test on letters or colours. -/
namespace BM4Tower
variable {A I : Type}

private def edges (d : Nat) : Node A I → List (Nat × Node A I)
  | .atom _ => []
  | .mark j y => [(j,y)]
  | .word w => w.map fun z => (d,z.2)

private theorem edgeMem {d j : Nat} {x y : Node A I} :
    (j,y) ∈ edges d x ↔ Edge d x j y := by
  constructor
  · intro m
    cases x with
    | atom => cases m
    | mark k z =>
      cases List.mem_singleton.mp m
      exact .mark _ _
    | word w =>
      obtain ⟨⟨a,b⟩,h,e⟩ := List.mem_map.mp m
      cases e
      exact .word h
  · intro e
    cases e with
    | mark => exact List.mem_singleton.mpr rfl
    | word m => exact List.mem_map_of_mem m

def listing (d i : Nat) (x : Node A I) : List (Node A I) :=
  (edges d x).attach.flatMap fun z =>
    if i = z.val.1 then [z.val.2]
    else if i < z.val.1 then listing d i z.val.2
    else []
termination_by sizeOf x
decreasing_by exact edgeSize d (edgeMem.mp z.property)

theorem listed (d i : Nat) (x b : Node A I) :
    b ∈ listing d i x ↔ Uses d x i b := by
  induction x using (measure (fun y : Node A I => sizeOf y)).wf.induction
  rename_i x ih
  rw [listing,List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨j,y⟩,m⟩,_,h⟩
    have e := edgeMem.mp m
    change b ∈ (if i = j then [y] else if i < j then listing d i y else []) at h
    split at h
    · cases ‹i = j›
      cases List.mem_singleton.mp h
      exact .here e
    · split at h
      · exact .under e ‹i < j› ((ih y (edgeSize d e)).mp h)
      · cases h
  · intro h
    cases h with
    | here e =>
      refine ⟨⟨(i,b),edgeMem.mpr e⟩,List.mem_attach _ _,?_⟩
      simp
    | @under _ j y _ _ e l u =>
      refine ⟨⟨(j,y),edgeMem.mpr e⟩,List.mem_attach _ _,?_⟩
      simpa only [ite_eq_right (Nat.ne_of_lt l),ite_eq_left l] using (ih y (edgeSize d e)).mpr u

#print axioms listing
#print axioms listed
end BM4Tower
