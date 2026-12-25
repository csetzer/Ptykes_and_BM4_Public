import Std

/- Paper I, normalization of names at positive type.
   Number the distinct names by first occurrence. In a
   joint fragment retain the entire first list and add
   the names new in the second list in their original
   order. Membership and the equality of joint places
   require no assumptions on the comparison tables. -/

namespace BM4Table
variable {X Y : Type} [DecidableEq X]

def distinct : List X → List X
  | [] => []
  | a :: bs => a :: (distinct bs).filter (fun b => decide (b ≠ a))

theorem distinctMem {x : X} {bs : List X} : x ∈ distinct bs ↔ x ∈ bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    rw [distinct,List.mem_cons,List.mem_filter,ih,decide_eq_true_iff,List.mem_cons]
    constructor
    · exact fun h => h.imp id And.left
    · rintro (e|m)
      · exact .inl e
      · by_cases e : x = a
        · exact .inl e
        · exact .inr ⟨m,e⟩

theorem distinctNodup (bs : List X) : (distinct bs).Nodup := by
  induction bs with
  | nil => exact .nil
  | cons a bs ih =>
    rw [distinct,List.nodup_cons]
    refine ⟨?_,List.Pairwise.filter _ ih⟩
    simp [List.mem_filter]

theorem distinctSublist (bs : List X) : (distinct bs).Sublist bs := by
  induction bs with
  | nil => exact .slnil
  | cons a bs ih => exact .cons_cons a (List.filter_sublist.trans ih)

theorem distinctFixed {bs : List X} (h : bs.Nodup) : distinct bs = bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    obtain ⟨m,k⟩ := List.nodup_cons.mp h
    rw [distinct,ih k]
    refine congrArg (List.cons a) (List.filter_eq_self.mpr ?_)
    intro x u
    exact decide_eq_true_iff.mpr (fun e => m (e ▸ u))

theorem distinctMap [DecidableEq Y] (f : X → Y) (inj : Function.Injective f)
    (bs : List X) : distinct (bs.map f) = (distinct bs).map f := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    rw [List.map_cons,distinct,ih,List.filter_map,distinct,List.map_cons]
    refine congrArg (List.cons (f a)) (congrArg (List.map f) (List.filter_congr ?_))
    intro x _
    simp only [Function.comp_apply]
    by_cases h : x = a
    · subst x; simp
    · have k : f x ≠ f a := fun e => h (inj e)
      simp [h,k]

theorem distinctAppend (u v : List X) :
    distinct (u ++ v) =
      distinct u ++ (distinct v).filter (fun x => decide (x ∉ u)) := by
  induction u with
  | nil =>
    rw [List.nil_append,distinct,List.nil_append]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons a u ih =>
    rw [List.cons_append,distinct,ih,List.filter_append,List.filter_filter,
      distinct,List.cons_append]
    refine congrArg (List.cons a) (congrArg (List.append _) (List.filter_congr ?_))
    intro x _
    rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,
      decide_eq_true_iff,List.mem_cons,not_or]

theorem distinctJoint (u v : List X) :
    distinct (distinct u ++ distinct v) = distinct (u ++ v) := by
  rw [distinctAppend,distinctFixed (distinctNodup u),distinctFixed (distinctNodup v),
    distinctAppend u v]
  refine congrArg (List.append _) (List.filter_congr ?_)
  intro x _
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  exact not_congr distinctMem

theorem jointMem {x : X} {u v : List X} :
    x ∈ distinct (u ++ v) ↔ x ∈ distinct u ∨ x ∈ distinct v := by
  rw [distinctMem,List.mem_append,distinctMem,distinctMem]

theorem jointLeft {x : X} {u : List X} (v : List X) (m : x ∈ distinct u) :
    x ∈ distinct (u ++ v) := jointMem.mpr (.inl m)

theorem jointRight (u : List X) {x : X} {v : List X} (m : x ∈ distinct v) :
    x ∈ distinct (u ++ v) := jointMem.mpr (.inr m)

theorem jointPrefix (u v : List X) : distinct u <+: distinct (u ++ v) :=
  ⟨_,(distinctAppend u v).symm⟩

def place (bs : List X) (x : X) (m : x ∈ distinct bs) : Fin (distinct bs).length :=
  ⟨(distinct bs).idxOf x,List.idxOf_lt_length_of_mem m⟩

theorem nameAt {bs : List X} {x : X} (m : x ∈ distinct bs) :
    (distinct bs)[place bs x m] = x :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem m)

theorem jointIndexEq {u v : List X} {x y : X} (a : x ∈ distinct u) (b : y ∈ distinct v) :
    place (u ++ v) x (jointLeft v a) = place (u ++ v) y (jointRight u b) ↔ x = y := by
  constructor
  · intro e
    exact (nameAt (jointLeft v a)).symm.trans
      ((congrArg (fun i : Fin (distinct (u ++ v)).length => (distinct (u ++ v))[i]) e).trans
      (nameAt (jointRight u b)))
  · rintro rfl
    rfl

theorem leftStable {u : List X} (v : List X) {x : X} (m : x ∈ distinct u) :
    (place (u ++ v) x (jointLeft v m)).val = (place u x m).val := by
  change (distinct (u ++ v)).idxOf x = (distinct u).idxOf x
  rw [distinctAppend]
  suffices ∀ (s : List X), x ∈ s → ∀ t : List X, (s ++ t).idxOf x = s.idxOf x from
    this _ m _
  intro s h t
  induction s with
  | nil => cases h
  | cons a s ih =>
    rw [List.cons_append,List.idxOf_cons,List.idxOf_cons]
    split
    · rfl
    · rename_i e
      rcases List.mem_cons.mp h with g|g
      · exact False.elim (e (beq_iff_eq.mpr g.symm))
      · rw [ih g]

theorem placeMap [DecidableEq Y] (f : X → Y) (inj : Function.Injective f)
    (bs : List X) (x : X) :
    (distinct (bs.map f)).idxOf (f x) = (distinct bs).idxOf x := by
  rw [distinctMap f inj]
  induction distinct bs with
  | nil => rfl
  | cons a s ih =>
    have e : f a = f x ↔ a = x := ⟨fun h => inj h,congrArg f⟩
    simp only [List.map_cons,List.idxOf_cons,beq_iff_eq,e,ih]

#print axioms distinctMem
#print axioms distinctNodup
#print axioms distinctMap
#print axioms distinctAppend
#print axioms distinctJoint
#print axioms placeMap
#print axioms jointIndexEq
#print axioms leftStable

end BM4Table
