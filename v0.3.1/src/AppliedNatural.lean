import AppliedTransport

namespace BM4Applied
open BM4Table
variable {i : Nat} {F G H K : Shape i}

theorem bothEq (p : Place F H) (q : Place G H) (r : Place H K) :
    both (p.thenPlace r) (q.thenPlace r) = rename r (both p q) := by
  funext j
  simp only [both,rename,List.map_append,List.map_ofFn,Place.thenPlace]

theorem rankEq (r : Place H K) (L : Book H) (M : Book K) (h : M = rename r L)
    (j) (u : Axis (L j)) (v : Axis (M j)) (e : fetch M j v = r.pos j (fetch L j u)) :
    v.val = u.val := by
  subst M
  have l : u.val < (distinct (rename r L j)).length := by
    rw [numbered,List.length_map]
    exact u.isLt
  have g := fetchInj (rename r L) j (e.trans (moved r L j u ⟨_,l⟩ rfl).symm)
  exact congrArg Fin.val g

theorem jointEq {x y : Joint F G} (h : x.target = y.target)
    (l : ∀ j a, (x.left.pos j a).val = (y.left.pos j a).val)
    (r : ∀ j a, (x.right.pos j a).val = (y.right.pos j a).val) : x = y := by
  rcases x with ⟨X,⟨p,_,_,_⟩,⟨q,_,_,_⟩,_⟩
  rcases y with ⟨Y,⟨u,_,_,_⟩,⟨v,_,_,_⟩,_⟩
  change X = Y at h
  subst Y
  have a : p = u := by funext j b; exact Fin.ext (l j b)
  have b : q = v := by funext j c; exact Fin.ext (r j c)
  subst u
  subst v
  rfl

theorem natural (p : Place F H) (q : Place G H) (r : Place H K) :
    union (p.thenPlace r) (q.thenPlace r) = union p q := by
  apply jointEq
  · change slice (both _ _) = slice (both p q)
    rw [bothEq,sliceEq]
  · intro j a
    apply rankEq r _ _ (bothEq p q r) j
    simp only [union,factor,fetch,nameAt,Place.thenPlace,Function.comp_apply]
  · intro j a
    apply rankEq r _ _ (bothEq p q r) j
    simp only [union,factor,fetch,nameAt,Place.thenPlace,Function.comp_apply]

#print axioms natural
end BM4Applied
