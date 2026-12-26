import AppliedSupport

/- An embedding of the ambient fragment does not change
   the numbered joint input, even for overlapping images. -/
namespace BM4Applied
open BM4Table
variable {i : Nat} {F G H K : Shape i}

def rename (r : Place H K) (L : Book H) : Book K := fun j => (L j).map (r.pos j)

theorem numbered (r : Place H K) (L : Book H) (j) :
    distinct (rename r L j) = (distinct (L j)).map (r.pos j) :=
  distinctMap _ (r.inj j) _

theorem moved (r : Place H K) (L : Book H) (j) (u : Axis (L j)) (v : Axis (rename r L j))
    (e : u.val = v.val) : fetch (rename r L) j v = r.pos j (fetch L j u) := by
  have h : (distinct (rename r L j))[v.val]? =
      ((distinct (L j))[u.val]?).map (r.pos j) := by
    exact (congrArg (fun l => l[v.val]?) (numbered r L j)).trans
      (by rw [List.getElem?_map,e])
  rw [List.getElem?_eq_getElem v.isLt,List.getElem?_eq_getElem u.isLt] at h
  exact Option.some.inj h

theorem sliceEq (r : Place H K) (L : Book H) : slice (rename r L) = slice L := by
  have c : (slice (rename r L)).count = (slice L).count := by
    funext j
    simp only [slice,rename,distinctMap _ (r.inj j),List.length_map]
  suffices ∀ (D E : Shape i), D.count = E.count →
      (∀ j (a : Fin (D.count j)) (b : Fin (E.count j)), a.val = b.val →
        D.data.symbol j a = E.data.symbol j b) →
      (∀ j (a b : Fin (D.count j)) (u v : Fin (E.count j)), a.val = u.val → b.val = v.val →
        D.data.pair j a b = E.data.pair j u v) → D = E by
    apply this _ _ c
    · intro j a b e
      exact (congrArg (K.data.symbol j) (moved r L j b a e.symm)).trans (r.unary j _).symm
    · intro j a b u v e f
      change K.data.pair j (fetch (rename r L) j a) (fetch (rename r L) j b) = _
      rw [moved r L j u a e.symm,moved r L j v b f.symm]
      exact (r.binary j _ _).symm
  rintro ⟨a,⟨x,y⟩⟩ ⟨b,⟨u,v⟩⟩ e f g
  change a = b at e
  subst b
  have p : x = u := by funext j k; exact f j k k rfl
  have q : y = v := by funext j k l; exact g j k l k l rfl rfl
  rw [p,q]

#print axioms sliceEq
end BM4Applied
