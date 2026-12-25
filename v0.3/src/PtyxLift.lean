import PtyxSupport

/- Exact image condition following Proposition 2.13.
   Finite tuples of witnesses are assembled by induction.
   No decision procedure for either image is used. -/
namespace PtyxTwo
open OrderedPlaces (Order)
variable {A B : Type}

def Covered {I : Type} (f : A → B) (v : I → B) : Prop :=
  ∀ i, ∃ a, f a = v i

theorem tuple {n : Nat} (f : A → B) (v : Fin n → B) (h : Covered f v) :
    ∃ u, f ∘ u = v := by
  induction n with
  | zero => exact ⟨Fin.elim0,funext fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a,e⟩ := h 0
    obtain ⟨w,k⟩ := ih (fun j => v j.succ) (fun j => h j.succ)
    refine ⟨Fin.cases a w,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ j => exact congrFun k j

variable {S C X Y E F : Type} {Q : Rules S C} {o : Order X} {p : Order Y}
  {D : Fragment E C} {D' : Fragment F C}
  (f : Embedding o p) (g : Renaming D D')

theorem lift_iff (w : App Q p D') :
    (∃ z, move f g z = w) ↔ Covered f.map w.u ∧ Covered g.map w.v := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨fun i => ⟨z.u i,rfl⟩,fun j => ⟨z.v j,rfl⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨u,h⟩ := tuple _ _ a
    obtain ⟨v,k⟩ := tuple _ _ b
    have inc : NormalizedCross.increasing o.sign u := by
      intro i j t
      rw [← f.keep]
      exact ((show NormalizedCross.increasing p.sign (f.map ∘ u) by
        rw [h]; exact w.inc) i j t)
    have inj : Function.Injective v := by
      intro i j e
      apply w.inj
      rw [← k]
      exact congrArg g.map e
    have fits : restrict D v = w.sym.phi := by
      rw [← g.restrict_eq,k]
      exact w.fits
    refine ⟨⟨w.sym,u,v,inc,inj,fits⟩,?_⟩
    change App.mk w.sym (f.map ∘ u) (g.map ∘ v) _ _ _ = w
    simp only [h,k]

variable [DecidableEq E] [DecidableEq F]

theorem rawLift_iff (w : Raw Q p D') :
    (∃ z, rename f g z = w) ↔ Covered f.map w.pts ∧ Covered g.map w.ids := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨fun i => ⟨z.pts i,rfl⟩,fun j => ⟨z.ids j,rfl⟩⟩
  · rintro ⟨a,b⟩
    letI := pointEq p
    have pts : Covered f.map (normalize w).u := by
      intro i
      have t := (pointSupport (normalize w) _).mp ⟨i,rfl⟩
      rw [expand_normalize] at t
      obtain ⟨j,e⟩ := t
      rw [← e]
      exact a j
    have ids : Covered g.map (normalize w).v := by
      intro i
      have t := (nameSupport (normalize w) _).mp ⟨i,rfl⟩
      rw [expand_normalize] at t
      obtain ⟨j,e⟩ := t
      rw [← e]
      exact b j
    obtain ⟨z,h⟩ := (lift_iff f g (normalize w)).mpr ⟨pts,ids⟩
    exact ⟨expand z, by rw [← expand_move,h,expand_normalize]⟩

theorem rename_inj : Function.Injective (rename (Q:=Q) f g) := by
  letI := pointEq o
  letI := pointEq p
  intro x y h
  have e := congrArg normalize h
  rw [natural,natural] at e
  exact (Function.LeftInverse.injective expand_normalize) (move_inj f g e)

#print axioms tuple
#print axioms lift_iff
#print axioms rawLift_iff
#print axioms rename_inj
end PtyxTwo
