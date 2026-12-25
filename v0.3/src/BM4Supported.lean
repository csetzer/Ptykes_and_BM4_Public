import BM4MarkerHeight

/- Paper II, Theorem 4.4, recursive empty-binder extension.
   Localize the whole head order at an arbitrary predicate P
   on the immediate bodies. There is no assumption on the
   ambient order of bodies outside P, and P need not be
   initial. Comparison laws on raw heads are separate from
   this well-foundedness assertion. -/

namespace BM4Supported
open BM4Marker BM4MarkerOpening BM4MarkerTransport BM4MarkerOrder
open BM4Relabel BM4WordInput

variable {A I E X : Type} {r : A → A → Prop} {p : E → E → Prop}
variable {s : X → X → Prop} {c : I → I → Prop} {U : Word A I → Prop}

theorem laws (d : Nat) (R : Tr r) (T : Tri r) (P : Tr p) (Q : Tri p)
    (S : Tr s) (V : Tri s) : Tr (lt r d p s) ∧ Tri (lt r d p s) := by
  induction d generalizing E X with
  | zero =>
    rw [lt]
    exact ⟨sumTr (c := p) (s := Less r s) P
        (BM4Relabel.trans (r := r) (s := s) R S),
      sumTri Q (wordTri T V)⟩
  | succ d ih =>
    rw [lt]
    have e : Tr (Sum.Lex p s) := sumTr (c := p) (s := s) P S
    have f := sumTri Q V
    exact ih (p := Sum.Lex p s) (s := Sum.Lex p s) e f e f

theorem supported (d : Nat) (P : X → Prop) (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (Eord : WO p) (Xord : WO (fun x y : Subtype P => s x.val y.val))
    (W : WellFounded (order U r c)) :
    WellFounded (fun x y : {h : Raw A d E X // valid U r c d p s h ∧ allUsed d h P} =>
      lt r d p s x.val y.val) := by
  let t := fun x y : Subtype P => s x.val y.val
  let B := {h : Raw A d E X // valid U r c d p s h ∧ allUsed d h P}
  let C := Subtype (valid U r c d p t)
  have F : Emb id p p := ⟨fun _ _ e => e,Iff.rfl⟩
  have G : Emb Subtype.val t s := ⟨fun _ _ e => Subtype.ext e,Iff.rfl⟩
  have lift (x : B) : ∃ h : C, act d id Subtype.val h.val = x.val := by
    obtain ⟨h,v,e,_⟩ := validLift d id Subtype.val r U c F G x.val x.property.1 (by
      rintro (b|b) m
      · exact ⟨.inl b,rfl⟩
      · exact ⟨.inr ⟨b,x.property.2 b m⟩,rfl⟩)
    exact ⟨⟨h,v⟩,e⟩
  have wf := validWF (r := r) (c := c) (U := U) xs cover R W d Eord Xord
  -- Pull accessibility back along the renaming. Each
  -- predecessor has a lift by its own support condition.
  have pull (h : C) : ∀ x : B, act d id Subtype.val h.val = x.val →
      Acc (fun x y : B => lt r d p s x.val y.val) x := by
    induction h using wf.induction with
    | h h ih =>
      intro x hx
      refine .intro _ ?_
      intro y l
      obtain ⟨k,hy⟩ := lift y
      refine ih k ((ltIff d id Subtype.val r F G k.val h.val).mp ?_) y hy
      rw [hy,hx]
      exact l
  constructor
  intro x
  obtain ⟨h,e⟩ := lift x
  exact pull h x e

#print axioms laws
#print axioms supported
end BM4Supported
