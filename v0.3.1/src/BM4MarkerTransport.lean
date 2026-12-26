import BM4Marker

/- Paper II, Theorem 4.4. Transport and restriction for all
   raw candidates of the literal marker fragment at every
   stage. The prefix and the active input can be renamed
   independently. Occurrence tracks both copies introduced
   at the next stage, even before any admission test.
   Only comparison and validity require order embeddings.
   This does not cover arbitrary recursive bracket syntax. -/

namespace BM4MarkerTransport
open BM4Marker BM4Relabel
variable {A I E X F Y : Type}

def act : (d : Nat) → {E X F Y : Type} → (E → F) → (X → Y) →
    Raw A d E X → Raw A d F Y
  | 0, _, _, _, _, f,g,h => Sum.map f (change g) h
  | d+1, _, _, _, _, f,g,h => act d (Sum.map f g) (Sum.map f g) h

variable (d : Nat) (f : E → F) (g : X → Y)

theorem actLiteral (e : E) :
    act (A := A) d f g (literal A d e) = literal A d (f e) := by
  induction d generalizing E X F Y with
  | zero => rfl
  | succ d ih => rw [act,literal,literal,ih,Sum.map_inl]

theorem actWrite (w : Word A X) :
    act d f g (write d w) = write d (change g w) := by
  induction d generalizing E X F Y with
  | zero => rfl
  | succ d ih =>
    rw [act,write,write,ih]
    simp only [change,List.map_map,Function.comp_def,Sum.map_inr]
    rfl

theorem actOccurs (h : Raw A d E X) (b : F ⊕ Y) :
    occurs d (act d f g h) b ↔ ∃ a, occurs d h a ∧ Sum.map f g a = b := by
  induction d generalizing E X F Y with
  | zero =>
    change E ⊕ Word A X at h
    cases h with
    | inl e =>
      simp only [act,Sum.map_inl,occurs]
      exact ⟨fun k => ⟨_,rfl,k.symm⟩, by rintro ⟨a,rfl,k⟩; exact k.symm⟩
    | inr w =>
      simp only [act,Sum.map_inr,occurs,change,List.mem_map]
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
  | succ d ih =>
    rw [occurs,act]
    refine Iff.trans (or_congr (ih _ _ h _) (ih _ _ h _)) ?_
    constructor
    · rintro (⟨a|a,m,e⟩|⟨a|a,m,e⟩)
      · exact ⟨a,.inl m,Sum.inl.inj e⟩
      · cases e
      · cases e
      · exact ⟨a,.inr m,Sum.inr.inj e⟩
    · rintro ⟨a,m,rfl⟩
      rw [occurs] at m
      cases m with
      | inl l => exact .inl ⟨_,l,rfl⟩
      | inr l => exact .inr ⟨_,l,rfl⟩

theorem sumInj (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Sum.map f g) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (hf (Sum.inl.inj e))
  · cases e
  · cases e
  · exact congrArg Sum.inr (hg (Sum.inr.inj e))

theorem reflectOccurs (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Raw A d E X) (a : E ⊕ X) :
    occurs d (act d f g h) (Sum.map f g a) ↔ occurs d h a := by
  rw [actOccurs]
  constructor
  · rintro ⟨b,m,e⟩
    exact (sumInj f g hf hg e) ▸ m
  · exact fun m => ⟨_,m,rfl⟩

theorem changeInj (hg : Function.Injective g) :
    Function.Injective (change (A := A) g) := by
  intro w w' h
  induction w generalizing w' with
  | nil => cases w' <;> first | rfl | cases h
  | cons a w ih =>
    cases w' with
    | nil => cases h
    | cons b w' =>
      have k := List.cons.inj h
      have ab : a = b := Prod.ext (Prod.mk.inj k.1).1 (hg (Prod.mk.inj k.1).2)
      rw [ab,ih k.2]

theorem actInj (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (act (A := A) d f g) := by
  induction d generalizing E X F Y with
  | zero => exact sumInj f _ hf (changeInj g hg)
  | succ d ih => exact ih _ _ (sumInj f g hf hg) (sumInj f g hf hg)

variable {p : E → E → Prop} {s : X → X → Prop} {q : F → F → Prop} {t : Y → Y → Prop}

theorem sumEmb (hf : Emb f p q) (hg : Emb g s t) :
    Emb (Sum.map f g) (Sum.Lex p s) (Sum.Lex q t) := by
  refine ⟨sumInj f g hf.inj hg.inj,?_⟩
  rintro (a|a) (b|b)
  · exact ⟨fun h => by cases h with | inl e => exact .inl (hf.cmp.mp e),
      fun h => by cases h with | inl e => exact .inl (hf.cmp.mpr e)⟩
  · exact ⟨fun _ => .sep _ _,fun _ => .sep _ _⟩
  · constructor <;> intro h <;> cases h
  · exact ⟨fun h => by cases h with | inr e => exact .inr (hg.cmp.mp e),
      fun h => by cases h with | inr e => exact .inr (hg.cmp.mpr e)⟩

variable (r : A → A → Prop)

theorem ltIff (hf : Emb f p q) (hg : Emb g s t) (h k : Raw A d E X) :
    lt r d q t (act d f g h) (act d f g k) ↔ lt r d p s h k := by
  induction d generalizing E X F Y with
  | zero =>
    have w : Emb (change g) (Less r s) (Less r t) :=
      ⟨changeInj g hg.inj,compareChange g hg⟩
    exact (sumEmb f _ hf w).cmp
  | succ d ih =>
    exact ih _ _ (sumEmb f g hf hg) (sumEmb f g hf hg) h k

theorem guardIff (hf : Emb f p q) (h : Raw A d E E) :
    BM4Marker.guard r d q (act d f f h) ↔ BM4Marker.guard r d p h := by
  constructor
  · intro ok a m
    apply (ltIff d f f r hf hf _ _).mp
    rw [actLiteral]
    exact ok _ ((reflectOccurs d f f hf.inj hf.inj h (.inr a)).mpr m)
  · intro ok b m
    obtain ⟨a|a,n,e⟩ := (actOccurs d f f h _).mp m
    · cases e
    · obtain rfl := (Sum.inr.inj e).symm
      rw [← actLiteral d f f]
      exact (ltIff d f f r hf hf _ _).mpr (ok a n)

variable (U : Word A I → Prop) (c : I → I → Prop)

-- Decoding a literal reads the prefix tags back off.
theorem literalDecoded : Decodes (literal A d (E := E) (X := X)) := by
  induction d generalizing E X with
  | zero => exact decodesInl
  | succ d ih => exact (ih (E := E ⊕ X) (X := E ⊕ X)).comp decodesInl

private def decodeWord (b : Y → Option X) : Word A Y → Option (Word A X)
  | [] => some []
  | (a,y) :: w => (b y).bind fun x => (decodeWord b w).map ((a,x) :: ·)

theorem changeDecoded (D : Decodes g) : Decodes (change (A := A) g) := by
  obtain ⟨b,B⟩ := D
  refine ⟨decodeWord b,?_⟩
  intro w v
  induction w generalizing v with
  | nil => cases v <;> simp [decodeWord,change]
  | cons z w ih =>
    obtain ⟨a,y⟩ := z
    cases v with
    | nil => simp [decodeWord,change,Option.bind_eq_some_iff,Option.map_eq_some_iff]
    | cons z v =>
      obtain ⟨c,x⟩ := z
      simp [decodeWord,Option.bind_eq_some_iff,Option.map_eq_some_iff,B,ih,
        change,and_assoc,and_left_comm,and_comm]

theorem actDecoded (D : Decodes f) (B : Decodes g) :
    Decodes (act (A := A) d f g) := by
  induction d generalizing E X F Y with
  | zero => exact D.sum (changeDecoded g B)
  | succ d ih => exact ih _ _ (D.sum B) (D.sum B)

theorem validDecoded (hf : Emb f p q) (hg : Emb g s t)
    (D : Decodes f) (B : Decodes g) (h : Raw A d E X) :
    valid U r c d q t (act d f g h) ↔ valid U r c d p s h := by
  induction d generalizing E X F Y with
  | zero =>
    change E ⊕ Word A X at h
    cases h with
    | inl e => rfl
    | inr w => exact naturalDecoded g hg B
  | succ d ih =>
    have hfg := sumEmb f g hf hg
    exact and_congr (ih _ _ hfg hfg (D.sum B) (D.sum B) h) (guardIff d _ r hfg h)

theorem validIff (hf : Emb f p q) (hg : Emb g s t) (h : Raw A d E X) :
    valid U r c d q t (act d f g h) ↔ valid U r c d p s h :=
  validDecoded d f g r U c hf hg (decodesOfEmb f hf) (decodesOfEmb g hg) h

private theorem wordLift (w : Word A Y)
    (m : ∀ z ∈ w, ∃ x, g x = z.2) : ∃ v, change g v = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨x,hx⟩ := m a (by simp)
    obtain ⟨v,hv⟩ := ih (fun b hb => m b (List.mem_cons_of_mem _ hb))
    refine ⟨(a.1,x)::v,?_⟩
    change (a.1,g x)::change g v = _
    rw [hx,hv]

theorem liftIff (z : Raw A d F Y) :
    (∃ h, act d f g h = z) ↔ ∀ b, occurs d z b → ∃ a, Sum.map f g a = b := by
  constructor
  · rintro ⟨h,rfl⟩ b m
    obtain ⟨a,_,e⟩ := (actOccurs d f g h b).mp m
    exact ⟨_,e⟩
  · induction d generalizing E X F Y with
    | zero =>
      intro m
      change F ⊕ Word A Y at z
      cases z with
      | inl b =>
        obtain ⟨a|a,e⟩ := m (.inl b) rfl
        · exact ⟨Sum.inl a,congrArg Sum.inl (Sum.inl.inj e)⟩
        · cases e
      | inr w =>
        have hw : ∀ u ∈ w, ∃ x, g x = u.2 := by
          intro u hu
          obtain ⟨a|a,e⟩ := m (.inr u.2) ⟨u,hu,rfl⟩
          · cases e
          · exact ⟨a,Sum.inr.inj e⟩
        obtain ⟨v,rfl⟩ := wordLift g w hw
        exact ⟨Sum.inr v,rfl⟩
    | succ d ih =>
      intro m
      apply ih (Sum.map f g) (Sum.map f g) z
      rintro (a|a) h
      · obtain ⟨b,rfl⟩ := m a (.inl h)
        exact ⟨.inl b,rfl⟩
      · obtain ⟨b,rfl⟩ := m a (.inr h)
        exact ⟨.inr b,rfl⟩

theorem validLift (hf : Emb f p q) (hg : Emb g s t) (z : Raw A d F Y)
    (hz : valid U r c d q t z)
    (m : ∀ b, occurs d z b → ∃ a, Sum.map f g a = b) :
    ∃ h, valid U r c d p s h ∧ act d f g h = z ∧
      ∀ k, act d f g k = z → k = h := by
  obtain ⟨h,rfl⟩ := (liftIff d f g z).mpr m
  exact ⟨h,(validIff d f g r U c hf hg h).mp hz,rfl,
    fun _ e => actInj d f g hf.inj hg.inj e⟩

theorem actId (h : Raw A d E X) : act d id id h = h := by
  induction d generalizing E X with
  | zero =>
    change E ⊕ Word A X at h
    cases h with
    | inl e => rfl
    | inr w =>
      change Sum.inr (change id w) = _
      have hw : change id w = w := List.map_id w
      rw [hw]
  | succ d ih =>
    have e : Sum.map (@id E) (@id X) = id := by funext x; cases x <;> rfl
    rw [act,e]
    exact ih h

theorem actComp {H Z : Type} (u : F → H) (v : Y → Z) (h : Raw A d E X) :
    act d u v (act d f g h) = act d (u ∘ f) (v ∘ g) h := by
  induction d generalizing E X F Y H Z with
  | zero =>
    change E ⊕ Word A X at h
    cases h with
    | inl e => rfl
    | inr w => exact congrArg Sum.inr (composition g v w)
  | succ d ih =>
    have e : Sum.map u v ∘ Sum.map f g = Sum.map (u ∘ f) (v ∘ g) := by
      funext x
      cases x <;> rfl
    exact (ih _ _ _ _ h).trans (by rw [e]; rfl)

theorem agreeIff (u : E → F) (v : X → Y) (h : Raw A d E X) :
    act d f g h = act d u v h ↔
      ∀ a, occurs d h a → Sum.map f g a = Sum.map u v a := by
  induction d generalizing E X F Y with
  | zero =>
    change E ⊕ Word A X at h
    cases h with
    | inl e =>
      constructor
      · intro k a m
        rw [occurs] at m
        rw [m]
        exact congrArg Sum.inl (Sum.inl.inj k)
      · exact fun h => congrArg Sum.inl (Sum.inl.inj (h _ rfl))
    | inr w =>
      change Sum.inr (α := F) (change g w) = Sum.inr (change v w) ↔ _
      rw [Sum.inr.injEq,change,change,List.map_inj_left]
      constructor
      · rintro m a ⟨z,hz,rfl⟩
        exact congrArg Sum.inr (Prod.mk.inj (m z hz)).2
      · intro m z hz
        exact Prod.ext rfl (Sum.inr.inj (m _ ⟨z,hz,rfl⟩))
  | succ d ih =>
    refine Iff.trans (ih (Sum.map f g) _ (Sum.map u v) _ h) ?_
    constructor
    · intro m a ha
      rw [occurs] at ha
      cases ha with
      | inl k => exact Sum.inl.inj (m _ k)
      | inr k => exact Sum.inr.inj (m _ k)
    · rintro m (a|a) ha
      · exact congrArg Sum.inl (m a (.inl ha))
      · exact congrArg Sum.inr (m a (.inr ha))

#print axioms actWrite
#print axioms agreeIff
#print axioms validDecoded
#print axioms validLift
end BM4MarkerTransport
