import BM4MarkerOpening
import BM4MarkerOrder

/- Paper II, Theorem 4.4. At every fixed height the
   recursive empty-binder extension over d literal
   stages is well-founded whenever the word input is.
   From height two onwards the converse also holds.
   The successor step restricts a head to its admitted
   children. The raw child order need not be well-founded.
   No conclusion about the union of the stages follows
   from this induction alone. -/

namespace BM4MarkerHeight
open BM4Marker BM4MarkerOpening BM4MarkerTransport BM4MarkerOrder
open BM4Relabel BM4WordInput

variable {A I E : Type} {U : Word A I → Prop}
variable {r : A → A → Prop} {c : I → I → Prop} {p : E → E → Prop}
variable (d n : Nat)

abbrev Head (r : A → A → Prop) (p : E → E → Prop) (U : Word A I → Prop)
    (c : I → I → Prop) := Subtype (valid U r c d p (prior d r p U c n))

def headLt (x y : Head d n r p U c) :=
  lt r d p (prior d r p U c n) x.val y.val

private theorem fixed : Emb id p p := ⟨fun _ _ h => h,Iff.rfl⟩

private theorem forget : Emb Subtype.val (prior d r p U c n) (below d r p n) :=
  ⟨fun _ _ h => Subtype.ext h,Iff.rfl⟩

theorem restrictHead (x : Stage d r p U c (n+1)) :
    ∃ h : Head d n r p U c, act d id Subtype.val h.val = x.val := by
  obtain ⟨h,v,e,_⟩ := validLift d id Subtype.val r U c fixed
    (forget (U := U) (c := c) d n) x.val x.property.1 (by
      rintro (b|b) m
      · exact ⟨.inl b,rfl⟩
      · exact ⟨.inr ⟨b,x.property.2.1 b m⟩,rfl⟩)
  exact ⟨⟨h,v⟩,e⟩

noncomputable def restrict (x : Stage d r p U c (n+1)) : Head d n r p U c :=
  Classical.choose (restrictHead d n x)

theorem restrictEmb : Emb (restrict d n) (prior d r p U c (n+1)) (headLt d n) := by
  have eq (x : Stage d r p U c (n+1)) :
      act d id Subtype.val (restrict d n x).val = x.val :=
    Classical.choose_spec (restrictHead d n x)
  constructor
  · intro x y h
    apply Subtype.ext
    rw [← eq x,← eq y,h]
  · intro x y
    refine Iff.trans (ltIff d id Subtype.val r fixed
      (forget (U := U) (c := c) d n) (restrict d n x).val (restrict d n y).val).symm ?_
    rw [eq,eq]
    rfl

theorem pullWO {B C : Type} {s : B → B → Prop} {t : C → C → Prop}
    {f : B → C} (e : Emb f s t) (W : WO t) : WO s :=
  ⟨fun {_ _ _} a b => e.cmp.mp (W.1 (e.cmp.mpr a) (e.cmp.mpr b)),
    fun x y => (W.2.1 (f x) (f y)).imp e.cmp.mp (Or.imp (fun h => e.inj h) e.cmp.mp),
    Subrelation.wf (r := InvImage t f) (fun {_ _} => e.cmp.mpr) (InvImage.wf f W.2.2)⟩

theorem stageWO (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (P : WO p) (W : WellFounded (order U r c)) :
    WO (prior d r p U c n) := by
  induction n with
  | zero =>
    exact ⟨fun {x} => Empty.elim x.val,fun x => Empty.elim x.val,
      ⟨fun x => Empty.elim x.val⟩⟩
  | succ n ih =>
    have laws := rawLaws (r := r) d R T P ih
    apply pullWO (restrictEmb d n)
    exact ⟨fun {_ _ _} a b => laws.1 a b,
      fun x y => (laws.2 x.val y.val).imp id (Or.imp Subtype.ext id),
      validWF (r := r) (c := c) (U := U) xs cover R W d P ih⟩

theorem recoverWF (H : WellFounded (prior d r c U c (n+2))) :
    WellFounded (order U r c) :=
  Subrelation.wf (r := InvImage (prior d r c U c (n+2))
    (fromClosed d r U c n ∘ embed r c d))
    (fun {_ _} => (wordEmb d r U c n).cmp.mpr) (InvImage.wf _ H)

theorem heightWF (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (C : WO c) :
    WellFounded (prior d r c U c (n+2)) ↔ WellFounded (order U r c) :=
  ⟨recoverWF d n,fun W => (stageWO (r := r) (c := c) (U := U) d (n+2) xs cover R T C W).2.2⟩

theorem heightWO (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (C : WO c) :
    WO (prior d r c U c (n+2)) ↔ WO (order U r c) :=
  ⟨pullWO (wordEmb d r U c n),fun W => stageWO (r := r) (c := c) (U := U) d (n+2) xs cover R T C W.2.2⟩

theorem palette (t : Nat) {B : Word A (Fin (t+1)) → Prop}
    (R : Tr r) (T : Tri r) :
    WO (prior d r (fun x y : Fin (t+1) => x < y) B (· < ·) (n+2)) ↔ WO (order B r (· < ·)) :=
  heightWO (r := r) (U := B) (c := (· < ·)) d n (List.finRange _) List.mem_finRange R T
    ⟨fun {_ _ _} => Fin.lt_trans,finTri _,finWF _⟩

#print axioms BM4MarkerHeight.palette
#print axioms restrictEmb
#print axioms heightWF
#print axioms heightWO
end BM4MarkerHeight
