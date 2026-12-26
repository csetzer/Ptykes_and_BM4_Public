import BM4Marker
import BM4WordInput

/- Higher rows, restricted closed order of Theorem 4.4.
   Each bracket here has an empty binder and a literal
   prefix head as its body. We cover all terms admitted
   by BM4Marker.closed, including terms outside the image
   of the source words. This is not the full collapse.

   The prefix and the active names each grow by an
   ordered sum. At depth zero only the final relabelled
   words need the original well-order hypothesis. Each
   opening test restricts an already well-ordered field.
   No well-foundedness of the lower alphabet is assumed.
   These are external Lean proofs and give no arithmetic
   derivation of the general higher forward theorem. -/

namespace BM4MarkerOrder
open BM4Marker BM4Relabel BM4WordInput

variable {A I E X : Type} {U : Word A I → Prop}
variable {r : A → A → Prop} {c : I → I → Prop}
variable {p : E → E → Prop} {s : X → X → Prop}

/-- The whole raw comparison has the transitivity and
    trichotomy laws even before checking the word field. -/
theorem rawLaws (d : Nat) (R : Tr r) (T : Tri r) (P : WO p) (S : WO s) :
    Tr (lt r d p s) ∧ Tri (lt r d p s) := by
  induction d generalizing E X with
  | zero =>
    rw [lt]
    exact ⟨sumTr (c := p) (s := Less r s) P.1
        (BM4Relabel.trans (r := r) (s := s) R S.1),
      sumTri P.2.1 (wordTri T S.2.1)⟩
  | succ d ih =>
    rw [lt]
    exact ih (sumWO P S) (sumWO P S)

private theorem smaller {B C : Type} {u : B → B → Prop} {v : C → C → Prop}
    (f : B → C) (F : ∀ {x y}, u x y → v (f x) (f y))
    (W : WellFounded v) : WellFounded u :=
  Subrelation.wf (r := InvImage v f) F (InvImage.wf f W)

private def collect {B C : Type} {P : C → Prop} :
    {z : B ⊕ C // Sum.elim (fun _ => True) P z} → B ⊕ Subtype P
  | ⟨.inl b,_⟩ => .inl b
  | ⟨.inr c,h⟩ => .inr ⟨c,h⟩

private theorem initial {P : X → Prop} (V : WellFounded p)
    (W : WellFounded (fun x y : Subtype P => s x.val y.val)) :
    WellFounded (fun x y : {z : E ⊕ X // Sum.elim (fun _ => True) P z} =>
      Sum.Lex p s x.val y.val) := by
  refine smaller collect ?_ (sumWF V W)
  rintro ⟨u,h⟩ ⟨v,g⟩ l
  cases l with
  | inl l => exact .inl l
  | sep _ _ => exact .sep _ _
  | inr l => exact .inr l

theorem validWF (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (W : WellFounded (order U r c))
    (d : Nat) (P : WO p) (S : WO s) :
    WellFounded (fun x y : Subtype (valid U r c d p s) =>
      lt r d p s x.val y.val) := by
  induction d generalizing E X with
  | zero =>
    exact initial (P := image U c s) (s := Less r s) P.2.2
      (BM4Relabel.preservation xs cover R W S.1 S.2.1 S.2.2)
  | succ d ih =>
    exact smaller (fun x => ⟨x.val,x.property.1⟩) (fun h => h)
      (ih (sumWO P S) (sumWO P S))

theorem closedWO (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (C : WO c) (W : WellFounded (order U r c))
    (d : Nat) : WO (earlier (U := U) r c d) := by
  have laws := rawLaws (r := r) d R T C C
  exact ⟨fun {_ _ _} h g => laws.1 h g,
    fun x y => (laws.2 x.val y.val).imp id (Or.imp Subtype.ext id),
    smaller (fun x => ⟨x.val,x.property.1⟩) (fun h => h)
      (validWF (r := r) (c := c) (U := U) xs cover R W d C C)⟩

theorem recover (d : Nat) (H : WellFounded (earlier (U := U) r c d)) :
    WellFounded (order U r c) :=
  smaller (embed r c d) (fun {x y} => ((embedding r c d).2 x y).mpr) H

theorem equivalence (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (C : WO c) (d : Nat) :
    WO (earlier (U := U) r c d) ↔ WO (order U r c) :=
  ⟨fun H => orderWO (r := r) (s := c) R T C.1 C.2.1 (recover d H.2.2),
    fun W => closedWO (r := r) (U := U) xs cover R T C W.2.2 d⟩

theorem palette (k t : Nat) {B : Word A (Fin (t+1)) → Prop}
    (R : Tr r) (T : Tri r) :
    WO (earlier (U := B) r (· < ·) (k-2)) ↔ WO (order B r (· < ·)) :=
  equivalence (r := r) (U := B) (c := (· < ·)) (List.finRange _) List.mem_finRange R T
    ⟨fun {_ _ _} => Fin.lt_trans, finTri _, finWF _⟩ _

#print axioms rawLaws
#print axioms closedWO
#print axioms recover
#print axioms equivalence
#print axioms palette
end BM4MarkerOrder
