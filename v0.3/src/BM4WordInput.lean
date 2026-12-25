import BM4Relabel

/- Higher rows, Lemma 4.3, evaluated order. For m = k - 2,
   take the actual sum of the constants, the m marker
   orders (with possibly different carriers), and the
   relabelled words over the highest evaluated order.
   The reverse test needs only empty markers and the
   original palette as highest order. This checks the
   order calculation in ordinary mathematics. Realizing
   these inputs by higher presentations, the support
   and renaming laws of their tables, and the internal
   arithmetic coding remain separate obligations. -/

namespace BM4WordInput
open BM4Relabel

variable {A I L : Type} {m : Nat} {Y : Fin m → Type}
variable {U : Word A I → Prop} {r : A → A → Prop}
variable {c : I → I → Prop} {s : L → L → Prop}
variable {d : (i : Fin m) → Y i → Y i → Prop}

abbrev Field (U : Word A I → Prop) (c : I → I → Prop)
    (Y : Fin m → Type) (s : L → L → Prop) :=
  I ⊕ (PSigma Y ⊕ Subtype (image U c s))

def less (U : Word A I → Prop) (r : A → A → Prop) (c : I → I → Prop)
    (d : (i : Fin m) → Y i → Y i → Prop) (s : L → L → Prop) :
    Field U c Y s → Field U c Y s → Prop :=
  Sum.Lex c (Sum.Lex (PSigma.Lex (· < ·) d) (order (image U c s) r s))

theorem finWF (n : Nat) : WellFounded (fun i j : Fin n => i < j) :=
  InvImage.wf Fin.val Nat.lt_wfRel.wf

theorem finTri (n : Nat) : Tri (fun i j : Fin n => i < j) := by
  intro i j
  exact (Nat.lt_trichotomy i.val j.val).imp id (Or.imp Fin.ext id)

theorem sumWF (W : WellFounded c) (V : WellFounded s) :
    WellFounded (Sum.Lex c s) := by
  have left (i : I) : Acc (Sum.Lex c s) (.inl i) := by
    induction i using W.induction with
    | h i ih =>
      refine .intro _ ?_
      intro p lt
      cases lt with
      | inl l => exact ih _ l
  constructor
  rintro (i | x)
  · exact left i
  induction x using V.induction with
  | h x ih =>
    refine .intro _ ?_
    intro p lt
    cases lt with
    | sep _ _ => exact left _
    | inr l => exact ih _ l

theorem markersWF (D : ∀ i, WellFounded (d i)) :
    WellFounded (PSigma.Lex (· < ·) d) :=
  ⟨fun ⟨i,y⟩ => PSigma.lexAccessible ((finWF m).apply i) D y⟩

theorem preservation (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (V : WellFounded c) (W : WellFounded (order U r c))
    (D : ∀ i, WellFounded (d i)) (S : Tr s) (T : Tri s) (H : WellFounded s) :
    WellFounded (less U r c d s) :=
  sumWF V (sumWF (markersWF D) (BM4Relabel.preservation xs cover R W S T H))

def intoFinal (Y : Fin m → Type) (c : I → I → Prop) (x : Subtype U) :
    Field U c Y c :=
  .inr (.inr ⟨x.val, BM4Relabel.identity c x⟩)

theorem intoFinal_inj (Y : Fin m → Type) (c : I → I → Prop) :
    Function.Injective (intoFinal (U := U) Y c) := by
  intro x y e
  have h := Sum.inr.inj (Sum.inr.inj e)
  have p := congrArg Subtype.val h
  exact Subtype.ext p

theorem intoFinal_cmp (x y : Subtype U) :
    less U r c d c (intoFinal Y c x) (intoFinal Y c y) ↔ order U r c x y := by
  constructor
  · intro p
    cases p with
    | inr p => cases p with
      | inr h => exact h
  · exact fun h => .inr (.inr h)

theorem recover (H : WellFounded (less U r c d c)) : WellFounded (order U r c) :=
  Subrelation.wf (r := InvImage (less U r c d c) (intoFinal Y c))
    (fun {x y} => (intoFinal_cmp (r := r) (c := c) (d := d) x y).mpr) (InvImage.wf _ H)

/-- A transitive, total strict order with accessibility. -/
def WO (s : L → L → Prop) := Tr s ∧ Tri s ∧ WellFounded s

theorem sumTr (C : Tr c) (S : Tr s) : Tr (Sum.Lex c s) := by
  intro x y z h k
  cases h with
  | inl h =>
    cases k with
    | inl k => exact .inl (C h k)
    | sep _ _ => exact .sep _ _
  | inr h =>
    cases k with
    | inr k => exact .inr (S h k)
  | sep _ _ => cases k; exact .sep _ _

theorem sumTri (C : Tri c) (S : Tri s) : Tri (Sum.Lex c s) := by
  rintro (a | x) (b | y)
  · exact (C a b).imp Sum.Lex.inl (Or.imp (congrArg Sum.inl) Sum.Lex.inl)
  · exact .inl (.sep a y)
  · exact .inr (.inr (.sep b x))
  · exact (S x y).imp Sum.Lex.inr (Or.imp (congrArg Sum.inr) Sum.Lex.inr)

theorem markersTr (D : ∀ i, Tr (d i)) : Tr (PSigma.Lex (· < ·) d) := by
  intro a b c h k
  cases h with
  | left _ _ h =>
    cases k with
    | left _ _ k => exact .left _ _ (Fin.lt_trans h k)
    | right _ _ => exact .left _ _ h
  | right i h =>
    cases k with
    | left _ _ k => exact .left _ _ k
    | right _ k => exact .right _ (D i h k)

theorem markersTri (D : ∀ i, Tri (d i)) : Tri (PSigma.Lex (· < ·) d) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  rcases finTri m i j with h|rfl|h
  · exact .inl (.left _ _ h)
  · exact (D i x y).imp (.right i) (Or.imp (congrArg (PSigma.mk i)) (.right i))
  · exact .inr (.inr (.left _ _ h))

theorem wordTri (R : Tri r) (S : Tri s) : Tri (Less r s) := by
  intro u v
  induction u generalizing v with
  | nil => cases v with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl .nil
  | cons x u ih =>
    cases v with
    | nil => exact .inr (.inr .nil)
    | cons y v =>
      obtain ⟨a,i⟩ := x
      obtain ⟨b,j⟩ := y
      rcases R a b with h|rfl|h
      · exact .inl (.rel (.left _ _ h))
      · rcases S i j with k|rfl|k
        · exact .inl (.rel (.right _ k))
        · exact (ih v).imp List.Lex.cons (Or.imp (congrArg (List.cons _)) List.Lex.cons)
        · exact .inr (.inr (.rel (.right _ k)))
      · exact .inr (.inr (.rel (.left _ _ h)))

theorem orderWO (R : Tr r) (T : Tri r) (S : Tr s) (H : Tri s)
    {B : Word A L → Prop} (W : WellFounded (order B r s)) :
    WO (order B r s) :=
  ⟨fun {_ _ _} h k => BM4Relabel.trans (r := r) (s := s) R S h k,
    fun x y => (wordTri T H x.val y.val).imp id (Or.imp Subtype.ext id), W⟩

def Preserves (m : Nat) (U : Word A I → Prop) (r : A → A → Prop) (c : I → I → Prop) :=
  ∀ (Y : Fin m → Type) (d : (i : Fin m) → Y i → Y i → Prop), (∀ i, WO (d i)) →
    ∀ (L : Type) (s : L → L → Prop), WO s → WO (less U r c d s)

theorem sumWO (C : WO c) (S : WO s) : WO (Sum.Lex c s) :=
  ⟨sumTr (c := c) (s := s) C.1 S.1, sumTri C.2.1 S.2.1, sumWF C.2.2 S.2.2⟩

theorem markerWO (D : ∀ i, WO (d i)) : WO (PSigma.Lex (· < ·) d) :=
  ⟨markersTr (d := d) (fun i => (D i).1),
    markersTri (fun i => (D i).2.1), markersWF (fun i => (D i).2.2)⟩

theorem emptyWO : WO (fun _ _ : Empty => False) :=
  ⟨fun {x} => Empty.elim x, fun x => Empty.elim x, ⟨fun x => Empty.elim x⟩⟩

/-- Just well-foundedness, also allowing nonlinear marker orders. -/
theorem wf_iff (m : Nat) (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (C : WO c) :
    (∀ (Y : Fin m → Type) (d : (i : Fin m) → Y i → Y i → Prop),
      (∀ i, WellFounded (d i)) → ∀ (L : Type) (s : L → L → Prop),
      WO s → WellFounded (less U r c d s)) ↔ WellFounded (order U r c) := by
  constructor
  · intro P
    exact recover (P (fun _ => Empty) (fun _ _ _ => False)
      (fun _ => emptyWO.2.2) I c C)
  · intro W Y d D L s S
    exact preservation xs cover R C.2.2 W D S.1 S.2.1 S.2.2

theorem equivalence (m : Nat) (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (C : WO c) :
    Preserves m U r c ↔ WO (order U r c) := by
  constructor
  · intro P
    have H := P (fun _ => Empty) (fun _ _ _ => False) (fun _ => emptyWO) I c C
    exact orderWO (r := r) (s := c) R T C.1 C.2.1 (recover (c := c) H.2.2)
  · intro W Y d D L s S
    have V := BM4Relabel.preservation (r := r) (s := s) (c := c) (U := U)
      xs cover R W.2.2 S.1 S.2.1 S.2.2
    exact sumWO C (sumWO (markerWO D) (orderWO (r := r) (s := s) R T S.1 S.2.1 V))

theorem palette (k t : Nat) {B : Word A (Fin (t+1)) → Prop}
    (R : Tr r) (T : Tri r) :
    Preserves (k-2) B r (· < ·) ↔ WO (order B r (· < ·)) :=
  equivalence _ (List.finRange _) List.mem_finRange R T
    ⟨fun {_ _ _} => Fin.lt_trans, finTri _, finWF _⟩

#print axioms intoFinal_cmp
#print axioms preservation
#print axioms wf_iff
#print axioms equivalence
#print axioms palette
end BM4WordInput
