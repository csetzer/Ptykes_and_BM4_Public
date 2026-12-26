import BM4Relabel

/- Paper II, Theorem 4.4, specialized to the relabelling
   operation. These are the actual candidates reached using
   nullary brackets on constants and literal markers, plus
   other candidates with the same restriction on bodies.
   We do not implement brackets on arbitrary recursive
   bodies, fresh binders or the general forward theorem.

   E lists the earlier summands, including constants. X
   is the order of the highest active nullary applications.
   At a successor stage the old prefix is E + X (the last
   marker stores x : X). The next input is a SECOND copy
   of E + X. Its names are empty brackets on the corresponding
   literal prefix heads. The two copies have distinct roles
   even when they have the same underlying order.
   At the final step use E = X = the constant palette. -/

namespace BM4Marker
open BM4Relabel
variable {A I E X : Type}

-- d counts the intervening collapses before closing at 0.
-- A raw candidate has a prefix head or a word head.
def Raw (A : Type) : Nat → Type → Type → Type
  | 0, E, X => E ⊕ Word A X
  | d+1, E, X => Raw A d (E ⊕ X) (E ⊕ X)

def literal (A : Type) : (d : Nat) → {E X : Type} → E → Raw A d E X
  | 0, _, _, e => Sum.inl e
  | d+1, _, _, e => literal A d (Sum.inl e)

-- The ordinary comparison on the ordered sum. Each call
-- to lt on the right uses the joint table of body heads.
def lt (r : A → A → Prop) :
    (d : Nat) → {E X : Type} → (E → E → Prop) → (X → X → Prop) →
      Raw A d E X → Raw A d E X → Prop
  | 0, _, _, p, s => Sum.Lex p (Less r s)
  | d+1, _, _, p, s => lt r d (Sum.Lex p s) (Sum.Lex p s)

-- Follow either a direct argument or the old argument
-- of a bracket. Repetitions denote just one use.
def occurs :
    (d : Nat) → {E X : Type} → Raw A d E X → E ⊕ X → Prop
  | 0, _, _, Sum.inl e, a => a = Sum.inl e
  | 0, _, _, Sum.inr w, a => ∃ z ∈ w, a = Sum.inr z.2
  | d+1, _, _, h, a =>
    occurs d h (Sum.inl a) ∨ occurs d h (Sum.inr a)

def guard (r : A → A → Prop) (d : Nat) (p : E → E → Prop)
    (h : Raw A d E E) : Prop :=
  ∀ b, occurs d h (Sum.inr b) → lt r d p p (literal A d b) h

-- Check the input record before its openings. The
-- comparisons use candidates, without admission proofs.
def valid (U : Word A I → Prop) (r : A → A → Prop) (c : I → I → Prop) :
    (d : Nat) → {E X : Type} → (E → E → Prop) → (X → X → Prop) →
      Raw A d E X → Prop
  | 0, _, _, _, s, h => Sum.elim (fun _ => True) (image U c s) h
  | d+1, _, _, p, s, h =>
    valid U r c d (Sum.Lex p s) (Sum.Lex p s) h ∧ guard r d (Sum.Lex p s) h

def write :
    (d : Nat) → {E X : Type} → Word A X → Raw A d E X
  | 0, _, _, w => Sum.inr w
  | d+1, _, _, w => write d (change Sum.inr w)

variable {U : Word A I → Prop} (r : A → A → Prop) (c : I → I → Prop)
variable (d : Nat) (p : E → E → Prop) (s : X → X → Prop)

theorem rightEmb : Emb (Sum.inr : X → E ⊕ X) s (Sum.Lex p s) := by
  refine ⟨fun _ _ => Sum.inr.inj, ?_⟩
  intro x y
  exact ⟨fun h => by cases h with | inr v => exact v, fun h => .inr h⟩

theorem literalCmp (e f : E) :
    lt r d p s (literal A d e) (literal A d f) ↔ p e f := by
  induction d generalizing E X with
  | zero =>
    change Sum.Lex p (Less r s) (.inl e) (.inl f) ↔ _
    exact ⟨fun h => by cases h with | inl v => exact v, fun h => .inl h⟩
  | succ d ih =>
    rw [lt, literal, literal, ih]
    exact ⟨fun h => by cases h with | inl v => exact v, fun h => .inl h⟩

theorem literalOccurs (e : E) (a : E ⊕ X) :
    occurs d (literal A d e) a ↔ a = Sum.inl e := by
  induction d generalizing E X with
  | zero => rfl
  | succ d ih => simp only [literal, occurs, ih, Sum.inl.injEq, Sum.inr_ne_inl, or_false]

theorem literalValid (e : E) :
    valid U r c d p s (literal A d e) := by
  induction d generalizing E X with
  | zero => trivial
  | succ d ih =>
    rw [valid, literal]
    refine ⟨ih _ _ _, ?_⟩
    intro b h
    simp [literalOccurs] at h

theorem before (e : E) (w : Word A X) :
    lt r d p s (literal A d e) (write d w) := by
  induction d generalizing E X with
  | zero => exact Sum.Lex.sep _ _
  | succ d ih =>
    rw [lt, literal, write]
    exact ih _ _ _ _

theorem compare (u v : Word A X) :
    lt r d p s (write d u) (write d v) ↔ Less r s u v := by
  induction d generalizing E X with
  | zero => exact (rightEmb p (Less r s)).cmp
  | succ d ih =>
    rw [lt, write, write, ih]
    exact compareChange _ (rightEmb p s)

theorem exactSupport (w : Word A X) (a : E ⊕ X) :
    occurs d (write d w) a ↔ ∃ z ∈ w, a = Sum.inr z.2 := by
  induction d generalizing E X with
  | zero => rfl
  | succ d ih =>
    simp only [write, occurs, ih, change, List.mem_map]
    constructor
    · rintro (⟨_,⟨z,h,rfl⟩,e⟩ | ⟨_,⟨z,h,rfl⟩,e⟩)
      · cases e
      · exact ⟨z,h,Sum.inr.inj e⟩
    · rintro ⟨z,h,rfl⟩
      exact Or.inr ⟨_,⟨z,h,rfl⟩,rfl⟩

theorem pass (w : Word A E) : guard r d p (write d w) := by
  intro b _
  exact before r d p p b w

theorem accepted (w : Word A X) :
    valid U r c d p s (write d w) ↔ image U c s w := by
  induction d generalizing E X with
  | zero => rfl
  | succ d ih =>
    rw [valid, write, and_iff_left (pass _ _ _ _), ih]
    exact naturalDecoded _ (rightEmb p s) decodesInr

theorem inj : Function.Injective (write (A:=A) (E:=E) (X:=X) d) := by
  induction d generalizing E X with
  | zero => exact fun _ _ => Sum.inr.inj
  | succ d ih =>
    intro u v h
    rw [write, write] at h
    have e := ih h
    clear h
    induction u generalizing v with
    | nil => cases v <;> first | rfl | cases e
    | cons x u l =>
      cases v with
      | nil => cases e
      | cons y v =>
        simp only [change, List.map_cons, List.cons.injEq, Prod.mk.injEq, Sum.inr.injEq] at e
        rw [Prod.ext e.1.1 e.1.2, l e.2]
-- k = d + 2. At the last collapse X consists of the
-- empty brackets on B_s, so it compares exactly as I.
def closed (U : Word A I → Prop) (r : A → A → Prop) (c : I → I → Prop)
    (d : Nat) (h : Raw A d I I) :=
  valid U r c d c c h ∧ guard r d c h

abbrev Term (U : Word A I → Prop) (r : A → A → Prop)
    (c : I → I → Prop) (d : Nat) := Subtype (closed U r c d)

def earlier (x y : Term U r c d) := lt r d c c x.val y.val

theorem admitted (w : Word A I) :
    closed U r c d (write d w) ↔ image U c c w := by
  rw [closed, and_iff_left (pass _ _ _ _), accepted]

def embed (w : Subtype U) : Term U r c d :=
  ⟨write d w.val,(admitted r c d w.val).mpr (identity c w)⟩

theorem embedding : Function.Injective (embed (U:=U) r c d) ∧
    ∀ u v : Subtype U, earlier r c d (embed r c d u) (embed r c d v) ↔
      order U r c u v := by
  refine ⟨fun _ _ h => Subtype.ext (inj d (congrArg Subtype.val h)), ?_⟩
  exact fun u v => compare r d c c u.val v.val

#print axioms literalCmp
#print axioms literalValid
#print axioms exactSupport
#print axioms admitted
#print axioms embedding
end BM4Marker
