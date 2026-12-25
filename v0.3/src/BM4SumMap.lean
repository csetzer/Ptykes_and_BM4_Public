import BM4Relabel

/- Pass from individual embeddings to the sum over
   external widths, retaining the component index.
   Well-foundedness of the sum is equivalent to the
   single hypothesis giving all component proofs. -/
namespace BM4SumMap
open BM4Relabel

variable {A B : Nat → Type} {r : ∀ i, A i → A i → Prop} {s : ∀ i, B i → B i → Prop}

def send (f : ∀ i, A i → B i) (x : PSigma A) : PSigma B := ⟨x.fst, f _ x.snd⟩

theorem embed (f : ∀ i, A i → B i) (h : ∀ i, Emb (f i) (r i) (s i)) :
    Emb (send f) (PSigma.Lex (· < ·) r) (PSigma.Lex (· < ·) s) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    obtain ⟨rfl,k⟩ := PSigma.mk.inj e
    exact congrArg (fun a => PSigma.mk i a) ((h i).inj (eq_of_heq k))
  · rintro ⟨i,a⟩ ⟨j,b⟩
    constructor
    · intro k
      cases k with
      | left _ _ l => exact .left _ _ l
      | right _ l => exact .right _ ((h _).cmp.mp l)
    · intro k
      cases k with
      | left _ _ l => exact .left _ _ l
      | right _ l => exact .right _ ((h _).cmp.mpr l)

theorem wf : WellFounded (PSigma.Lex (· < ·) r) ↔ ∀ i, WellFounded (r i) := by
  constructor
  · intro h i
    exact Subrelation.wf (fun {a b} l => PSigma.Lex.right i l)
      (InvImage.wf (fun a : A i => PSigma.mk i a) h)
  · intro h
    exact ⟨fun ⟨i,a⟩ => PSigma.lexAccessible (Nat.lt_wfRel.wf.apply i) h a⟩

#print axioms embed
#print axioms wf

end BM4SumMap
