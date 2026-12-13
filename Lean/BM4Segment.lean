/-
Sub-checks for the segment transfer in §14.66.
Lean 4.36.0, standard library only. Relations put the smaller
argument first. Fam and Sets describe the available predicates.
No imported BM4 language or Hilbert derivation is assumed.
-/
import Std
namespace BM4Segment

def Minimum {A : Type} (Fam : (A → Prop) → Prop)
    (R : A → A → Prop) : Prop :=
  ∀ P, Fam P → (∃ x, P x) → ∃ x, P x ∧ ∀ y, R y x → ¬P y

def OnField {B : Type} (Sets : (B → Prop) → Prop)
    (W : B → Prop) (lt : B → B → Prop) : Prop :=
  ∀ Q, Sets Q → (∀ w, Q w → W w) → (∃ w, Q w) →
    ∃ w, Q w ∧ ∀ v, lt v w → ¬Q v

variable {A B : Type} {Fam : (A → Prop) → Prop}
  {Sets : (B → Prop) → Prop} {d : A → B} {lt : B → B → Prop}
  {W : B → Prop} {R : A → A → Prop} {active : A → Prop}

-- The five conjuncts of MatrixCut.read.
def cut (active : A → Prop) (R : A → A → Prop) (c y x : A) :=
  active y ∧ active x ∧ R y c ∧ R x c ∧ R y x

def images (Fam : (A → Prop) → Prop) (Sets : (B → Prop) → Prop)
    (d : A → B) :=
  ∀ P, Fam P → Sets (fun w => ∃ x, P x ∧ d x = w)

-- No case distinction on whether a point is a canonical code.
theorem transfer (im : images Fam Sets d) (wo : OnField Sets W lt)
    (c : A) (field : ∀ x, active x → R x c → W (d x))
    (decr : ∀ y x, active y → active x → R y x → lt (d y) (d x)) :
    Minimum Fam (cut active R c) := by
  intro P avail inh
  by_cases isolated : ∃ x, P x ∧ ¬(active x ∧ R x c)
  · obtain ⟨x, px, outside⟩ := isolated
    exact ⟨x, px, fun _ e _ => outside ⟨e.2.1, e.2.2.2.1⟩⟩
  have inside (x) (px : P x) : active x ∧ R x c := by
    apply Classical.byContradiction
    intro no
    exact isolated ⟨x, px, no⟩
  have sub : ∀ w, (∃ x, P x ∧ d x = w) → W w := by
    rintro _ ⟨x, px, rfl⟩
    exact field x (inside x px).1 (inside x px).2
  obtain ⟨z, pz⟩ := inh
  obtain ⟨_, ⟨x, px, rfl⟩, minimal⟩ :=
    wo _ (im P avail) sub ⟨d z, z, pz, rfl⟩
  exact ⟨x, px, fun y e py =>
    minimal (d y) (decr y x e.1 e.2.1 e.2.2.2.2) ⟨y, py, rfl⟩⟩

-- The first step may start outside the field.
theorem alongPath {step : B → B → Prop}
    (closed : ∀ u v, step u v → W v → W u)
    {w z : B} (path : Relation.TransGen step w z)
    (first : ∀ u, step u z → W u) : W w := by
  induction path with
  | single s => exact first _ s
  | tail _ s ih => exact ih (fun a h => closed a _ h (first _ s))

theorem withGuard {g : Prop} {c : A}
    (im : images Fam Sets d) (wo : OnField Sets W lt)
    (field : g → ∀ x, active x → R x c → W (d x))
    (decr : g → ∀ y x, active y → active x → R y x → lt (d y) (d x)) :
    Minimum Fam (fun y x => g ∧ cut active R c y x) := by
  intro P hp h
  by_cases hg : g
  · obtain ⟨x, px, small⟩ := transfer im wo c (field hg) (decr hg) P hp h
    exact ⟨x, px, fun y e => small y e.2⟩
  · obtain ⟨x, px⟩ := h
    exact ⟨x, px, fun _ e _ => hg e.1⟩

#print axioms transfer
#print axioms alongPath
#print axioms withGuard
end BM4Segment

namespace BM4Segment
variable {A B : Type} {Fam : (A → Prop) → Prop}
  {Sets : (B → Prop) → Prop} {d : A → B} {lt : B → B → Prop}
  {W : B → Prop} {R : A → A → Prop} {active : A → Prop}

-- The numerical history relation can be internal to a model.
-- We do not identify it with Lean's external transitive closure.
theorem guardedCuts {hist : B → B → Prop}
    (im : images Fam Sets d) (wo : OnField Sets W lt)
    (strict : ∀ u v, hist u v → lt u v)
    (c : A) (bounded : ∀ u, hist u (d c) → W u) :
    Minimum Fam (fun y x =>
      (∀ a b, active a → R a b → hist (d a) (d b)) ∧
        cut active R c y x) :=
  withGuard im wo
    (fun g x act e => bounded _ (g x c act e))
    (fun g y x act _ e => strict _ _ (g y x act e))

-- On a linearly ordered generated domain, a nonincreasing
-- colour statistic with a strict drop below the diagonal
-- characterizes its entire strict initial segment.
theorem colourCut {native : A → A → Prop} (cap : A) (r : Nat)
    (m : A → Nat) (atCap : m cap = r+1)
    (total : ∀ x, native x cap ∨ x = cap ∨ native cap x)
    (mono : ∀ x y, native x y → m x ≤ m y)
    (drop : ∀ x, native x cap → m x ≤ r) (x : A) :
    native x cap ↔ m x ≤ r := by
  refine ⟨drop x, fun h => ?_⟩
  rcases total x with low | eq | high
  · exact low
  · subst x
    omega
  · have := mono cap x high
    omega

#print axioms guardedCuts
#print axioms colourCut
end BM4Segment

namespace BM4Segment
-- In each cone it suffices to have a subrelation of one local order.
def cone {A : Type} (R : A → A → Prop) (x z : A) := z = x ∨ R z x

theorem coneMinimum {A I : Type} {Fam : (A → Prop) → Prop}
    (R : A → A → Prop) (S : I → A → A → Prop)
    (restrictP : ∀ P, Fam P → ∀ x, Fam (fun z => P z ∧ cone R x z))
    (cover : ∀ x, ∃ i, ∀ z, cone R x z → ∀ y, R y z → cone R x y ∧ S i y z)
    (allMin : ∀ i, Minimum Fam (S i)) : Minimum Fam R := by
  intro P avail h
  obtain ⟨x, px⟩ := h
  obtain ⟨i, sub⟩ := cover x
  obtain ⟨z, ⟨pz, cz⟩, minimal⟩ :=
    allMin i _ (restrictP P avail x) ⟨x, px, Or.inl rfl⟩
  refine ⟨z, pz, ?_⟩
  intro y edge py
  obtain ⟨cy, yz⟩ := sub z cz y edge
  exact minimal y yz ⟨py, cy⟩

#print axioms coneMinimum
end BM4Segment

namespace BM4Segment
theorem checkedEdges {A B : Type} {Fam : (A → Prop) → Prop}
    {Sets : (B → Prop) → Prop} {d : A → B} {lt : B → B → Prop}
    {W : B → Prop} (R : A → A → Prop) (active : A → Prop)
    (hist : B → B → Prop)
    (im : images Fam Sets d) (wo : OnField Sets W lt)
    (strict : ∀ u v, hist u v → lt u v)
    (c : A) (bounded : ∀ u, hist u (d c) → W u) :
    Minimum Fam (cut active (fun y x => R y x ∧ hist (d y) (d x)) c) := by
  apply transfer im wo c
  · exact fun _ _ e => bounded _ e.2
  · exact fun _ _ _ _ e => strict _ _ e.2

#print axioms checkedEdges
end BM4Segment
