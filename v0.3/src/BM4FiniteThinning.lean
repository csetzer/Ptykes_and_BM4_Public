import Std

/- R74. Thin a sequence on finitely many coordinates.
   A minimal element of each remaining tail suffices at
   one coordinate. Iterate this on a covering list, with
   repetitions allowed. No linearity or decision procedure
   for the relation is required. For a strict linear order
   the resulting absence of a reverse comparison says that
   the chosen vectors are pointwise nondecreasing.

   Selection is classical. This is an external sequence
   lemma and makes no assertion about the comprehension
   needed to construct the subsequence in arithmetic. -/

namespace BM4FiniteThinning
universe u v
variable {α : Type u} {X : Type v} {r : X → X → Prop}

def Increasing (f : Nat → Nat) := ∀ i j, i < j → f i < f j

theorem Increasing.comp {f g : Nat → Nat} (hf : Increasing f) (hg : Increasing g) :
    Increasing (f ∘ g) :=
  fun _ _ h => hf _ _ (hg _ _ h)

theorem ofSucc {f : Nat → Nat} (h : ∀ i, f i < f (i + 1)) : Increasing f := by
  intro i j lij
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ lij)
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lij) with l | e
    · exact Nat.lt_trans (ih l) (h j)
    · exact e ▸ h i

theorem minimum (h : WellFounded r) (u : Nat → X) (b : Nat) :
    ∃ i, b ≤ i ∧ ∀ j, b ≤ j → ¬r (u j) (u i) := by
  have seek (x : X) : (∃ i, b ≤ i ∧ u i = x) →
      ∃ i, b ≤ i ∧ ∀ j, b ≤ j → ¬r (u j) (u i) := by
    induction x using h.induction with
    | h x ih =>
      rintro ⟨i,hi,rfl⟩
      by_cases better : ∃ j, b ≤ j ∧ r (u j) (u i)
      · obtain ⟨j,hj,lt⟩ := better
        exact ih (u j) lt ⟨j,hj,rfl⟩
      · exact ⟨i,hi,fun j hj l => better ⟨j,hj,l⟩⟩
  exact seek (u b) ⟨b,Nat.le_refl _,rfl⟩

theorem single (h : WellFounded r) (u : Nat → X) :
    ∃ f, Increasing f ∧ ∀ i j, i < j → ¬r (u (f j)) (u (f i)) := by
  let next := fun b => Classical.choose (minimum h u b)
  have spec (b : Nat) : b ≤ next b ∧ ∀ j, b ≤ j → ¬r (u j) (u (next b)) :=
    Classical.choose_spec (minimum h u b)
  let f := Nat.rec (motive := fun _ => Nat) (next 0) (fun _ a => next (a+1))
  have inc : Increasing f := ofSucc (fun i => (spec (f i+1)).1)
  refine ⟨f,inc,?_⟩
  intro i j ij
  cases i with
  | zero => exact (spec 0).2 _ (Nat.zero_le (f j))
  | succ i => exact (spec (f i+1)).2 _ (inc i j (Nat.lt_trans (Nat.lt_succ_self _) ij))

theorem onList (h : WellFounded r) (xs : List α) (u : Nat → α → X) :
    ∃ f, Increasing f ∧ ∀ i j, i < j → ∀ a ∈ xs, ¬r (u (f j) a) (u (f i) a) := by
  induction xs with
  | nil => exact ⟨id,fun _ _ h => h,fun _ _ _ _ m => False.elim (List.not_mem_nil m)⟩
  | cons a xs ih =>
    obtain ⟨f,hf,ok⟩ := ih
    obtain ⟨g,hg,one⟩ := single h (fun i => u (f i) a)
    refine ⟨f ∘ g,hf.comp hg,?_⟩
    intro i j ij b hb
    rcases List.mem_cons.mp hb with rfl | m
    · exact one i j ij
    · exact ok _ _ (hg i j ij) _ m

theorem vectors (h : WellFounded r) (xs : List α) (cover : ∀ a, a ∈ xs)
    (u : Nat → α → X) :
    ∃ f, Increasing f ∧ ∀ i j, i < j → ∀ a, ¬r (u (f j) a) (u (f i) a) := by
  obtain ⟨f,hf,ok⟩ := onList h xs u
  exact ⟨f,hf,fun i j ij a => ok i j ij a (cover a)⟩

theorem finite {n : Nat} (h : WellFounded r) (u : Nat → Fin n → X) :
    ∃ f, Increasing f ∧ ∀ i j, i < j → ∀ a, ¬r (u (f j) a) (u (f i) a) :=
  vectors h (List.finRange n) List.mem_finRange u

theorem optionWF (h : WellFounded r) : WellFounded (Option.lt r) := by
  have bot : Acc (Option.lt r) none :=
    Acc.intro _ (by intro y; cases y <;> intro bad <;> contradiction)
  constructor
  intro x
  cases x with
  | none => exact bot
  | some x =>
    induction x using h.induction with
    | h x ih =>
      constructor
      rintro (_|z) e
      · exact bot
      · exact ih z e

-- Encode a colour by the indicator of its singleton.
-- A weak increase at the old colour forces it to persist.
theorem monochrome (xs : List α) (cover : ∀ a, a ∈ xs) (u : Nat → α) :
    ∃ f, Increasing f ∧ ∀ i j, i < j → u (f i) = u (f j) := by
  classical
  obtain ⟨f,hf,ok⟩ := vectors Nat.lt_wfRel.wf xs cover
    (fun i a => if a = u i then 1 else 0)
  refine ⟨f,hf,?_⟩
  intro i j ij
  apply Classical.byContradiction
  intro e
  have l := ok i j ij (u (f i))
  simp only [ite_eq_right e] at l
  exact l (Nat.zero_lt_succ _)

#print axioms vectors
#print axioms finite
#print axioms optionWF
#print axioms monochrome

end BM4FiniteThinning
