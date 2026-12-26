import Std

/- Codex and Anton Setzer. OpenAI grant-supported work.
   Arithmetic selection of successive ready records
   from a supplied run. -/
namespace ReadyRecordSearch

def seek (ready : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if ready start then start else seek ready (start + 1) fuel

theorem bounds (ready : Nat → Bool) (start fuel : Nat) :
    start ≤ seek ready start fuel ∧ seek ready start fuel ≤ start + fuel := by
  induction fuel generalizing start with
  | zero => simp [seek]
  | succ fuel ih =>
    simp only [seek]
    split
    · exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
    · obtain ⟨lo,hi⟩ := ih (start + 1)
      refine ⟨Nat.le_trans (Nat.le_succ start) lo,?_⟩
      simpa only [Nat.add_succ,Nat.succ_add,Nat.add_zero] using hi

theorem before (ready : Nat → Bool) (start fuel j : Nat)
    (lo : start ≤ j) (hi : j < seek ready start fuel) : ready j = false := by
  induction fuel generalizing start with
  | zero => exact (Nat.not_lt_of_ge lo hi).elim
  | succ fuel ih =>
    simp only [seek] at hi
    split at hi
    · exact (Nat.not_lt_of_ge lo hi).elim
    · rename_i miss
      by_cases e : j = start
      · subst j
        simpa using miss
      · exact ih (start + 1) (by omega) hi

variable (ready : Nat → Bool) (height : Nat → Nat)

def descends : Prop :=
  ∀ n, ready n = false → height (n + 1) < height n

theorem found (h : descends ready height) (fuel start : Nat)
    (budget : height start ≤ fuel) : ready (seek ready start fuel) = true := by
  induction fuel generalizing start with
  | zero =>
    cases e : ready start with
    | true => exact e
    | false =>
      have lower := h start e
      omega
  | succ fuel ih =>
    cases e : ready start with
    | true => simp [seek,e]
    | false =>
      have lower := h start e
      simp only [seek,e,Bool.false_eq_true,ite_false]
      exact ih (start + 1) (by omega)

def next (start : Nat) := seek ready start (height start)

def record : Nat → Nat
  | 0 => next ready height 0
  | n + 1 => next ready height (record n + 1)

theorem recordReady (h : descends ready height) (n : Nat) :
    ready (record ready height n) = true := by
  cases n <;> exact found ready height h _ _ (by omega)

theorem recordStrict (n : Nat) :
    record ready height n < record ready height (n + 1) := by
  exact (bounds ready (record ready height n + 1) _).1

theorem noSkippedReady (n j : Nat)
    (lo : record ready height n < j)
    (hi : j < record ready height (n + 1)) : ready j = false :=
  before ready _ _ j lo hi

theorem recordDominates (n : Nat) : n ≤ record ready height n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (recordStrict ready height n)

private theorem readyThrough (n j : Nat)
    (le : j ≤ record ready height n) (hit : ready j = true) :
    ∃ k, record ready height k = j := by
  induction n with
  | zero =>
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · have miss := before ready 0 (height 0) j (Nat.zero_le j) lt
      rw [hit] at miss
      contradiction
    · exact ⟨0,eq.symm⟩
  | succ n ih =>
    by_cases earlier : j ≤ record ready height n
    · exact ih earlier
    · rcases Nat.lt_or_eq_of_le le with lt | eq
      · have miss := noSkippedReady ready height n j (Nat.lt_of_not_ge earlier) lt
        rw [hit] at miss
        contradiction
      · exact ⟨n+1,eq.symm⟩

theorem recordComplete (j : Nat) (hit : ready j = true) :
    ∃ k, record ready height k = j :=
  readyThrough ready height j j (recordDominates ready height j) hit

#print axioms recordComplete
#print axioms recordReady
#print axioms recordStrict
#print axioms noSkippedReady
end ReadyRecordSearch
