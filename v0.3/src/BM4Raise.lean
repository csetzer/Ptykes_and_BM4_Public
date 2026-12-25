import BM4MarkerOpening

/- Coherence of height bounds in the empty-binder
   fragment. Increasing a bound commutes with the
   action on immediate bodies. Equality can therefore
   be checked at any common bound. Neither argument
   has to pass an admission test. -/
namespace BM4Raise
open BM4MarkerOpening BM4MarkerTransport

variable {A E : Type} (d : Nat) {i j k l : Nat}

theorem compose (x : Tree A d E i) (a : i ≤ j) (b : j ≤ k) :
    up d (up d x j a) k b = up d x k (Nat.le_trans a b) := by
  induction b with
  | refl => rw [upRefl]
  | step b ih => rw [upSucc d _ b,ih,upSucc d _ (Nat.le_trans a b)]

theorem inject (a : i ≤ j) :
    Function.Injective (fun x : Tree A d E i => up d x j a) := by
  induction a with
  | refl =>
    intro x y h
    simpa only [upRefl] using h
  | step a ih =>
    intro x y h
    dsimp only at h
    rw [upSucc d x a,upSucc d y a] at h
    exact ih ((raiseEmb d (fun _ _ : A => False) (fun _ _ : E => False) _).inj h)

theorem step (x : Tree A d E (i+1)) (a : i ≤ j) :
    up d x (j+1) (Nat.succ_le_succ a) =
    act d id (fun z : Tree A d E i => up d z j a) x := by
  induction a with
  | refl =>
    rw [upRefl]
    simp only [upRefl]
    exact (actId d x).symm
  | @step j a ih =>
    rw [upSucc d x (Nat.succ_le_succ a),ih]
    refine (actComp d id (fun z : Tree A d E i => up d z j a) id (raise d j) x).trans ?_
    simp only [upSucc d _ a]
    rfl

theorem stableEq (x : Tree A d E i) (y : Tree A d E j)
    (a : i ≤ k) (b : j ≤ k) (e : k ≤ l) :
    up d x l (Nat.le_trans a e) = up d y l (Nat.le_trans b e) ↔
    up d x k a = up d y k b := by
  rw [← compose d x a e,← compose d y b e]
  exact ⟨fun h => inject d e h,congrArg (fun t => up d t l e)⟩

theorem commonEq (x : Tree A d E i) (y : Tree A d E j)
    (a : i ≤ k) (b : j ≤ k) (a' : i ≤ l) (b' : j ≤ l) :
    up d x k a = up d y k b ↔ up d x l a' = up d y l b' := by
  cases Nat.le_total k l with
  | inl e => exact (stableEq d x y a b e).symm
  | inr e => exact stableEq d x y a' b' e

#print axioms compose
#print axioms inject
#print axioms step
#print axioms commonEq
end BM4Raise
