import AppliedPadding

/- The numerical placement test now compares only
   active entries, with the domain supplied at each
   height. We make no decision about realizability. -/
namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

def Agree (W : Window n) (D E : Presentation n X) : Prop :=
  ∃ h : D.kind = E.kind, D.same = E.same ∧
    (∀ x q, W.one _ q = true → (h ▸ D.test : ∀ i, Probe n (E.kind i) → Bool) x q = E.test x q) ∧
    (∀ x y q, W.two _ _ q = true →
      (h ▸ D.compare : ∀ i j, JointProbe n (E.kind i) (E.kind j) → Ordering) x y q =
        E.compare x y q)

theorem agreeIff (W : Window n) (D E : Presentation n X) :
    complete W D = complete W E ↔ Agree W D E := by
  rcases D with ⟨a,b,c,d⟩
  rcases E with ⟨e,f,g,l⟩
  constructor
  · intro h
    have p : a = e := congrArg Presentation.kind h
    subst e
    exact ⟨rfl,(completeEq W a b f c g d l).mp h⟩
  · rintro ⟨h,u⟩
    change a = e at h
    subst e
    exact (completeEq W a b f c g d l).mpr u

abbrev Windows := (n : Nat) → Window n
def finish (W : Windows) : ∀ j, Component j X → Component j X
  | 0, D => D
  | j+1, D => complete (W j) D

def reflects (W : Windows) : ∀ j, Component j X → Component j X → Prop
  | 0, D, E => D = E
  | j+1, D, E => Agree (W j) D E

variable {i : Nat} {a b : Sizes i}
def padded (W : Windows) (D : Tuple a) : Tuple a := fun j => finish W j.val (D j)

theorem paddedFit (W : Windows) (D : Tuple a) (E : Tuple b) (f : Maps a b) :
    Valid (F:=encode (padded W D)) (H:=encode (padded W E)) f ↔
      (∀ j, Function.Injective (f j)) ∧
      ∀ j, reflects W j.val (pull j.val (E j) (f j)) (D j) := by
  rw [exactPlacement,Fits]
  refine and_congr_right fun _ => ?_
  rw [funext_iff]
  apply forall_congr'
  intro j
  suffices ∀ (r : Nat) (L : Component r (Fin (a j))) (R : Component r (Fin (b j))),
      pull r (finish W r R) (f j) = finish W r L ↔ reflects W r (pull r R (f j)) L from
    this _ _ _
  intro r L R
  cases r with
  | zero => rfl
  | succ m => exact agreeIff (W m) (Presentation.restrictTo R (f j)) L

#print axioms paddedFit
end BM4Applied
