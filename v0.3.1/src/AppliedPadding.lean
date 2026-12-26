import AppliedBodyTable

/- Adapt the mask argument of BM4Lower.mask_eq to
   both kinds of output. A domain is given uniformly
   in the recursive arities, independently of names. -/
namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

structure Window (n : Nat) where
  one : ∀ k, Probe n k → Bool
  two : ∀ k l, JointProbe n k l → Bool

variable (W : Window n)

def complete (D : Presentation n X) : Presentation n X where
  kind := D.kind
  same := D.same
  test x q := W.one _ q && D.test x q
  compare x y q := if W.two _ _ q then D.compare x y q else .eq

theorem completeTwice (D : Presentation n X) :
    complete W (complete W D) = complete W D := by
  simp only [complete,Bool.and_self_left]
  congr 1
  funext x y q
  split <;> simp_all

theorem completePull (D : Presentation n X) (f : Y → X) :
    (complete W D).restrictTo f = complete W (D.restrictTo f) := rfl

theorem completeEq (k : X → Kind) (a b : X → X → Bool)
    (c d : ∀ x, Probe n (k x) → Bool)
    (e f : ∀ x y, JointProbe n (k x) (k y) → Ordering) :
    complete W ⟨k,a,c,e⟩ = complete W ⟨k,b,d,f⟩ ↔
      a = b ∧ (∀ x q, W.one _ q = true → c x q = d x q) ∧
      (∀ x y q, W.two _ _ q = true → e x y q = f x y q) := by
  simp only [complete,Presentation.mk.injEq,heq_eq_eq,true_and]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h x q v
      simpa only [v,Bool.true_and] using congrFun (congrFun h x) q
    · intro h
      funext x q
      cases v : W.one _ q with
      | false => rfl
      | true => rw [h x q v]
  · constructor
    · intro h x y q v
      simpa only [v,ite_true] using congrFun (congrFun (congrFun h x) y) q
    · intro h
      funext x y q
      split
      · exact h _ _ _ ‹_›
      · rfl

#print axioms completeEq
#print axioms completePull
#print axioms completeTwice
end BM4Applied
