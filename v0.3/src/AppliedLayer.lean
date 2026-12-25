import AppliedDigits
import AppliedKinds

/- A single positive coordinate of the tuple. The kind
   determines both table domains. Coincidence is carried
   independently of the result of comparing applications. -/
namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

structure Positive (n : Nat) (X : Type) where
  kind : X → Kind
  same : X → X → Bool
  test : ∀ x, One (Old n) (kind x) → Bool
  compare : ∀ x y, Both (Old n) (kind x) (kind y) → Ordering

def Positive.unary (D : Positive n X) (x : X) :=
  pairCode (kindCode (D.kind x)) (flags (Probes.one n (D.kind x)) (D.test x))

def Positive.binary (D : Positive n X) (x y : X) :=
  pairCode (digit (bitSign (D.same x y)))
    (number (rectangle n (D.kind x) (D.kind y)) (D.compare x y))

theorem bitInj : Function.Injective (digit ∘ bitSign) := by
  intro a b e
  cases a <;> cases b <;> first | rfl | contradiction

theorem positiveEq (D E : Positive n X)
    (u : ∀ x, D.unary x = E.unary x)
    (v : ∀ x y, D.binary x y = E.binary x y) : D = E := by
  have k : D.kind = E.kind := funext fun x => kindInj (pairInj (u x)).1
  rcases D with ⟨a,b,c,d⟩
  rcases E with ⟨e,f,g,h⟩
  change a = e at k
  subst e
  have t : c = g := funext fun x => flagsInj (Probes.one n (a x)) (pairInj (u x)).2
  have s : b = f := funext fun x => funext fun y => bitInj (pairInj (v x y)).1
  have r : d = h := funext fun x => funext fun y =>
    numberInj (rectangle n (a x) (a y)) (pairInj (v x y)).2
  rw [t,s,r]

def Positive.along (D : Positive n X) (f : Y → X) : Positive n Y :=
  ⟨D.kind ∘ f,fun a b => D.same (f a) (f b),fun a => D.test (f a),
    fun a b => D.compare (f a) (f b)⟩

theorem positiveFit (D : Positive n X) (E : Positive n Y) (f : Y → X) :
    D.along f = E ↔ (∀ x, D.unary (f x) = E.unary x) ∧
      (∀ x y, D.binary (f x) (f y) = E.binary x y) := by
  constructor
  · rintro rfl; exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  · exact fun h => positiveEq _ _ h.1 h.2

#print axioms positiveFit
end BM4Applied
