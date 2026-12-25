import AppliedExact
import AppliedCheck

/- Coordinate zero contains a point comparison matrix.
   At j+1 the addresses may have arguments of types
   zero through j. All arrays are total, including padding. -/
namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

def Component : Nat → Type → Type
  | 0, X => OrderedPlaces.Matrix X
  | j+1, X => Presentation j X

def unary : (j : Nat) → Component j X → X → Nat
  | 0, _, _ => 0
  | _+1, D, x => D.compile.unary x

def binary : (j : Nat) → Component j X → X → X → Nat
  | 0, D, x, y => digit (D x y)
  | _+1, D, x, y => D.compile.binary x y

def pull : (j : Nat) → Component j X → (Y → X) → Component j Y
  | 0, D, f => fun x y => D (f x) (f y)
  | _+1, D, f => D.restrictTo f

theorem digitInj : Function.Injective digit := by
  intro x y e
  cases x <;> cases y <;> first | rfl | contradiction

theorem componentEq (j : Nat) (D : Component j X) (E : Component j Y) (f : Y → X) :
    pull j D f = E ↔ (∀ x, unary j D (f x) = unary j E x) ∧
      (∀ x y, binary j D (f x) (f y) = binary j E x y) := by
  cases j with
  | zero =>
    constructor
    · rintro rfl; exact ⟨fun _ => rfl,fun _ _ => rfl⟩
    · intro h
      exact funext fun x => funext fun y => digitInj (h.2 x y)
  | succ j => exact exactFit D E f

abbrev Sizes (i : Nat) := Fin (i+1) → Nat
variable {i : Nat} {a b : Sizes i}
abbrev Tuple (a : Sizes i) := ∀ j : Fin (i+1), Component j.val (Fin (a j))

def encode (D : Tuple a) : Shape i :=
  ⟨a,fun j => unary j.val (D j),fun j => binary j.val (D j)⟩

abbrev Maps (a b : Sizes i) := ∀ j, Fin (a j) → Fin (b j)

def along (D : Tuple b) (f : Maps a b) : Tuple a :=
  fun j => pull j.val (D j) (f j)

def Fits (D : Tuple a) (E : Tuple b) (f : Maps a b) :=
  (∀ j, Function.Injective (f j)) ∧ along E f = D

theorem exactPlacement (D : Tuple a) (E : Tuple b) (f : Maps a b) :
    Valid (F:=encode D) (H:=encode E) f ↔ Fits D E f := by
  constructor
  · rintro ⟨m,u,v⟩
    exact ⟨fun j _ _ e => m j _ _ e,funext fun j =>
      (componentEq j.val (E j) (D j) (f j)).mpr
        ⟨fun x => (u j x).symm,fun x y => (v j x y).symm⟩⟩
  · rintro ⟨m,h⟩
    have p (j : Fin (i+1)) := (componentEq j.val (E j) (D j) (f j)).mp (congrFun h j)
    exact ⟨fun j _ _ e => m j e,fun j x => ((p j).1 x).symm,
      fun j x y => ((p j).2 x y).symm⟩

#print axioms componentEq
#print axioms exactPlacement
end BM4Applied
