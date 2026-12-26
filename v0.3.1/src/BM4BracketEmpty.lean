import BM4TableResult

/- Paper I, Definition 3.6, restricted to brackets
   binding the empty tuple. No old name is a placement
   variable. At every lower type the placement has empty
   domain. Its restriction equations are therefore
   vacuous, even for an arbitrary ambient fragment.
   The caller supplies f on bodies in the old context
   and checks their admission and the opening guard. -/
namespace BM4Table

namespace Nullary
variable {i : Nat} {p : Fin (i+1) → Nat}

abbrev Args (i : Nat) := Fragment (i+1) (fun _ => 0)

-- All coordinates, including the point coordinate, are
-- represented. The codes in Fragment are opaque here.
structure Placement (F : Args i) (Y : Fragment (i+1) p) where
  pos : ∀ l : Fin (i+1), Fin 0 → Fin (p l)
  inj : ∀ l, Function.Injective (pos l)
  one : ∀ l a, F.symbol l a = Y.symbol l (pos l a)
  two : ∀ l a b, F.pair l a b = Y.pair l (pos l a) (pos l b)

def place (F : Args i) (Y : Fragment (i+1) p) : Placement F Y where
  pos _ a := Fin.elim0 a
  inj _ a := Fin.elim0 a
  one _ a := Fin.elim0 a
  two _ a := Fin.elim0 a

theorem unique {F : Args i} {Y : Fragment (i+1) p}
    (u v : Placement F Y) : u = v := by
  cases u with
  | mk a _ _ _ =>
    cases v with
    | mk b _ _ _ =>
      have h : a = b := by
        funext l j
        exact Fin.elim0 j
      cases h
      rfl

-- The compiler can answer true without a search.
def check (_ : Args i) : Bool := true

theorem checkIff (F : Args i) (Y : Fragment (i+1) p) :
    check F = true ↔ Nonempty (Placement F Y) :=
  ⟨fun _ => ⟨place F Y⟩, fun _ => rfl⟩

-- Each side places its empty tuple in the same joint
-- fragment H. It has no bound occurrences to replace.
def opened {X : Type} {F H : Args i} (_ : Placement F H) (x : X) := x

def sign {X : Type} (f : X → X → Ordering) (a b : X) (H : Args i) :=
  let F : Args i := Fragment.empty (fun _ => rfl)
  f (opened (place F H) a) (opened (place F H) b)

theorem jointSign {X : Type} {F G H : Args i}
    (f : X → X → Ordering) (a b : X) (u : Placement F H) (v : Placement G H) :
    sign f a b H = f (opened u a) (opened v b) := rfl

end Nullary

variable {X : Type} [DecidableEq X]

-- Membership in v presents one symbol per body,
-- including when the same body was requested twice.
def emptySlot (i : Nat) (v : List X) (f : X → X → Ordering) : Slot X i where
  arity _ _ := 0
  check a F := decide (a ∈ v) && Nullary.check F
  sign a b H := Nullary.sign f a b H

variable {i : Nat} {v : List X} {f : X → X → Ordering} {a b : X}

theorem emptyTest {p : Fin (i+1) → Nat}
    (F : Nullary.Args i) (Y : Fragment (i+1) p) :
    (emptySlot i v f).check a F = true ↔
      a ∈ v ∧ Nonempty (Nullary.Placement F Y) := by
  rw [← Nullary.checkIff]
  simp only [emptySlot,Bool.and_eq_true,decide_eq_true_eq]

theorem emptyDomain : (emptySlot i v f).admits a ↔ a ∈ v := by
  simp [Slot.admits,Slot.nullary,emptySlot,Nullary.check]

theorem emptyEntry (h : a ∈ v) (k : b ∈ v) :
    (emptySlot i v f).entry a b = f a b :=
  Slot.signAt _ (Slot.arityZero _ (emptyDomain.mpr h))
    (Slot.arityZero _ (emptyDomain.mpr k)) (Fragment.empty (fun _ => rfl))

-- Equivalence with the finite provider used by the
-- row embedding, including all joint entries.
theorem plainEmpty {A I : Type} [DecidableEq (BM4Tower.Node A I)]
    (i : Nat) (v : List (BM4Tower.Node A I))
    (f : BM4Tower.Node A I → BM4Tower.Node A I → Ordering) :
    emptySlot i v f = plain.make i v f := by
  simp [emptySlot,plain,Nullary.check]
  <;> rfl

-- Renaming transports the domain and every joint
-- comparison on the requested fragment.
theorem emptyRename {Y : Type} [DecidableEq Y] (g : X → Y) (G : Function.Injective g)
    (s : Y → Y → Ordering) (h : ∀ x ∈ v, ∀ y ∈ v, s (g x) (g y) = f x y) :
    (∀ x, (emptySlot i (v.map g) s).admits (g x) ↔ (emptySlot i v f).admits x) ∧
    ∀ x ∈ v, ∀ y ∈ v,
      (emptySlot i (v.map g) s).entry (g x) (g y) = (emptySlot i v f).entry x y := by
  constructor
  · intro x
    rw [emptyDomain,emptyDomain,List.mem_map]
    simp [G.eq_iff]
  · intro x u y w
    rw [emptyEntry (List.mem_map_of_mem u) (List.mem_map_of_mem w),emptyEntry u w]
    exact h x u y w

#print axioms Nullary.unique
#print axioms Nullary.checkIff
#print axioms Nullary.jointSign
#print axioms emptyTest
#print axioms emptyDomain
#print axioms emptyEntry
#print axioms plainEmpty
#print axioms emptyRename
end BM4Table
