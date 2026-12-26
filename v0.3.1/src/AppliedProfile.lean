import AppliedLayer

/- The unshifted convention has points at zero.
   In BM4Lower the bottom slots have level one.
   Shift every level, including those inside arities. -/
namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

def raised (k : Kind) := shift Nat.succ k

def moveSlot (k : Kind) (a : Slot k) : Slot (raised k) :=
  ⟨a.val,by rw [raised,shiftSlots,List.length_map]; exact a.isLt⟩

theorem slotsOnto (k : Kind) (b : Slot (raised k)) : ∃ a, moveSlot k a = b := by
  have l : (raised k).slots.length = k.slots.length := by
    rw [raised,shiftSlots,List.length_map]
  exact ⟨⟨b.val,Nat.lt_of_lt_of_eq b.isLt l⟩, Fin.ext rfl⟩

theorem moveChild (k : Kind) (a : Slot k) :
    child (raised k) (moveSlot k a) = raised (child k a) := by
  have h : (raised k).slots[a.val]? = (k.slots[a.val]?).map raised := by
    rw [raised,shiftSlots,List.getElem?_map]
    rfl
  have l : a.val < (raised k).slots.length := (moveSlot k a).isLt
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem a.isLt] at h
  exact Option.some.inj h

theorem level (k : Kind) (a : Slot k) :
    (child (raised k) (moveSlot k a)).level = (child k a).level+1 := by
  rw [moveChild,raised,shiftLevel]

theorem partition (k : Kind) (a : Slot k) :
    ((child (raised k) (moveSlot k a)).level = 1 ↔ (child k a).level = 0) ∧
    (1 < (child (raised k) (moveSlot k a)).level ↔ 0 < (child k a).level) := by
  rw [level]
  exact ⟨Nat.succ_inj, Nat.succ_lt_succ_iff⟩

abbrev Probe (n : Nat) (k : Kind) := One (New n) (raised k)
abbrev JointProbe (n : Nat) (k l : Kind) := Both (New n) (raised k) (raised l)

structure Presentation (n : Nat) (X : Type) where
  kind : X → Kind
  same : X → X → Bool
  test : ∀ x, Probe n (kind x) → Bool
  compare : ∀ x y, JointProbe n (kind x) (kind y) → Ordering

def Presentation.restrictTo (D : Presentation n X) (f : Y → X) : Presentation n Y :=
  ⟨D.kind ∘ f,fun a b => D.same (f a) (f b),fun a => D.test (f a),
    fun a b => D.compare (f a) (f b)⟩

def Presentation.compile (D : Presentation n X) : Positive n X :=
  ⟨raised ∘ D.kind,D.same,fun a u => D.test a (translate u),
    fun a b v => D.compare a b (translate v)⟩

#print axioms partition
end BM4Applied
