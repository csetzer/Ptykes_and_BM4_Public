import BM4TableTransport

/- Interface with Paper I, Definitions 2.6 and 3.6.
   At slot j a symbol has j+1 kinds of lower places.
   Lower table payloads are opaque codes: only the
   zero-place projection is used or verified here.
   The pair argument is a single joint fragment. -/
namespace BM4Table
open BM4Tower

structure Fragment (k : Nat) (p : Fin k → Nat) where
  symbol : ∀ l, Fin (p l) → Nat
  pair : ∀ l, Fin (p l) → Fin (p l) → Nat

namespace Fragment
variable {k : Nat} {p : Fin k → Nat}

def empty (h : ∀ l, p l = 0) : Fragment k p where
  symbol l a := False.elim (Nat.not_le_of_lt a.isLt (Nat.le_trans (Nat.le_of_eq (h l)) (Nat.zero_le _)))
  pair l a _ := False.elim (Nat.not_le_of_lt a.isLt (Nat.le_trans (Nat.le_of_eq (h l)) (Nat.zero_le _)))

theorem unique (h : ∀ l, p l = 0) (x y : Fragment k p) : x = y := by
  cases x with
  | mk s c =>
    cases y with
    | mk t e =>
      have a : s = t := by
        funext l u
        exact False.elim (Nat.not_le_of_lt u.isLt (Nat.le_trans (Nat.le_of_eq (h l)) (Nat.zero_le _)))
      have b : c = e := by
        funext l u
        exact False.elim (Nat.not_le_of_lt u.isLt (Nat.le_trans (Nat.le_of_eq (h l)) (Nat.zero_le _)))
      rw [a,b]
end Fragment

structure Slot (X : Type) (j : Nat) where
  arity : X → Fin (j+1) → Nat
  check : ∀ a, Fragment (j+1) (arity a) → Bool
  sign : ∀ a b, Fragment (j+1) (fun l => arity a l + arity b l) → Ordering

namespace Slot
variable {X : Type} {j : Nat} (D : Slot X j)

def nullary (a : X) := ∀ l, D.arity a l = 0

instance testNull (a : X) : Decidable (D.nullary a) := by
  unfold nullary
  infer_instance

def admits (a : X) : Prop :=
  if h : D.nullary a then D.check a (Fragment.empty h) = true else False

def entry (a b : X) : Ordering :=
  if h : D.nullary a ∧ D.nullary b then
    D.sign a b (Fragment.empty (fun l => by rw [h.1 l,h.2 l]))
  else .eq

theorem testAt {a : X} (h : D.nullary a) (x : Fragment (j+1) (D.arity a)) :
    D.admits a ↔ D.check a x = true := by
  unfold admits
  rw [dite_eq_left h,Fragment.unique h (Fragment.empty h) x]

theorem signAt {a b : X} (h : D.nullary a) (k : D.nullary b)
    (x : Fragment (j+1) (fun l => D.arity a l + D.arity b l)) :
    D.entry a b = D.sign a b x := by
  unfold entry
  rw [dite_eq_left ⟨h,k⟩]
  exact congrArg (D.sign a b) (Fragment.unique (fun l => by rw [h l,k l]) _ x)

theorem arityZero {a : X} (h : D.admits a) : D.nullary a := by
  unfold admits at h
  split at h
  · assumption
  · exact False.elim h

end Slot

variable {A I : Type}
abbrev Context (A I : Type) := (j : Nat) → Slot (Node A I) j
def domain (D : Context A I) : Supply A I := fun j => (D j).admits
def signs (D : Context A I) : Tables A I := fun j => (D j).entry

def replace (D : Context A I) (i : Nat) (V : Slot (Node A I) i) : Context A I :=
  fun j => if h : i = j then h ▸ V else D j

@[simp] theorem same (D : Context A I) (i : Nat) (V : Slot (Node A I) i) :
    replace D i V i = V := by simp [replace]

theorem other (D : Context A I) {i j : Nat} (V : Slot (Node A I) i) (e : j ≠ i) :
    replace D i V j = D j := by simp [replace,Ne.symm e]

-- The symbols outside the requested list, including all
-- positive arities, may depend on the entire request.
-- No preservation or order law on them is assumed.
structure Provider (A I : Type) where
  make : ∀ i, List (Node A I) → (Node A I → Node A I → Ordering) → Slot (Node A I) i
  admits : ∀ i v f, ∀ a ∈ v, (make i v f).admits a
  entry : ∀ i v f, ∀ a ∈ v, ∀ b ∈ v, (make i v f).entry a b = f a b

-- One concrete instance: exactly the requested names
-- check at the empty argument, independently of type.
def plain [DecidableEq (Node A I)] : Provider A I where
  make _ v f :=
    { arity := fun _ _ => 0
      check := fun a _ => decide (a ∈ v)
      sign := fun a b _ => f a b }
  admits := by
    intro i v f a m
    simp [Slot.admits,Slot.nullary,m]
  entry := by
    intro i v f a _ b _
    simp [Slot.entry,Slot.nullary]

#print axioms Fragment.unique
#print axioms Slot.testAt
#print axioms Slot.signAt
#print axioms plain
end BM4Table
