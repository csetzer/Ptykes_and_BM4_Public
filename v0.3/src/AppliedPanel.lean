import AppliedJoint

/- Old syntax is a summand. Z can carry additional labels,
   applications and binding data. No order on Z is needed. -/
namespace BM4Applied
open BM4Table BM4Table.Brackets BM4Tower
variable {A I Z : Type}

abbrev Term (A I Z : Type) := Node A I ⊕ Z
abbrev Shapes (Z : Type) := (i : Nat) → Z → Shape i
def ar (s : Shapes Z) (i : Nat) : Term A I Z → Shape i
  | .inl _ => zero i
  | .inr z => s i z

structure Panel (A I : Type) (s : Shapes Z) (i : Nat) where
  present : Term A I Z → Bool
  read : ∀ a b : Term A I Z, Joint (ar s i a) (ar s i b) → Ordering

abbrev Env (A I : Type) (s : Shapes Z) := (i : Nat) → Panel A I s i
variable {s : Shapes Z}

def projectAt {i : Nat} (P : Panel A I s i) : Slot (Node A I) i where
  arity _ _ := 0
  check a _ := P.present (.inl a)
  sign a b _ := P.read (.inl a) (.inl b) (unitJoint i)

def restrict (E : Env A I s) : Context A I := fun i => projectAt (E i)

def start (A I : Type) (s : Shapes Z) : Env A I s :=
  fun _ => ⟨fun _ => false,fun _ _ _ => .eq⟩

theorem startEq : restrict (start A I s) = emptyContext := rfl

variable [DecidableEq (Node A I)] [DecidableEq Z]
abbrev Reply (A I : Type) (s : Shapes Z) (i : Nat) :=
  ∀ a b : Term A I Z, Joint (ar s i a) (ar s i b) → Ordering

def putPanel (i : Nat) (E : Env A I s) (v : List (Term A I Z))
    (r : Reply A I s i) : Env A I s :=
  let p : Panel A I s i :=
    ⟨fun a => decide (a ∈ v),fun a b q => if a ∈ v ∧ b ∈ v then r a b q else .eq⟩
  fun j => if h : i = j then h ▸ p else E j

theorem putEq (i : Nat) (E : Env A I s) (v : List (Term A I Z))
    (w : List (Node A I)) (r : Reply A I s i) (f : Node A I → Node A I → Ordering)
    (mem : ∀ a, Sum.inl a ∈ v ↔ a ∈ w)
    (ans : ∀ a b, r (.inl a) (.inl b) (unitJoint i) = f a b) :
    restrict (putPanel i E v r) = give i (restrict E) w f := by
  funext j
  by_cases h : i = j
  · subst j
    simp only [restrict,putPanel,dite_true,give,same]
    unfold projectAt emptySlot
    congr 1
    · funext a F
      simp only [mem,Nullary.check,Bool.and_true]
    · funext a b H
      simp only [mem,ans,Nullary.sign,Nullary.opened,indexedEq]
  · simp only [restrict,putPanel,dite_eq_right h,give,other _ _ (Ne.symm h)]

#print axioms putEq
end BM4Applied
