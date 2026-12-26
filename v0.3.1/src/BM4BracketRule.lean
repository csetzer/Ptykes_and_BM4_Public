import BM4BracketEmpty
import BM4BracketIndex
import BM4BracketHeight
import BM4BracketSyntax

/- Paper I, Definition 3.6 restricted to heads whose
   brackets bind the empty tuple. No base labels at X₀.
   At each stage use the preceding presentation for
   both the head test and the comparison of candidates.
   Body entries are computed at smaller bracket height
   in precisely the old context. -/
namespace BM4Table.Brackets
open BM4Tower

variable {A I : Type}

structure Rules (A I : Type) where
  test : Operation A I
  sign : Context A I → Node A I → Node A I → Ordering

variable [DecidableEq (Node A I)]

def give (i : Nat) (D : Context A I) (v : List (Node A I))
    (f : Node A I → Node A I → Ordering) :=
  replace D i (emptySlot i v (indexed v f))

variable (d i : Nat) (P : Rules A I) (D : Context A I)

-- At budget zero the value is immaterial. One step
-- beyond the maximum height always suffices.
def compareAt : Nat → Node A I → Node A I → Ordering
  | 0, _, _ => .eq
  | n+1, x, y =>
    P.sign (give i D (pairList d i x y) (compareAt n)) x y

def compareHead (x y : Node A I) : Ordering :=
  compareAt d i P D (max (height d i x) (height d i y) + 1) x y

inductive Pass : Node A I → Prop where
  | head {x}
      (bodies : ∀ b ∈ symbols d i x, Pass b)
      (record : P.test (give i D (symbols d i x) (compareHead d i P D)) x)
      (guard : ∀ b ∈ symbols d i x, compareHead d i P D b x = .lt) :
      Pass x

def collapse : Rules A I where
  test := Pass d i P
  sign := compareHead d i P

def repeatFrom (Q : Rules A I) : Nat → Nat → Rules A I
  | 0, _ => Q
  | n+1, j => collapse d j (repeatFrom Q n (j+1))

variable [DecidableEq A] (ra : A → A → Ordering) (ci : I → I → Ordering)
    (U : BM4Relabel.Word A I → Prop)

-- The seed reads every valid direct argument by a
-- supplied sign. Marker slots >= d fail the seed check.
def inputRules : Rules A I where
  test := project (seed d ci U)
  sign E := cmp d ra ci (d+1) (signs E)

def stages := repeatFrom d (inputRules d ra ci U)

#print axioms give
#print axioms compareAt
#print axioms collapse
#print axioms stages
end BM4Table.Brackets
