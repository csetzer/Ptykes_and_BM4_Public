import AppliedPanel

/- One step of the block rule with a supplied syntax.
   A key names a bracket, including its body. The same
   key can occur in many applications in the record.
   keep retains the caller, inst acts on the body.
   At slot i the point input is included in Shape i. -/
namespace BM4Applied
open BM4Table BM4Table.Brackets BM4Tower
variable {A I Z : Type}

variable {s : Shapes Z}
structure Syntax (A I : Type) (s : Shapes Z) where
  list : Nat → Term A I Z → List (Term A I Z)
  rank : Nat → Term A I Z → Nat
  ready : Nat → Env A I s → Term A I Z → Prop
  add : ∀ i, Env A I s → Shape i → Env A I s
  keep : ∀ i, Shape i → Term A I Z → Term A I Z
  inst : ∀ i (b : Term A I Z) {H}, Place (ar s i b) H → Term A I Z
  smaller : ∀ i x b, b ∈ list i x → ∀ H (p : Place (ar s i b) H),
    rank i (inst i b p) < rank i x

structure Rule (A I : Type) (s : Shapes Z) where
  ok : Env A I s → Term A I Z → Prop
  cmp : Env A I s → Term A I Z → Term A I Z → Ordering

def identityPlace {i : Nat} (F : Shape i) : Place F F :=
  ⟨fun _ => id,fun _ _ _ e => e,fun _ _ => rfl,fun _ _ _ => rfl⟩

variable [DecidableEq (Node A I)] [DecidableEq Z]
    (S : Syntax A I s) (i : Nat) (P : Rule A I s)

def answers (E : Env A I s)
    (f : Env A I s → Term A I Z → Term A I Z → Ordering) : Reply A I s i :=
  fun a b q => f (S.add i E q.target) (S.inst i a q.left) (S.inst i b q.right)

def evaluate : Nat → Env A I s → Term A I Z → Term A I Z → Ordering
  | 0, _, _, _ => .eq
  | k+1, E, x, y =>
    P.cmp (putPanel i E (S.list i x ++ S.list i y) (answers S i E (evaluate k))) x y

def sign (E : Env A I s) (x y : Term A I Z) :=
  evaluate S i P (max (S.rank i x) (S.rank i y) + 1) E x y

def body (b : Term A I Z) := S.inst i b (identityPlace _)

inductive Accept : Env A I s → Term A I Z → Prop where
  | head {E x} (well : S.ready i E x)
      (children : ∀ b ∈ S.list i x,
        Accept (S.add i E (ar s i b)) (body S i b))
      (candidate : P.ok (putPanel i E (S.list i x) (answers S i E (sign S i P))) x)
      (guard : ∀ b ∈ S.list i x, sign S i P (S.add i E (ar s i b))
        (body S i b) (S.keep i (ar s i b) x) = .lt) : Accept E x

def step : Rule A I s := ⟨Accept S i P,sign S i P⟩

def iterate (Q : Rule A I s) : Nat → Nat → Rule A I s
  | 0, _ => Q
  | m+1, j => step S j (iterate Q m (j+1))

#print axioms step
end BM4Applied
