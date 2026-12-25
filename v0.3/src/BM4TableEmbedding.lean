import BM4TableRule
import BM4SignRows

/- Computing a slot table is a finite test on each
   supplied witness. The field U remains a predicate.
   At the closed end there is no table accuracy premise.
   The target compares by the computed signs alone. -/
namespace BM4Table
open BM4Tower BM4Relabel BM4JointTable

variable {A I : Type} (d : Nat) {r : A → A → Prop} {c : I → I → Prop}
    {ra : A → A → Ordering} {ci : I → I → Ordering}
    (R : Correct r ra) (C : Correct c ci)

def blank : Tables A I := fun _ _ _ => .eq

def equalNode : DecidableEq (Node A I) :=
  fun x y => decidable_of_iff _ (correctZero d R C blank x y).2.1

section
variable [DecidableEq (Node A I)] [DecidableEq A] [DecidableEq I]
    (U : Word A I → Prop)

include R C in
theorem atStage (n i : Nat) (a : i + n = d+1)
    (B : Supply A I) (T : Tables A I) (K : Coherent d i B)
    (H : Agrees (BM4Tower.lt r c) i B T) (x : Node A I) :
    iter d ra ci (seed d ci U) n i B T x ↔ Real (r:=r) (c:=c) d U i B x := by
  induction n generalizing i B T x with
  | zero =>
    change i = d+1 at a
    subst i
    exact (seedEq d C U H x).trans (initialEq d r c U B K x)
  | succ n ih =>
    rw [iter]
    exact bracketEq d R C U (ih (i+1) (by omega)) K H x

include R C in
theorem agrees (n i : Nat) (a : i + n = d+1)
    (B : Supply A I) (T : Tables A I) (K : Coherent d i B)
    (H : Agrees (BM4Tower.lt r c) i B T) (x : Node A I) :
    iter d ra ci (seed d ci U) n i B T x ↔
      iterate (BM4Tower.lt r c) (initial d r c U) n i B x :=
  (atStage d R C U n i a B T K H x).trans (stages d r c U n i a B K x).symm

end

variable [DecidableEq A] [DecidableEq I] (U : Word A I → Prop)

def accepted : Node A I → Prop :=
  letI := equalNode d R C
  iter d ra ci (seed d ci U) (d+1) 0 (fun _ _ => False) blank

theorem closedEq (x : Node A I) :
    accepted d R C U x ↔ closed d r c U x := by
  letI := equalNode d R C
  exact agrees d R C U (d+1) 0 (Nat.zero_add _) _ _
    (fun j _ l => False.elim (Nat.not_lt_zero _ l))
    (fun j l => False.elim (Nat.not_lt_zero _ l)) x

abbrev Record := Subtype (accepted d R C U)

def prior (x y : Record d R C U) :=
  cmp d ra ci 0 blank x.val y.val = .lt

def record (w : Subtype U) : Record d R C U :=
  ⟨encode d w.val,(closedEq d R C U _).mpr (insert d r c U w).property⟩

theorem inclusion :
    Emb (record d R C U) (order U r c) (prior d R C U) := by
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    exact (insertion d r c U).inj (Subtype.ext e)
  · intro x y
    exact (correctZero d R C blank (encode d x.val) (encode d y.val)).1.trans
      (BM4Tower.cmp r c d x.val y.val)

omit [DecidableEq I] in
theorem recordLinear (lr : BM4Strict.Linear r) (lc : BM4Strict.Linear c) :
    BM4Strict.Linear (prior d R C U) :=
  BM4Strict.pull (f:=Subtype.val) ⟨fun _ _ e => Subtype.ext e,
    fun {x y} => (correctZero d R C blank x.val y.val).1.symm⟩ (linear lr lc)

#print axioms atStage
#print axioms closedEq
#print axioms inclusion
end BM4Table

namespace BM4Table
open BM4BoundedRows BM4Relabel BM4PathEmbedding BM4SignRows BM4RowLex
variable (n d : Nat)

abbrev Block (t : Nat) := Record d low (color t) (U n t)
abbrev before (t : Nat) := prior d low (color t) (U n t)
def localMap (t : Nat) := record d low (color t) (U n t)
def translate : Row n → PSigma (Block n d) :=
  BM4TowerRows.map n (localMap n d)

theorem strict :
    BM4Strict.Linear (Descent (n:=n)) ∧
    BM4Strict.Linear (PSigma.Lex (· < ·) (before n d)) ∧
    Emb (translate n d) Descent (PSigma.Lex (· < ·) (before n d)) := by
  apply BM4TowerRows.strict n (localMap n d) (before n d)
  · exact fun t => inclusion d low (color t) (U n t)
  · intro t
    exact recordLinear d low (color t) (U n t)
      ⟨lowerIrrefl,lowerTrans,lowerTri⟩
      ⟨fun i => Nat.lt_irrefl i.val,fun {_ _ _} => Fin.lt_trans,BM4WordInput.finTri _⟩

#print axioms translate
#print axioms strict
end BM4Table
