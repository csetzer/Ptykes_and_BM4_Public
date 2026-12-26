import BM4BracketIteration

/- No provider and no ambient tree order in the target.
   Use the iterated rules themselves with literal syntax
   equality. The comparison order on trees enters the
   proof of adequacy, not the statement of the map. -/
namespace BM4Table.Brackets
open BM4Tower BM4Relabel BM4JointTable
variable {A I : Type} [DecidableEq A] [DecidableEq I]
    (d : Nat) {r : A → A → Prop} {c : I → I → Prop}
    {ra : A → A → Ordering} {ci : I → I → Ordering}
    (R : Correct r ra) (C : Correct c ci) (U : Word A I → Prop)

local instance : DecidableEq (Node A I) := syntaxEq

def closedRules (ra : A → A → Ordering) (ci : I → I → Ordering) :=
  stages d ra ci U (d+1) 0

def accepts (ra : A → A → Ordering) (ci : I → I → Ordering) :=
  (closedRules d U ra ci).test emptyContext

include R C in
theorem admits (x : Node A I) : accepts d U ra ci x ↔ BM4Tower.closed d r c U x := by
  have h := stageTest d ra ci U (d+1) 0 (Nat.zero_add _) emptyContext x
  have k := atStage d R C U (d+1) 0 (Nat.zero_add _) (domain emptyContext)
    (signs emptyContext)
    (fun j _ l => False.elim (Nat.not_lt_zero j l))
    (fun j l => False.elim (Nat.not_lt_zero j l)) x
  refine (h.trans k).trans ?_
  rw [identification]
  exact ⟨And.left,fun y => ⟨y,fun j _ l => False.elim (Nat.not_lt_zero j l)⟩⟩

abbrev Closed (ra : A → A → Ordering) (ci : I → I → Ordering) :=
  Subtype (accepts d U ra ci)

def entry (ra : A → A → Ordering) (ci : I → I → Ordering)
    (x y : Closed d U ra ci) :=
  (closedRules d U ra ci).sign emptyContext x.val y.val

def earlier (ra : A → A → Ordering) (ci : I → I → Ordering)
    (x y : Closed d U ra ci) := entry d U ra ci x y = .lt

include R C in
theorem reads :
    Correct (fun x y : Closed d U ra ci => BM4Tower.lt r c x.val y.val)
      (entry d U ra ci) := by
  intro x y
  unfold entry closedRules
  rw [stageSign d ra ci U _ _ (Nat.zero_add _)]
  have h := correctZero d R C (signs emptyContext) x.val y.val
  exact ⟨h.1,h.2.1.trans ⟨Subtype.ext,congrArg Subtype.val⟩,h.2.2⟩

def send (w : Subtype U) : Closed d U ra ci :=
  ⟨encode d w.val,(admits d R C U _).mpr (insert d r c U w).property⟩

theorem embeds : Emb (send d R C U) (order U r c) (earlier d U ra ci) := by
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    exact (insertion d r c U).inj (Subtype.ext e)
  · intro x y
    exact (reads d R C U (send d R C U x) (send d R C U y)).1.trans
      (BM4Tower.cmp r c d x.val y.val)

include R C in
theorem ordered (lr : BM4Strict.Linear r) (lc : BM4Strict.Linear c) :
    BM4Strict.Linear (earlier d U ra ci) :=
  BM4Strict.pull (f:=Subtype.val)
    ⟨fun _ _ e => Subtype.ext e,fun {x y} => (reads d R C U x y).1.symm⟩
      (linear lr lc)

#print axioms admits
#print axioms closedRules
#print axioms reads
#print axioms embeds
end BM4Table.Brackets

namespace BM4Table.Brackets.Rows
open BM4BoundedRows BM4Relabel BM4PathEmbedding BM4SignRows
variable (n d : Nat)
abbrev Block (t : Nat) := Closed d (U n t) (basic BM4RowLex.lower) (basic (· < ·))
abbrev before (t : Nat) := earlier d (U n t) (basic BM4RowLex.lower) (basic (· < ·))
def component (t : Nat) := send d low (color t) (U n t)
def translate : Row n → PSigma (Block n d) := BM4TowerRows.map n (component n d)

theorem strict :
    BM4Strict.Linear (Descent (n:=n)) ∧
    BM4Strict.Linear (PSigma.Lex (· < ·) (before n d)) ∧
    Emb (translate n d) Descent (PSigma.Lex (· < ·) (before n d)) := by
  apply BM4TowerRows.strict n (component n d) (before n d)
  · exact fun t => embeds d low (color t) (U n t)
  · intro t
    exact ordered d low (color t) (U n t)
      ⟨BM4RowLex.lowerIrrefl,BM4RowLex.lowerTrans,BM4RowLex.lowerTri⟩
      ⟨fun i => Nat.lt_irrefl i.val,fun {_ _ _} => Fin.lt_trans,BM4WordInput.finTri _⟩

def compareRows (x y : Row n) :=
  blocks (fun t => entry d (U n t) (basic BM4RowLex.lower) (basic (· < ·))) (translate n d x) (translate n d y)

theorem resultSigns : BM4JointTable.Correct (Descent (n:=n)) (compareRows n d) := by
  have p (t : Nat) : BM4JointTable.Correct (before n d t)
      (entry d (U n t) (basic BM4RowLex.lower) (basic (· < ·))) := by
    intro x y
    have a := reads d low (color t) (U n t) x y
    have b := reads d low (color t) (U n t) y x
    exact ⟨Iff.rfl,a.2.1,a.2.2.trans b.1.symm⟩
  intro x y
  have e := (strict n d).2.2
  have k := blocksOk p (translate n d x) (translate n d y)
  exact ⟨k.1.trans e.cmp,k.2.1.trans e.inj.eq_iff,k.2.2.trans e.cmp⟩

#print axioms translate
#print axioms strict
#print axioms resultSigns
end BM4Table.Brackets.Rows
