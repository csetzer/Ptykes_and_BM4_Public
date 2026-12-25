import BM4TableMixed

/- The complete bounded-row map into the empty-binder
   part of the iterated table operation. A different
   ambient collection may be supplied for each cut and
   each table request. We make no assertion about terms
   which actually apply positive-arity symbols. -/
namespace BM4Table
open BM4Tower BM4JointTable BM4Relabel
variable {A I : Type} (d : Nat) (ra : A → A → Ordering)
    (ci : I → I → Ordering) (G : Provider A I)

def emptyContext : Context A I :=
  fun _ => ⟨fun _ _ => 0,fun _ _ => false,fun _ _ _ => .eq⟩

section
variable [DecidableEq (Node A I)]

-- Supply the joint fragment at each remaining slot,
-- then read the original head comparison.
def readPair : Nat → Nat → Context A I → Node A I → Node A I → Ordering
  | 0, i, D, x, y => cmp d ra ci i (signs D) x y
  | n+1, i, D, x, y =>
    readPair n (i+1) (extendBy d ra ci G i D (pairList d i x y)) x y

theorem pairEq (n i : Nat) (D : Context A I) (x y : Node A I) :
    readPair d ra ci G n i D x y = cmp d ra ci i (signs D) x y := by
  induction n generalizing i D with
  | zero => rfl
  | succ n ih =>
    rw [readPair,ih]
    exact compareEq d ra ci G i D x y

-- Even the guard can be evaluated by finishing the
-- remaining iteration on this pair of raw candidates.
theorem guardEq (n i : Nat) (D : Context A I) (b x : Node A I) :
    readPair d ra ci G (n+1) i D b x = compareIn d ra ci G i D b x :=
  (pairEq d ra ci G (n+1) i D b x).trans (compareEq d ra ci G i D b x).symm
end

variable {ra ci} {r : A → A → Prop} {c : I → I → Prop}
    (R : Correct r ra) (C : Correct c ci)
    [DecidableEq A] [DecidableEq I] (U : Word A I → Prop)

def admitted : Node A I → Prop :=
  letI := equalNode d R C
  repeatOp d ra ci G (project (seed d ci U)) (d+1) 0 emptyContext

theorem closedRestriction (x : Node A I) :
    admitted d G R C U x ↔ BM4Tower.closed d r c U x := by
  letI := equalNode d R C
  have h := restriction d ra ci G U (d+1) 0 (Nat.zero_add _) emptyContext x
  have p := atStage d R C U (d+1) 0 (Nat.zero_add _) (domain emptyContext)
    (signs emptyContext) (fun j _ l => False.elim (Nat.not_lt_zero j l))
    (fun j l => False.elim (Nat.not_lt_zero j l)) x
  refine (h.trans p).trans ?_
  rw [identification]
  exact ⟨And.left,fun a => ⟨a,fun j _ l => False.elim (Nat.not_lt_zero j l)⟩⟩

abbrev Target := Subtype (admitted d G R C U)

def sign (x y : Target d G R C U) : Ordering :=
  letI := equalNode d R C
  readPair d ra ci G (d+1) 0 emptyContext x.val y.val

def lower (x y : Target d G R C U) := sign d G R C U x y = .lt

omit [DecidableEq I] in
theorem signsCorrect :
    Correct (fun x y : Target d G R C U => BM4Tower.lt r c x.val y.val)
      (sign d G R C U) := by
  letI := equalNode d R C
  intro x y
  unfold sign
  rw [pairEq]
  have k := correctZero d R C (signs emptyContext) x.val y.val
  exact ⟨k.1,k.2.1.trans ⟨Subtype.ext,congrArg Subtype.val⟩,k.2.2⟩

def embedWord (w : Subtype U) : Target d G R C U :=
  ⟨encode d w.val,(closedRestriction d G R C U _).mpr (insert d r c U w).property⟩

theorem wordMap : Emb (embedWord d G R C U) (order U r c) (lower d G R C U) := by
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    exact (insertion d r c U).inj (Subtype.ext e)
  · intro x y
    exact (signsCorrect d G R C U (embedWord d G R C U x) (embedWord d G R C U y)).1.trans
      (BM4Tower.cmp r c d x.val y.val)

omit [DecidableEq I] in
theorem targetLinear (lr : BM4Strict.Linear r) (lc : BM4Strict.Linear c) :
    BM4Strict.Linear (lower d G R C U) :=
  BM4Strict.pull (f:=Subtype.val)
    ⟨fun _ _ e => Subtype.ext e,fun {x y} => (signsCorrect d G R C U x y).1.symm⟩
      (linear lr lc)

#print axioms guardEq
#print axioms closedRestriction
#print axioms signsCorrect
#print axioms wordMap
end BM4Table

namespace BM4Table.Result
open BM4BoundedRows BM4Relabel BM4PathEmbedding BM4SignRows

abbrev Family := ∀ t : Nat, Provider (List Nat) (Fin (t+1))
variable (n d : Nat) (G : Family)
abbrev Block (t : Nat) := Target d (G t) low (color t) (U n t)
abbrev before (t : Nat) := lower d (G t) low (color t) (U n t)
def component (t : Nat) := embedWord d (G t) low (color t) (U n t)
def translate : Row n → PSigma (Block n d G) :=
  BM4TowerRows.map n (component n d G)

theorem strict :
    BM4Strict.Linear (Descent (n:=n)) ∧
    BM4Strict.Linear (PSigma.Lex (· < ·) (before n d G)) ∧
    Emb (translate n d G) Descent (PSigma.Lex (· < ·) (before n d G)) := by
  apply BM4TowerRows.strict n (component n d G) (before n d G)
  · exact fun t => wordMap d (G t) low (color t) (U n t)
  · intro t
    exact targetLinear d (G t) low (color t) (U n t)
      ⟨BM4RowLex.lowerIrrefl,BM4RowLex.lowerTrans,BM4RowLex.lowerTri⟩
      ⟨fun i => Nat.lt_irrefl i.val,fun {_ _ _} => Fin.lt_trans,BM4WordInput.finTri _⟩

def finite : Family := fun t =>
  letI := equalNode d low (color t)
  plain

theorem concrete :
    Emb (translate n d (finite d)) Descent (PSigma.Lex (· < ·) (before n d (finite d))) :=
  (strict n d (finite d)).2.2

def compareRows (x y : Row n) :=
  blocks (fun t => sign d (G t) low (color t) (U n t)) (translate n d G x) (translate n d G y)

theorem resultSigns : BM4JointTable.Correct (Descent (n:=n)) (compareRows n d G) := by
  have p (t : Nat) : BM4JointTable.Correct (before n d G t)
      (sign d (G t) low (color t) (U n t)) := by
    intro x y
    have a := signsCorrect d (G t) low (color t) (U n t) x y
    have b := signsCorrect d (G t) low (color t) (U n t) y x
    exact ⟨Iff.rfl,a.2.1,a.2.2.trans b.1.symm⟩
  intro x y
  have e := (strict n d G).2.2
  have k := blocksOk p (translate n d G x) (translate n d G y)
  exact ⟨k.1.trans e.cmp,k.2.1.trans e.inj.eq_iff,k.2.2.trans e.cmp⟩

#print axioms resultSigns
#print axioms translate
#print axioms strict
#print axioms concrete
end BM4Table.Result
