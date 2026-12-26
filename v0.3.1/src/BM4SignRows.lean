import BM4Signs

/- Decide comparison in the sum without testing the
   field and without obtaining a least representative.
   All heights use exactly the joint comparison from
   BM4Signs. In the source the sign detects positive
   expansion descent, including across different cuts. -/
namespace BM4SignRows
open BM4JointTable BM4Signs BM4UnionRows BM4RowLex BM4PathEmbedding
open BM4BoundedRows

variable {X : Type} {s : X → X → Prop}

def basic (s : X → X → Prop) [DecidableRel s] : Cmp X :=
  fun x y => if s x y then .lt else if s y x then .gt else .eq

theorem basicOk [DecidableRel s] (H : BM4Strict.Linear s) :
    Correct s (basic s) := by
  intro x y
  have no {x y} (h : s x y) : ¬s y x := fun k => H.irrefl x (H.trans h k)
  have ne {x y} (h : s x y) : x ≠ y := by rintro rfl; exact H.irrefl _ h
  rcases H.tri x y with h|rfl|h
  · simp [basic,h,no h,ne h]
  · simp [basic,H.irrefl]
  · simp [basic,h,no h,(ne h).symm]

theorem low : Correct lower (basic lower) :=
  basicOk ⟨lowerIrrefl,lowerTrans,lowerTri⟩

theorem color (t : Nat) :
    Correct (fun i j : Fin (t+1) => i < j) (basic (· < ·)) :=
  basicOk ⟨fun i => Nat.lt_irrefl i.val,fun {_ _ _} => Fin.lt_trans,
    BM4WordInput.finTri _⟩

variable {Y : Nat → Type}

def blocks (f : ∀ i, Cmp (Y i)) (x y : PSigma Y) : Ordering :=
  if h : x.fst = y.fst then f _ (h ▸ x.snd) y.snd
  else if x.fst < y.fst then .lt else .gt

theorem blocksOk {v : ∀ i, Y i → Y i → Prop} {f : ∀ i, Cmp (Y i)}
    (H : ∀ i, Correct (v i) (f i)) :
    Correct (PSigma.Lex (· < ·) v) (blocks f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  have sep {i j} (a : Y i) (b : Y j) (l : i < j) :
      PSigma.Lex (· < ·) v ⟨i,a⟩ ⟨j,b⟩ ∧
      (PSigma.mk i a : PSigma Y) ≠ ⟨j,b⟩ ∧
      ¬ PSigma.Lex (· < ·) v ⟨j,b⟩ ⟨i,a⟩ :=
    ⟨.left _ _ l, fun e => Nat.ne_of_lt l (congrArg PSigma.fst e),
      fun e => Nat.not_le_of_lt l (BM4CutSum.tagLe v e)⟩
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · obtain ⟨a,b,c⟩ := sep x y l
    simp [blocks,Nat.ne_of_lt l,l,a,b,c]
  · have E : (PSigma.mk i x : PSigma Y) = ⟨i,y⟩ ↔ x = y :=
      ⟨fun h => eq_of_heq (PSigma.mk.inj h).2,congrArg (PSigma.mk i)⟩
    rw [BM4CutSum.sameTag,BM4CutSum.sameTag,E]
    simpa [blocks] using H i x y
  · obtain ⟨a,b,c⟩ := sep y x l
    simp [blocks,(Nat.ne_of_lt l).symm,Nat.not_lt_of_ge (Nat.le_of_lt l),a,b.symm,c]

variable (n d : Nat)

def component (t : Nat) (x y : Part n d t) : Ordering :=
  union d low (color t) x.val y.val

theorem componentOk (t : Nat) : Correct (Lt n d t) (component n d t) := by
  intro x y
  have L := unionOk d low (color t) x.val y.val
  exact ⟨L.1,L.2.1.trans ⟨Subtype.ext,congrArg Subtype.val⟩,L.2.2⟩

def run := blocks (component n d)

theorem runOk : Correct (Before n d) (run n d) := blocksOk (componentOk n d)

theorem rows : Correct (Descent (n:=n))
    (fun x y => run n d (BM4UnionRows.map n d x) (BM4UnionRows.map n d y)) := by
  intro x y
  have L := runOk n d (BM4UnionRows.map n d x) (BM4UnionRows.map n d y)
  have F := BM4PathEmbedding.embedding n d
  exact ⟨L.1.trans F.cmp,L.2.1.trans ⟨fun e => F.inj e,congrArg _⟩,
    L.2.2.trans F.cmp⟩

#print axioms run
#print axioms runOk
#print axioms rows
end BM4SignRows
