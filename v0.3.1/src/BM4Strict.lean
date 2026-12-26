import BM4UnionRows

/- Strict linearity for the embedding of padded bounded
   rows. First prove irreflexivity on raw heads, then on
   bounded trees and hence on their union. Restrict to
   admitted terms and sum over diagonals. None of these
   steps assumes accessibility of words or terms. -/

namespace BM4Strict
open BM4MarkerOpening BM4Marker BM4Relabel BM4Union

variable {A E X I : Type} {r : A → A → Prop} {p : E → E → Prop} {s : X → X → Prop}

structure Linear (r : A → A → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  trans : Tr r
  tri : Tri r

theorem pull {f : A → E} (F : Emb f r p) (P : Linear p) : Linear r :=
  ⟨fun x h => P.irrefl (f x) (F.cmp.mpr h),
    fun {_ _ _} h k => F.cmp.mp (P.trans (F.cmp.mpr h) (F.cmp.mpr k)),
    fun x y => (P.tri (f x) (f y)).imp F.cmp.mp (Or.imp (fun e => F.inj e) F.cmp.mp)⟩

theorem sum (P : ∀ x, ¬ p x x) (S : ∀ x, ¬ s x x) :
    ∀ z, ¬ Sum.Lex p s z z := by
  rintro (e|x) h
  · cases h with | inl l => exact P _ l
  · cases h with | inr l => exact S _ l

theorem words (R : ∀ x, ¬ r x x) (S : ∀ x, ¬ s x x) :
    ∀ w, ¬ Less r s w w := by
  apply List.lex_irrefl
  rintro ⟨a,x⟩ h
  cases h with
  | left _ _ l => exact R _ l
  | right _ l => exact S _ l

theorem raw (d : Nat) (R : ∀ x, ¬ r x x) (P : ∀ x, ¬ p x x)
    (S : ∀ x, ¬ s x x) : ∀ z, ¬ lt r d p s z z := by
  induction d generalizing E X with
  | zero =>
    rw [lt]
    exact sum P (words R S)
  | succ d ih =>
    rw [lt]
    exact ih (sum P S) (sum P S)

theorem tree (d n : Nat) (R : ∀ x, ¬ r x x) (P : ∀ x, ¬ p x x) :
    ∀ x, ¬ below d r p n x x := by
  induction n with
  | zero => exact fun x => Empty.elim x
  | succ n ih => exact raw d R P ih

theorem union (d : Nat) (R : Linear r) (P : Linear p) : Linear (less d r p) := by
  have L := laws d r p R.trans R.tri P.trans P.tri
  refine ⟨?_,L.1,L.2⟩
  intro x
  obtain ⟨i,y,rfl⟩ := represent d x
  exact fun h => tree d i R.irrefl P.irrefl y ((putEmb d r p i).cmp.mp h)

theorem admittedLinear (d : Nat) (U : Word A I → Prop) (c : I → I → Prop)
    (R : Linear r) (P : Linear p) : Linear (priorAll d r p U c) :=
  pull (f := Subtype.val) (r := priorAll d r p U c)
    ⟨fun _ _ e => Subtype.ext e,Iff.rfl⟩ (union d R P)

theorem blocks {Y : Nat → Type} {v : (t : Nat) → Y t → Y t → Prop}
    (V : ∀ t, Linear (v t)) : Linear (PSigma.Lex (· < ·) v) := by
  constructor
  · rintro ⟨i,x⟩ h
    exact (V i).irrefl x ((BM4CutSum.sameTag v).mp h)
  · intro a b c h k
    cases h with
    | left _ _ h =>
      cases k with
      | left _ _ k => exact .left _ _ (Nat.lt_trans h k)
      | right _ _ => exact .left _ _ h
    | right i h =>
      cases k with
      | left _ _ k => exact .left _ _ k
      | right _ k => exact .right _ ((V i).trans h k)
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rcases Nat.lt_trichotomy i j with l|rfl|l
    · exact .inl (.left _ _ l)
    · exact ((V i).tri x y).imp (.right i) (Or.imp (congrArg (PSigma.mk i)) (.right i))
    · exact .inr (.inr (.left _ _ l))

variable (n d : Nat)

theorem target : Linear (BM4UnionRows.Before n d) := by
  apply blocks
  intro t
  exact admittedLinear d (BM4BoundedRows.U n t) (· < ·)
    (r := BM4RowLex.lower) (p := fun i j : Fin (t+1) => i < j)
    ⟨BM4RowLex.lowerIrrefl,BM4RowLex.lowerTrans,BM4RowLex.lowerTri⟩
    ⟨fun i => Nat.lt_irrefl i.val,fun {_ _ _} => Fin.lt_trans,BM4WordInput.finTri _⟩

theorem source (n : Nat) : Linear (BM4BoundedRows.earlier (n := n)) := by
  let f := fun x : BM4BoundedRows.Row n => (BM4BoundedRows.word x).val
  have F : Emb f BM4BoundedRows.earlier BM4RowLex.lt := by
    constructor
    · exact fun _ _ h => BM4BoundedRows.wordInj (Subtype.ext h)
    · intro x y
      have a := BM4Padded.fixedWord (BM4BoundedRows.word x).property
      have b := BM4Padded.fixedWord (BM4BoundedRows.word y).property
      exact (BM4Digits.agree (Nat.le_succ n) a b).symm.trans
        (BM4BoundedRows.earlierIff x y).symm
  exact pull F ⟨BM4RowLex.irrefl,BM4RowLex.trans,BM4RowLex.tri⟩

theorem embedding :
    Linear (BM4BoundedRows.earlier (n := n)) ∧ Linear (BM4UnionRows.Before n d) ∧
    Emb (BM4UnionRows.map n d) BM4BoundedRows.earlier (BM4UnionRows.Before n d) :=
  ⟨source n,target n d,BM4UnionRows.embedding n d⟩

#print axioms tree
#print axioms union
#print axioms target
#print axioms source
#print axioms embedding
end BM4Strict
