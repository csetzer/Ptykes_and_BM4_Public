import BM4JointTable
import BM4PathEmbedding

/- Paper II, Remark 4.1 and the verification paragraph.
   Compute all three signs on the restricted target. A word
   reads one joint finite matrix. Earlier stages change the
   comparison on names by tagged sum. At the final stage
   the entries are obtained recursively on smaller trees.
   No branch of the algorithm queries admission. -/
namespace BM4Signs
open BM4Relabel BM4JointTable BM4Marker BM4MarkerOpening BM4Union

abbrev CmpRel (X : Type) := X → X → Prop
abbrev Cmp (X : Type) := X → X → Ordering
variable {A E X I : Type} {r : CmpRel A} {p : CmpRel E} {s : CmpRel X}
variable {a : Cmp A} {e : Cmp E} {b : Cmp X}

def tag (e : Cmp E) (b : Cmp X) : Cmp (E ⊕ X)
  | .inl i,.inl j => e i j
  | .inl _,.inr _ => .lt
  | .inr _,.inl _ => .gt
  | .inr x,.inr y => b x y

theorem tagOk (P : Correct p e) (S : Correct s b) :
    Correct (Sum.Lex p s) (tag e b) := by
  rintro (i|i) (j|j)
  · simp only [tag,(P i j).1,(P i j).2.1,(P i j).2.2,Sum.inl.injEq]
    exact ⟨⟨.inl, fun h => by cases h with | inl l => exact l⟩,trivial,
      ⟨.inl, fun h => by cases h with | inl l => exact l⟩⟩
  · exact ⟨⟨fun _ => .sep _ _, fun _ => rfl⟩,⟨(by intro h; cases h),(by intro h; cases h)⟩,
      ⟨(by intro h; cases h),(by intro h; cases h)⟩⟩
  · exact ⟨⟨(by intro h; cases h),(by intro h; cases h)⟩,⟨(by intro h; cases h),(by intro h; cases h)⟩,
      ⟨fun _ => .sep _ _,fun _ => rfl⟩⟩
  · simp only [tag,(S i j).1,(S i j).2.1,(S i j).2.2,Sum.inr.injEq]
    exact ⟨⟨.inr, fun h => by cases h with | inr l => exact l⟩,trivial,
      ⟨.inr, fun h => by cases h with | inr l => exact l⟩⟩

def headCmp (a : Cmp A) : (d : Nat) → {E X : Type} →
    Cmp E → Cmp X → Cmp (Raw A d E X)
  | 0, _, _, e,b => tag e (fun u v => compareWords a u v (table b u v))
  | d+1, _, _, e,b => headCmp a d (tag e b) (tag e b)

theorem headOk (R : Correct r a) (d : Nat) (P : Correct p e) (S : Correct s b) :
    Correct (lt r d p s) (headCmp a d e b) := by
  induction d generalizing E X with
  | zero => exact tagOk P (correct R S)
  | succ d ih => exact ih (tagOk P S) (tagOk P S)

variable (d : Nat)

def tree (a : Cmp A) (e : Cmp E) : (n : Nat) → Cmp (Tree A d E n)
  | 0 => fun x => Empty.elim x
  | n+1 => headCmp a d e (tree a e n)

theorem treeOk (R : Correct r a) (P : Correct p e) (n : Nat) :
    Correct (below d r p n) (tree d a e n) := by
  induction n with
  | zero => exact fun x => Empty.elim x
  | succ n ih => exact headOk R d P ih

def together (a : Cmp A) (e : Cmp E) (x y : Rep d A E) :=
  tree d a e (max x.1 y.1)
    (up d x.2 _ (Nat.le_max_left _ _)) (up d y.2 _ (Nat.le_max_right _ _))

def pack (x : Rep d A E) : Space d A E := put d x.1 x.2

theorem togetherOk (R : Correct r a) (P : Correct p e) (x y : Rep d A E) :
    (together d a e x y = .lt ↔ less d r p (pack d x) (pack d y)) ∧
    (together d a e x y = .eq ↔ pack d x = pack d y) ∧
    (together d a e x y = .gt ↔ less d r p (pack d y) (pack d x)) := by
  let n := max x.1 y.1
  have F := putEmb d r p n
  have C := treeOk d R P n (up d x.2 _ (Nat.le_max_left _ _))
    (up d y.2 _ (Nat.le_max_right _ _))
  unfold pack
  rw [← putUp d x.2 (Nat.le_max_left x.1 y.1),← putUp d y.2 (Nat.le_max_right x.1 y.1)]
  exact ⟨C.1.trans F.cmp.symm,C.2.1.trans ⟨congrArg _,fun h => F.inj h⟩,
    C.2.2.trans F.cmp.symm⟩

def union (R : Correct r a) (P : Correct p e) (x y : Space d A E) : Ordering :=
  Quotient.liftOn₂ x y (together d a e) (by
    intro i j k l ik jl
    have hx : pack d i = pack d k := Quotient.sound ik
    have hy : pack d j = pack d l := Quotient.sound jl
    have C := togetherOk d R P i j
    rw [hx,hy] at C
    have D := togetherOk d R P k l
    cases h : together d a e i j with
    | lt => exact (D.1.mpr (C.1.mp h)).symm
    | eq => exact (D.2.1.mpr (C.2.1.mp h)).symm
    | gt => exact (D.2.2.mpr (C.2.2.mp h)).symm)

theorem unionOk (R : Correct r a) (P : Correct p e) :
    Correct (less d r p) (union d R P) := by
  intro x y
  exact Quotient.inductionOn₂ x y (fun i j => togetherOk d R P i j)

#print axioms headOk
#print axioms unionOk
end BM4Signs
