import BM4RowLex
import BM4Padded
import BM4RowSum
import BM4MarkerOrder

/- Paper II. Standard matrices of height at most n+1.
   The source is the union of the downward closures of the
   diagonals. BM4Rows.seedIff and BM4Rows.rowsIff
   identify this union with the seed-based presentation.
   BM4Diagonal.native proves Native n locally and
   BM4Diagonal.width supplies an explicit search bound.
   BM4BoundedRows then supplies the seed-based embedding
   with no comparison premise.
   No external BM4 Lean library is required here.
   The codomain is the literal-marker subcalculus of Paper II. -/
namespace BM4RowEmbedding
open BM4Padded BM4RowLex BM4RowSum
variable {n : Nat}

def Native (n : Nat) : Prop :=
  ∀ w, generated n w → ∀ t,
    Reach n (diag n t) w ↔ w = diag n t ∨ lt w (diag n t)

def source (law : Native n) : Source (List Nat) where
  gen := generated n
  diag := List.replicate n
  r := lower
  tr := lowerTrans
  tri := lowerTri
  cover := by
    intro w g
    obtain ⟨t,a⟩ := g
    exact ⟨t,(law w ⟨t,a⟩ t).mp a⟩
  history := fun w g t a => trace ((law w g t).mpr (Or.inr a))

variable (law : Native n) (d : Nat)

theorem cutIff (t : Nat) (x : Subtype (generated n)) :
    cut (source law) t x ↔ Reach n (diag n t) x.val :=
  (law x.val x.property t).symm

-- d is the number of marker summands, so k = d + 2.
abbrev Component (t : Nat) := Target (source law) d t
abbrev Output := PSigma (Component law d)
abbrev before := PSigma.Lex (· < ·) (targetLt (source law) d)

def test (t : Nat) (x : Subtype (generated n)) :
    Decidable (cut (source law) t x) := by
  change Decidable (x.val = diag n t ∨ lt x.val (diag n t))
  unfold lt BM4Relabel.Less lower
  infer_instance

variable (cap : ∀ x : Subtype (generated n), {t // Reach n (diag n t) x.val})

def cutBound (x : Subtype (generated n)) : {t // cut (source law) t x} :=
  ⟨(cap x).val,(cutIff law _ x).mpr (cap x).property⟩

def translate : Subtype (generated n) → Output law d :=
  BM4RowSum.all (source law) d (cutBound law cap) (test law)

theorem embedding :
    Function.Injective (translate law d cap) ∧
    ∀ x y, before law d (translate law d cap x) (translate law d cap y) ↔
      First (columns x.val) (columns y.val) := by
  have a := BM4RowSum.embedding (source law) d (cutBound law cap) (test law)
  refine ⟨a.1,fun x y => (a.2 x y).trans ?_⟩
  exact firstDifference (n:=n) (fixedWord x.property) (fixedWord y.property)

-- No search for a proof of Native. It is a Prop parameter.
-- A history supplies the upper bound for the finite search.
def run (x : Subtype (generated n)) (t : Nat) (h : Reach n (diag n t) x.val) :
    Output law d :=
  BM4CutSum.run (cut (source law)) (atCut (source law) d) (test law) x t
    ((cutIff law t x).mpr h)

theorem runEq (x : Subtype (generated n)) (t : Nat) (h : Reach n (diag n t) x.val) :
    run law d x t h = translate law d cap x :=
  compute (source law) d (cutBound law cap) (test law) x t ((cutIff law t x).mpr h)

theorem runCmp {x y : Subtype (generated n)} {t u : Nat}
    (h : Reach n (diag n t) x.val) (g : Reach n (diag n u) y.val) :
    before law d (run law d x t h) (run law d y u g) ↔
      First (columns x.val) (columns y.val) := by
  have a := BM4CutSum.runComparison (cut (source law)) (atCut (source law) d)
    (test law) (targetLt (source law) d) (trichotomy _) (down _) (cmp _ _)
    ((cutIff law t x).mpr h) ((cutIff law u y).mpr g)
  exact a.trans (firstDifference (n:=n) (fixedWord x.property) (fixedWord y.property))

-- The restricted component is as expensive as the cut,
-- independently of how many intervening stages were used.
theorem componentIff (t : Nat) :
    BM4WordInput.WO (targetLt (source law) d t) ↔
      WellFounded (cutLt (source law) t) := by
  let S := source law
  have K := BM4MarkerOrder.palette (r:=S.r) (B:=words S t) (d+2) t S.tr S.tri
  exact K.trans ((BM4WordInput.palette (r:=S.r) (B:=words S t) (d+2) t S.tr S.tri).symm.trans
    (exactCost S (d+2) t))

-- A single expansion cone needs no comparison law about Reach.
-- Its order here is the ordinary lexicographic order on columns.
open BM4Relabel BM4Palette

def segment (n t : Nat) (w : Word (List Nat) (Fin (t+1))) :=
  Reach n (diag n t) (change Fin.val w)

abbrev Cone (n t : Nat) := Subtype (Reach n (diag n t))

def encode (n t : Nat) (x : Cone n t) : Subtype (segment n t) :=
  ⟨clip t x.val, by
    unfold segment
    rw [restore (BM4Padded.palette x.property)]
    exact x.property⟩

def atDiagonal (n t d : Nat) (x : Cone n t) :=
  BM4Marker.embed lower (· < ·) d (encode n t x)

theorem localEmbedding (n t d : Nat) :
    Function.Injective (atDiagonal n t d) ∧
    ∀ x y, BM4Marker.earlier lower (· < ·) d
      (atDiagonal n t d x) (atDiagonal n t d y) ↔
      First (columns x.val) (columns y.val) := by
  have E := BM4Marker.embedding (U:=segment n t) lower (· < ·) d
  constructor
  · intro x y a
    exact Subtype.ext (BM4Palette.injective (BM4Padded.palette x.property)
      (BM4Padded.palette y.property) (congrArg Subtype.val (E.1 a)))
  · intro x y
    exact (E.2 (encode n t x) (encode n t y)).trans
      ((compareClip lower (BM4Padded.palette x.property) (BM4Padded.palette y.property)).trans
        (firstDifference (n:=n) (fixedWord ⟨t,x.property⟩) (fixedWord ⟨t,y.property⟩)))

theorem sameWords (t : Nat) : words (source law) t = segment n t := by
  funext w
  apply propext
  constructor
  · rintro ⟨x,rfl⟩
    unfold segment
    rw [restore (bound (source law) t x)]
    exact (cutIff law t x.val).mp x.property
  · intro h
    let x : Subtype (generated n) := ⟨change Fin.val w,t,h⟩
    exact ⟨⟨x,(cutIff law t x).mpr h⟩,clipChange w⟩

def coneLt (n t : Nat) (x y : Cone n t) :=
  First (columns x.val) (columns y.val)

-- Exact cost of the full set of admitted literal-marker terms
-- over a single cone, even without Native.
theorem localCost (n t d : Nat) :
    BM4WordInput.WO (BM4Marker.earlier (U:=segment n t) lower (· < ·) d) ↔
      WellFounded (coneLt n t) := by
  constructor
  · intro W
    exact Subrelation.wf (r:=InvImage (BM4Marker.earlier (U:=segment n t) lower
      (· < ·) d) (atDiagonal n t d))
      (fun {x y} h => ((localEmbedding n t d).2 x y).mpr h)
      (InvImage.wf _ W.2.2)
  · intro W
    apply (BM4MarkerOrder.palette (r:=lower) (B:=segment n t) (d+2) t
      lowerTrans lowerTri).mpr
    apply BM4WordInput.orderWO (r:=lower) (s:=fun i j : Fin (t+1) => i < j)
      lowerTrans lowerTri (fun {_ _ _} => Fin.lt_trans) (BM4WordInput.finTri _)
    let f : Subtype (segment n t) → Cone n t :=
      fun w => ⟨change Fin.val w.val,w.property⟩
    apply Subrelation.wf (r:=InvImage (coneLt n t) f) _ (InvImage.wf _ W)
    intro x y h
    apply (firstDifference (n:=n) (fixedWord ⟨t,(f x).property⟩)
      (fixedWord ⟨t,(f y).property⟩)).mp
    have E : Emb (@Fin.val (t+1)) (· < ·) (· < ·) :=
      ⟨fun _ _ e => Fin.ext e,fun {_ _} => Iff.rfl⟩
    exact (compareChange Fin.val (r:=lower) (a:=x.val) (b:=y.val) E).mpr h

#print axioms localCost
#print axioms localEmbedding
#print axioms sameWords
#print axioms cutIff
#print axioms embedding
#print axioms runCmp
#print axioms componentIff
end BM4RowEmbedding
