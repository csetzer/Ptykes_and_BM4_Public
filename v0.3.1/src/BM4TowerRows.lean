import BM4PathEmbedding

/- Paper II, Theorem 1.2(c), standard row codes.
   The local targets may vary with the diagonal. We use
   exactly the source word obtained by clipping at the
   least diagonal from which the matrix can be reached.
   The search is bounded by the matrix width. No choice
   of history, compatibility on overlaps or well-order
   assumption enters the map. -/

namespace BM4TowerRows
open BM4Relabel BM4BoundedRows BM4PathEmbedding BM4RowEmbedding
open BM4RowSum BM4Padded BM4RowLex

variable (n : Nat)

def tag (x : Row n) : Nat :=
  BM4CutSum.index (cut (source (BM4Diagonal.native n)))
    (cutBound (BM4Diagonal.native n) (BM4Diagonal.cap n))
    (test (BM4Diagonal.native n)) (word x)

theorem member (x : Row n) :
    cut (source (BM4Diagonal.native n)) (tag n x) (word x) :=
  BM4CutSum.member _ _ _ _

theorem reached (x : Row n) :
    Reach n (diag n (tag n x)) (word x).val :=
  (cutIff (BM4Diagonal.native n) _ _).mp (member n x)

theorem least (x : Row n) {t : Nat} (h : Reach n (diag n t) (word x).val) :
    tag n x ≤ t :=
  BM4CutSum.least _ _ _ ((cutIff (BM4Diagonal.native n) t (word x)).mpr h)

theorem width (x : Row n) : tag n x ≤ (word x).val.length :=
  least n x (BM4Diagonal.width (word x).property)

def input (x : Row n) : Subtype (U n (tag n x)) :=
  restrictWord (source (BM4Diagonal.native n)) (tag n x) ⟨word x,member n x⟩

theorem inputEq (x : Row n) :
    (input n x).val = BM4Palette.clip (tag n x) (word x).val := rfl

theorem restore (x : Row n) : change Fin.val (input n x).val = (word x).val :=
  BM4Palette.restore (BM4Padded.palette (reached n x))

variable {B : Nat → Type} (f : ∀ t, Subtype (U n t) → B t)

def map (x : Row n) : PSigma B :=
  ⟨tag n x,f _ (input n x)⟩

theorem mapEq (x : Row n) : map n f x = ⟨tag n x,f _ (input n x)⟩ := rfl

-- A certificate may give the least diagonal and clipped
-- word by a different computation.
theorem mapAt (x : Row n) (t : Nat)
    (h : Reach n (diag n t) (word x).val)
    (m : ∀ j, Reach n (diag n j) (word x).val → t ≤ j)
    (w : Subtype (U n t)) (e : w.val = BM4Palette.clip t (word x).val) :
    map n f x = ⟨t,f t w⟩ := by
  have k := Nat.le_antisymm (least n x h) (m _ (reached n x))
  subst t
  rw [show w = input n x from Subtype.ext e]
  rfl

variable (s : ∀ t, B t → B t → Prop)
variable (H : ∀ t, Emb (f t) (order (U n t) lower (· < ·)) (s t))

include H in
theorem embedding : Emb (map n f) Descent (PSigma.Lex (· < ·) s) := by
  let S := source (BM4Diagonal.native n)
  let e (t : Nat) (z : Subtype (cut S t)) : B t := f t (restrictWord S t z)
  let cap := cutBound (BM4Diagonal.native n) (BM4Diagonal.cap n)
  let dec := test (BM4Diagonal.native n)
  have inj := BM4CutSum.injective (cut S) cap e dec
    (fun t => (H t).inj.comp (restrictInj S t))
  have cmp := BM4CutSum.comparison (cut S) cap e dec s (trichotomy S) (down S)
    (fun t x y => (H t).cmp.trans (restrictCmp S t x y))
  refine ⟨inj.comp wordInj,?_⟩
  intro x y
  exact (cmp (word x) (word y)).trans
    ((BM4Digits.agree (Nat.le_succ n) (fixedWord (word x).property)
      (fixedWord (word y).property)).symm.trans
      ((earlierIff x y).symm.trans (agrees x y)))

include H in
theorem strict (V : ∀ t, BM4Strict.Linear (s t)) :
    BM4Strict.Linear (Descent (n := n)) ∧
    BM4Strict.Linear (PSigma.Lex (· < ·) s) ∧
    Emb (map n f) Descent (PSigma.Lex (· < ·) s) := by
  have E := embedding n f s H
  have L := BM4Strict.blocks V
  exact ⟨BM4Strict.pull E L,L,E⟩

#print axioms least
#print axioms restore
#print axioms mapAt
#print axioms embedding
#print axioms strict
end BM4TowerRows
