import BM4RowEmbedding
import BM4PaddedDescent
import BM4Digits

/- A protected prefix can be lost only by visiting it.
   Thus for comparisons with a diagonal, one-step decrease
   suffices. No trichotomy for the descent relation is
   required. In particular the width bounds the diagonal
   search even when we forget the expansion history. -/
namespace BM4Diagonal
open BM4Padded BM4PaddedPrefix BM4RowLex BM4RowEmbedding
variable {n t : Nat} {a b w : Mat}

theorem compose (h : Reach n a b) (g : Reach n b w) : Reach n a w := by
  induction g with
  | same => exact h
  | step k _ ih => exact .step k ih

theorem through (p : a <+: b) (h : Reach n b w) :
    Reach n a w ∨ (a <+: w ∧ a.length < w.length) := by
  have q : Reach n a w ∨ a <+: w := by
    induction h with
    | same => exact .inr p
    | @step stem last k _ ih =>
      rcases ih with r|r
      · exact .inl (.step k r)
      rcases Nat.eq_or_lt_of_le r.length_le with e|l
      · rw [r.eq_of_length e]
        exact .inl (.step k .same)
      · have y : a <+: stem := by
          rw [List.prefix_iff_eq_take] at r ⊢
          rw [List.take_append_of_le_length (by simp at l; omega)] at r
          exact r
        exact .inr (y.trans (BM4PaddedPrefix.prefix _ _ _ _))
  rcases q with q|q
  · exact .inl q
  rcases Nat.eq_or_lt_of_le q.length_le with e|l
  · rw [q.eq_of_length e]
    exact .inl .same
  · exact .inr ⟨q,l⟩

theorem splitAt (g : generated n w) (t : Nat) :
    Reach n (diag n t) w ∨
    (diag n t <+: w ∧ (diag n t).length < w.length) := by
  obtain ⟨u,h⟩ := g
  rcases Nat.le_total u t with l|l
  · exact .inl (compose (truncate (diagPrefix l)) h)
  · exact through (diagPrefix l) h

theorem width (g : generated n w) : Reach n (diag n w.length) w := by
  rcases splitAt g w.length with h|⟨_,h⟩
  · exact h
  · rw [diag,BM4Palette.diagonal,List.length_map,List.length_range] at h
    exact False.elim (Nat.not_lt_of_ge (Nat.le_succ _) h)

theorem extension (p : a <+: b) (h : a.length < b.length) : lt a b := by
  obtain ⟨v,rfl⟩ := p
  cases v with
  | nil => simp at h
  | cons x v =>
    clear h
    induction a with
    | nil => exact .nil
    | cons z a ih => exact .cons ih

theorem enter (g : generated n w) (h : w = diag n t ∨ lt w (diag n t)) :
    Reach n (diag n t) w := by
  rcases splitAt g t with r|⟨p,l⟩
  · exact r
  · rcases h with rfl|h
    · exact False.elim (Nat.lt_irrefl _ l)
    · exact False.elim (irrefl _ (BM4RowLex.trans h (extension p l)))

theorem native (n : Nat) : Native n :=
  fun _ g t => ⟨BM4PaddedDescent.descent (fixedDiag n t),enter g⟩

def cap (n : Nat) (x : Subtype (generated n)) : {t // Reach n (diag n t) x.val} :=
  ⟨x.val.length,width x.property⟩

-- No supplied history, external comparison theorem or
-- well-foundedness assumption is a parameter of this map.
def write (n d : Nat) (x : Subtype (generated n)) : Output (native n) d :=
  run (native n) d x x.val.length (width x.property)

theorem writeEq (n d : Nat) (x : Subtype (generated n)) :
    write n d x = translate (native n) d (cap n) x :=
  rfl

theorem embedding (n d : Nat) :
    Function.Injective (write n d) ∧
    ∀ x y, before (native n) d (write n d x) (write n d y) ↔
      First (columns x.val) (columns y.val) :=
  BM4RowEmbedding.embedding (native n) d (cap n)

theorem digits {h : Nat} (le : n ≤ h) (d : Nat) (x y : Subtype (generated n)) :
    before (native n) d (write n d x) (write n d y) ↔
      BM4Digits.Earlier h (columns x.val) (columns y.val) :=
  ((embedding n d).2 x y).trans
    ((firstDifference (n:=n) (fixedWord x.property) (fixedWord y.property)).symm.trans
      (BM4Digits.agree le (fixedWord x.property) (fixedWord y.property)).symm)

#print axioms native
#print axioms embedding
#print axioms digits
#print axioms through
#print axioms width
#print axioms enter
end BM4Diagonal
