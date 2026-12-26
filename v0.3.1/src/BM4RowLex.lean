import BM4Relabel

/- Concrete lexicographic order in the finite-row argument.
   A column is a fixed-length list of lower entries followed
   by its last entry. The empty lower list is allowed.
   This module compares padded words. The identification of
   their order with BM4 reachability is separate. -/
namespace BM4RowLex
open BM4Relabel

abbrev lower := List.Lex (· < · : Nat → Nat → Prop)
abbrev letter := Prod.Lex lower (· < · : Nat → Nat → Prop)
abbrev lt := Less lower (· < · : Nat → Nat → Prop)

private theorem lexTri {A : Type} {r : A → A → Prop} (T : Tri r) : Tri (List.Lex r) := by
  intro u
  induction u with
  | nil =>
    rintro (_|⟨b,v⟩)
    · exact .inr (.inl rfl)
    · exact .inl .nil
  | cons a u ih =>
    rintro (_|⟨b,v⟩)
    · exact .inr (.inr .nil)
    rcases T a b with l|rfl|g
    · exact .inl (.rel l)
    · rcases ih v with l|rfl|g
      · exact .inl (.cons l)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.cons g))
    · exact .inr (.inr (.rel g))

theorem lowerTri : Tri lower := lexTri Nat.lt_trichotomy
theorem lowerTrans : Tr lower := fun h k => List.lex_trans Nat.lt_trans h k
theorem lowerIrrefl (w : List Nat) : ¬ lower w w := List.lex_irrefl Nat.lt_irrefl w

theorem letterTri : Tri letter := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  rcases lowerTri a b with l|rfl|g
  · exact .inl (.left _ _ l)
  · rcases Nat.lt_trichotomy i j with l|rfl|g
    · exact .inl (.right _ l)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.right _ g))
  · exact .inr (.inr (.left _ _ g))

theorem tri : Tri lt := lexTri letterTri
theorem trans : Tr lt :=
  BM4Relabel.trans (r:=lower) (s:=(· < · : Nat → Nat → Prop)) lowerTrans Nat.lt_trans
theorem irrefl (w : Word (List Nat) Nat) : ¬ lt w w := by
  apply List.lex_irrefl _ w
  rintro ⟨a,i⟩ h
  cases h with
  | left _ _ l => exact lowerIrrefl _ l
  | right _ l => exact Nat.lt_irrefl _ l

def fixed (n : Nat) (w : Word (List Nat) Nat) := ∀ p ∈ w, p.1.length = n
def column (p : List Nat × Nat) := p.1 ++ [p.2]
def columns (w : Word (List Nat) Nat) := w.map column

private theorem append {a b : List Nat} {i j : Nat} (e : a.length = b.length) :
    lower (a ++ [i]) (b ++ [j]) ↔ lower a b ∨ a = b ∧ i < j := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp only [List.nil_append,lower,List.cons_lex_cons_iff,List.not_lex_nil,
        and_false,or_false,true_and,false_or]
    | cons => exact False.elim (Nat.succ_ne_zero _ e.symm)
  | cons x a ih =>
    cases b with
    | nil => exact False.elim (Nat.succ_ne_zero _ e)
    | cons y b =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      simp only [List.cons_append,lower,List.cons_lex_cons_iff,ih e,List.cons.injEq,
        and_or_left,and_assoc,or_assoc]

theorem columnOrder {p q : List Nat × Nat} (e : p.1.length = q.1.length) :
    lower (column p) (column q) ↔ letter p q := by
  rcases p with ⟨a,i⟩
  rcases q with ⟨b,j⟩
  rw [column,column,append e]
  constructor
  · rintro (l|⟨rfl,h⟩)
    · exact .left _ _ l
    · exact .right _ h
  · intro l
    cases l with
    | left _ _ h => exact .inl h
    | right _ h => exact .inr ⟨rfl,h⟩

theorem columnEq {p q : List Nat × Nat} (e : p.1.length = q.1.length) :
    column p = column q ↔ p = q := by
  refine ⟨fun h => ?_,congrArg column⟩
  rcases letterTri p q with l|eq|g
  · exact False.elim (lowerIrrefl _ (h ▸ (columnOrder e).mpr l))
  · exact eq
  · exact False.elim (lowerIrrefl _ (h ▸ (columnOrder e.symm).mpr g))

variable {n : Nat} {u v : Word (List Nat) Nat}

theorem agreement (hu : fixed n u) (hv : fixed n v) :
    List.Lex lower (columns u) (columns v) ↔ lt u v := by
  induction u generalizing v with
  | nil => cases v <;> constructor <;> intro l <;> first | cases l; done | exact .nil
  | cons p u ih =>
    cases v with
    | nil => constructor <;> intro l <;> cases l
    | cons q v =>
      have e := (hu p List.mem_cons_self).trans (hv q List.mem_cons_self).symm
      have H := ih (fun a m => hu a (List.mem_cons_of_mem _ m))
        (v:=v) (fun b m => hv b (List.mem_cons_of_mem _ m))
      change List.Lex lower (column p :: columns u) (column q :: columns v) ↔
        List.Lex letter (p::u) (q::v)
      rw [List.cons_lex_cons_iff,List.cons_lex_cons_iff,columnOrder e,columnEq e,H]


-- Either the left word is exhausted first, or the two
-- columns immediately after a common prefix decide.
def First (x y : List (List Nat)) : Prop :=
  (∃ b v, y = x ++ b :: v) ∨
    ∃ pre a b l m, x = pre ++ a :: l ∧ y = pre ++ b :: m ∧ lower a b

theorem first {x y : List (List Nat)} : List.Lex lower x y ↔ First x y := by
  constructor
  · intro h
    induction h with
    | nil => exact .inl ⟨_,_,rfl⟩
    | rel l => exact .inr ⟨[],_,_,_,_,rfl,rfl,l⟩
    | @cons a x y _ ih =>
      rcases ih with ⟨b,v,rfl⟩|⟨p,b,c,l,m,rfl,rfl,h⟩
      · exact .inl ⟨b,v,rfl⟩
      · exact .inr ⟨a::p,b,c,l,m,rfl,rfl,h⟩
  · have addPrefix (p : List (List Nat)) {l m} (h : List.Lex lower l m) :
        List.Lex lower (p ++ l) (p ++ m) := by
      induction p with
      | nil => exact h
      | cons _ _ ih => exact .cons ih
    rintro (⟨b,v,rfl⟩|⟨p,b,c,l,m,rfl,rfl,h⟩)
    · simpa using addPrefix x (l:=[]) (m:=b::v) .nil
    · exact addPrefix p (.rel h)

theorem firstDifference (hu : fixed n u) (hv : fixed n v) :
    lt u v ↔ First (columns u) (columns v) :=
  (agreement hu hv).symm.trans first

-- A height-zero matrix retains its width. Padding it to
-- one row replaces each empty column by a single zero.
def zeroRows (k : Nat) : Word (List Nat) Nat := List.replicate k ([],0)

theorem zeroFixed (k : Nat) : fixed 0 (zeroRows k) := by
  intro p m
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
  rfl

theorem zeroOrder (k l : Nat) : lt (zeroRows k) (zeroRows l) ↔ k < l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact iff_of_false (irrefl _) (Nat.lt_irrefl _)
    | succ l =>
      refine iff_of_true ?_ (Nat.zero_lt_succ _)
      unfold zeroRows
      rw [List.replicate_succ]
      exact .nil
  | succ k ih =>
    cases l with
    | zero => exact iff_of_false List.not_lex_nil (Nat.not_lt_zero _)
    | succ l =>
      have N : ¬ letter ([],0) ([],0) := fun h => irrefl [([],0)] (.rel h)
      unfold zeroRows lt Less
      rw [List.replicate_succ,List.replicate_succ,List.cons_lex_cons_iff,
        or_iff_right N,and_iff_right rfl,Nat.succ_lt_succ_iff]
      exact ih l

#print axioms tri
#print axioms trans
#print axioms irrefl
#print axioms agreement
#print axioms firstDifference
#print axioms zeroOrder

end BM4RowLex
