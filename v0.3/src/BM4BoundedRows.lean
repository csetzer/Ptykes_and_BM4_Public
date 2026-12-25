import BM4Rows
import BM4MarkerHeight

/- Paper II, standard bounded rows. A matrix is identified
   by its width and digits. A present zero column has digit
   one on every row. A missing column has digit zero.
   The bound restricts the result, not the initial seed.
   This development uses our own executable BM4 expansion.
   It does not import the upstream BMSArray implementation. -/
namespace BM4BoundedRows
open BM4Padded BM4SeedExpansion BM4Rows BM4RowLex BM4Digits

structure Code where
  width : Nat
  read : Nat → Nat → Nat

def code (w : Mat) : Code := ⟨w.length,digit (columns w)⟩

def Bounded (n : Nat) (a : Code) :=
  (∀ i j, n < j → a.read i j ≤ 1) ∧
  ∃ m w, Reach m (seed m) w ∧ code w = a

def decode (n : Nat) (a : Code) : Mat :=
  (List.range a.width).map fun i =>
    ((List.range n).map (fun j => a.read i j - 1), a.read i n - 1)

variable {n : Nat} {a : Code}

theorem shape (n : Nat) (a : Code) : BM4Padded.fixed n (decode n a) := by
  intro p h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp

theorem readBack (h : Bounded n a) : code (decode n a) = a := by
  obtain ⟨B,m,w,_,rfl⟩ := h
  have len : (decode n (code w)).length = w.length := by simp [decode,code]
  have eq : digit (columns (decode n (code w))) = digit (columns w) := by
    funext i j
    have high := B i j
    change n < j → digit (columns w) i j ≤ 1 at high
    by_cases L : i < w.length
    · have pos : 0 < digit (columns w) i j := by simp [digit,columns,L]
      have D : ∀ k, (code w).read i k = digit (columns w) i k := fun _ => rfl
      conv => lhs; unfold digit
      rw [ite_eq_left (by simpa [columns,len] using L),columns,List.getElem?_map,
        decode,List.getElem?_map,List.getElem?_eq_getElem (by simpa [code] using L)]
      simp only [Option.map_some,Option.getD_some,List.getElem_range,column,entry,D]
      rcases Nat.lt_trichotomy j n with l|rfl|l
      · rw [List.getElem?_append_left (by simpa using l),List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using l)]
        simp only [List.getElem_range,Option.map_some,Option.getD_some]
        omega
      · rw [List.getElem?_append_right (by simp)]
        simp only [List.length_map,List.length_range,Nat.sub_self,List.getElem?_cons_zero,
          Option.getD_some]
        omega
      · rw [List.getElem?_eq_none (by simp;omega)]
        simp only [Option.getD_none]
        exact Nat.le_antisymm pos (high l)
    · simp [digit,columns,len,L]
  exact (congrArg (fun a => Code.mk a _) len).trans (congrArg (Code.mk w.length) eq)

abbrev Row (n : Nat) := Subtype (Bounded n)

def word (x : Row n) : Subtype (generated n) :=
  ⟨decode n x.val,by
    apply rowsIff.mp
    obtain ⟨m,w,r,e⟩ := x.property.2
    exact ⟨shape n x.val,m,w,r,congrArg Code.read (e.trans (readBack x.property).symm)⟩⟩

theorem wordInj : Function.Injective (word (n:=n)) := by
  intro x y e
  exact Subtype.ext ((readBack x.property).symm.trans
    ((congrArg (fun w => code w.val) e).trans (readBack y.property)))

def earlier (x y : Row n) :=
  Test (n+1) y.val.width x.val.read y.val.read

theorem earlierIff (x y : Row n) :
    earlier x y ↔ Earlier (n+1) (columns (word x).val) (columns (word y).val) := by
  have X : code (word x).val = x.val := readBack x.property
  have Y : code (word y).val = y.val := readBack y.property
  unfold earlier
  rw [← X,← Y]
  simp [Earlier,code,columns]

theorem allWords (w : Subtype (generated n)) : ∃ x : Row n, word x = w := by
  have f := fixedWord w.property
  have b : Bounded n (code w.val) := by
    constructor
    · intro i j h
      change digit (columns w.val) i j ≤ 1
      unfold digit
      split
      · rename_i hi
        rw [List.getElem?_eq_getElem hi,Option.getD_some,entry,
          List.getElem?_eq_none (by rw [columnSize f _ (List.getElem_mem hi)]; omega)]
        exact Nat.le_refl _
      · exact Nat.zero_le _
    · exact ⟨n+1,_,seedIff.mpr w.property,by
        change Code.mk _ _ = Code.mk _ _
        rw [List.length_map,digitsPad]⟩
  exact ⟨⟨_,b⟩,Subtype.ext (unique (shape _ _) f (congrArg Code.read (readBack b)))⟩

open BM4RowEmbedding BM4Diagonal BM4MarkerOpening

-- The height at the last collapse may be chosen separately
-- for each diagonal. Earlier marker stages are literal.
variable (n d : Nat) (b : Nat → Nat)
abbrev U (t : Nat) := BM4RowSum.words (source (native n)) t
abbrev Layer (t : Nat) :=
  Stage d lower (· < · : Fin (t+1) → Fin (t+1) → Prop) (U n t) (· < ·) (b t+2)
abbrev Rel (t : Nat) := prior d lower (· < · : Fin (t+1) → Fin (t+1) → Prop) (U n t) (· < ·) (b t+2)
abbrev Target := PSigma (Layer n d b)
abbrev EarlierTerm := PSigma.Lex (· < ·) (Rel n d b)

def lift (z : Output (native n) d) : Target n d b :=
  ⟨z.fst,fromClosed d lower (U n z.fst) (· < ·) (b z.fst) z.snd⟩

theorem liftInj : Function.Injective (lift n d b) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have h : i = j := congrArg PSigma.fst e
  subst j
  have k := (closedEmb d lower (U n i) (· < ·) (b i)).inj (eq_of_heq (PSigma.mk.inj e).2)
  change x = y at k
  rw [k]

theorem liftCmp (x y : Output (native n) d) :
    EarlierTerm n d b (lift n d b x) (lift n d b y) ↔ before (native n) d x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases h : i = j
  · subst j
    unfold EarlierTerm before lift
    rw [BM4CutSum.sameTag,BM4CutSum.sameTag]
    exact (closedEmb d lower (U n i) (· < ·) (b i)).cmp
  · constructor
    · intro p
      unfold lift at p
      cases p with
      | left _ _ l => exact .left _ _ l
      | right => contradiction
    · intro p
      cases p with
      | left _ _ l => exact .left _ _ l
      | right => contradiction

def translate (x : Row n) : Target n d b :=
  lift n d b (BM4Diagonal.write n d (word x))

theorem embedding :
    Function.Injective (translate n d b) ∧
    ∀ x y, EarlierTerm n d b (translate n d b x) (translate n d b y) ↔ earlier x y :=
  ⟨(liftInj n d b).comp ((BM4Diagonal.embedding n d).1.comp wordInj),
   fun x y => (liftCmp n d b _ _).trans
     ((digits (Nat.le_succ n) d (word x) (word y)).trans (earlierIff x y).symm)⟩

-- The equivalence here is external. In particular the
-- implication from rows to the sum assumes the entire
-- row order well-founded, not a list of fixed proofs.
theorem cost (t : Nat) :
    BM4WordInput.WO (Rel n d b t) ↔
      WellFounded (BM4RowSum.cutLt (source (native n)) t) :=
  (BM4MarkerHeight.palette d (b t) t (B:=U n t) (r:=lower) lowerTrans lowerTri).trans
    ((BM4MarkerOrder.palette (d+2) t (B:=U n t) (r:=lower) lowerTrans lowerTri).symm.trans
      (componentIff (native n) d t))

theorem exactWF : WellFounded (EarlierTerm n d b) ↔ WellFounded (earlier (n:=n)) := by
  constructor
  · intro W
    exact Subrelation.wf (r:=InvImage (EarlierTerm n d b) (translate n d b))
      (fun {x y} h => ((embedding n d b).2 x y).mpr h) (InvImage.wf _ W)
  · intro W
    have C (t : Nat) : WellFounded (Rel n d b t) := by
      apply fun h => ((cost n d b t).mpr h).2.2
      let f (x : Subtype (BM4RowSum.cut (source (native n)) t)) :=
        Classical.choose (allWords (n:=n) x.val)
      apply Subrelation.wf (r:=InvImage earlier f) _ (InvImage.wf _ W)
      intro x y h
      apply (earlierIff (f x) (f y)).mpr
      rw [show word (f x) = x.val from Classical.choose_spec (allWords (n:=n) x.val),
          show word (f y) = y.val from Classical.choose_spec (allWords (n:=n) y.val)]
      exact (agree (Nat.le_succ n) (fixedWord (n:=n) x.val.property)
        (fixedWord (n:=n) y.val.property)).mpr h
    exact (PSigma.lex Nat.lt_wfRel (fun t => ⟨Rel n d b t,C t⟩)).wf

#print axioms cost
#print axioms exactWF
#print axioms readBack
#print axioms allWords
#print axioms embedding
end BM4BoundedRows
