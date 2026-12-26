import BM4Diagonal

/- The finite prefix argument of Hunter, Lemma 2.3 and
   Corollary 2.4, for the padded operation. Two descendants
   of any common source are comparable by expansion paths.
   Strict comparison then uses just one-step decrease.
   No well-ordering of matrices is used here. -/
namespace BM4PathOrder
open BM4Padded BM4PaddedPrefix BM4Diagonal BM4PaddedDescent
variable {n : Nat} {x y w : Mat}

theorem siblings (n : Nat) (stem : Mat) (last : Col) {k l : Nat}
    (h : k ≤ l) : expand n stem last k <+: expand n stem last l := by
  induction h with
  | refl => exact ⟨[],List.append_nil _⟩
  | step _ ih =>
    apply ih.trans
    unfold expand
    dsimp only
    split
    · exact ⟨[],List.append_nil _⟩
    · simp only [BM4Palette.copies,List.range_succ (n:=_+1),
        List.map_append,List.flatten_append,← List.append_assoc]
      exact List.prefix_append _ _

-- One first step followed by zero or more steps.
def Positive (n : Nat) (x y : Mat) : Prop :=
  ∃ stem last k, x = stem ++ [last] ∧ Reach n (expand n stem last k) y

theorem first (p : Reach n x y) : y = x ∨ Positive n x y := by
  induction p with
  | same => exact .inl rfl
  | step k _ ih =>
    rcases ih with e|⟨s,z,j,f,h⟩
    · exact .inr ⟨_,_,k,e.symm,.same⟩
    · exact .inr ⟨s,z,j,f,.step k h⟩

theorem child {stem : Mat} {last : Col} (k : Nat)
    (p : Reach n (stem ++ [last]) y) :
    Reach n (expand n stem last k) y ∨ Reach n y (expand n stem last k) := by
  rcases first p with rfl|⟨s,z,l,e,h⟩
  · exact .inr (.step k .same)
  have q := List.append_inj' e rfl
  rw [q.1,(List.cons.inj q.2).1]
  rcases Nat.le_total k l with a|a
  · rcases through (siblings n s z a) h with r|⟨r,_⟩
    · exact .inl r
    · exact .inr (truncate r)
  · exact .inl (compose (truncate (siblings n s z a)) h)

theorem comparable (p : Reach n w x) (q : Reach n w y) :
    Reach n x y ∨ Reach n y x := by
  induction p with
  | same => exact .inl q
  | step k _ ih =>
    rcases ih with h|h
    · exact child k h
    · exact .inr (.step k h)

theorem total (gx : generated n x) (gy : generated n y) :
    Reach n x y ∨ Reach n y x := by
  obtain ⟨t,p⟩ := gx
  obtain ⟨u,q⟩ := gy
  rcases Nat.le_total t u with h|h
  · exact comparable (compose (truncate (diagPrefix h)) p) q
  · exact comparable p (compose (truncate (diagPrefix h)) q)

theorem comparison (gx : generated n x) (gy : generated n y) :
    BM4RowLex.lt x y ↔ Reach n y x ∧ x ≠ y := by
  constructor
  · intro h
    have ne : x ≠ y := by
      rintro rfl
      exact BM4RowLex.irrefl _ h
    refine ⟨?_,ne⟩
    rcases total gx gy with r|r
    · rcases descent (fixedWord gx) r with e|l
      · exact False.elim (ne e.symm)
      · exact False.elim (BM4RowLex.irrefl _ (BM4RowLex.trans h l))
    · exact r
  · rintro ⟨r,ne⟩
    exact (descent (fixedWord gy) r).resolve_left ne

theorem positive (gx : generated n x) (gy : generated n y) :
    BM4RowLex.lt x y ↔ Positive n y x := by
  constructor
  · intro h
    obtain ⟨r,ne⟩ := (comparison gx gy).mp h
    exact (first r).resolve_left ne
  · rintro ⟨s,z,k,rfl,r⟩
    have f := fixedWord gy
    have l := decreases k f
    rcases descent (fixedStep k f) r with rfl|h
    · exact l
    · exact BM4RowLex.trans h l

#print axioms comparable
#print axioms comparison
#print axioms positive
end BM4PathOrder
