import BM4Diagonal
import BM4SeedExpansion
import BM4ZeroPadding

/- Physical rows can be trimmed and restored. The seed
   index n denotes n+1 physical rows before trimming.
   A common zero extension identifies two presentations,
   including the all-zero matrices of any given width. -/
namespace BM4Rows
open BM4Padded BM4SeedExpansion BM4Diagonal
open BM4ZeroPadding
variable {n m h : Nat} {u v w : Mat}

theorem inject {a b : Mat} (e : a.map pad = b.map pad) : a = b := by
  induction a generalizing b with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at e
    | cons y ys =>
      have p := List.cons.inj e
      rw [padInj p.1,ih p.2]

theorem fixedReach (f : fixed n u) (r : Reach n u v) : fixed n v := by
  induction r with
  | same => exact f
  | step k _ ih => exact fixedStep k ih

theorem forward (f : fixed n u) (r : Reach n u v) :
    Reach (n+1) (u.map pad) (v.map pad) := by
  induction r with
  | same => exact .same
  | @step stem last k e ih =>
    rw [List.map_append,List.map_singleton] at ih
    rw [← expandPad k (fixedReach f e)]
    exact .step k ih

theorem back (f : fixed n u) (r : Reach (n+1) (u.map pad) v) :
    ∃ w, Reach n u w ∧ w.map pad = v := by
  induction r with
  | same => exact ⟨_,.same,rfl⟩
  | @step stem last k _ ih =>
    obtain ⟨z,e,hz⟩ := ih
    obtain ⟨s,l,rfl,rfl,h⟩ := List.map_eq_append_iff.mp hz
    obtain ⟨a,rfl,rfl⟩ := List.map_eq_singleton_iff.mp h
    exact ⟨_,.step k e,(expandPad k (fixedReach f e)).symm⟩

theorem firstStep {v : Mat} (r : Reach n (seed n) v) :
    v = seed n ∨ ∃ t, Reach n
      (expand n [(List.replicate n 0,0)] (List.replicate n 1,1) t) v := by
  induction r with
  | same => exact .inl rfl
  | @step stem last k _ ih =>
    rcases ih with e|⟨t,h⟩
    · have q := List.append_inj' (show stem ++ [last] =
        [(List.replicate n 0,0)] ++ [(List.replicate n 1,1)] from e) rfl
      rw [q.1,(List.cons.inj q.2).1]
      exact .inr ⟨k,.same⟩
    · exact .inr ⟨t,.step k h⟩

theorem excludes (n : Nat) (v : Mat) : ¬ (seed n <+: v.map pad) := by
  intro p
  have m := p.subset (show (List.replicate n 1,1) ∈ seed n by simp [seed])
  obtain ⟨x,_,q⟩ := List.mem_map.mp m
  simp [pad] at q

theorem seedIff :
    Reach (n+1) (seed (n+1)) (v.map pad) ↔ generated n v := by
  constructor
  · intro r
    rcases firstStep r with eq|⟨t,h⟩
    · exact False.elim (excludes _ _ (by rw [eq];exact ⟨[],List.append_nil _⟩))
    rw [expansion] at h
    obtain ⟨w,g,e⟩ := back (fixedDiag _ _) h
    exact ⟨t, inject e ▸ g⟩
  · rintro ⟨t,g⟩
    have s := Reach.step (n:=n+1) (stem:=[(List.replicate (n+1) 0,0)])
      (last:=(List.replicate (n+1) 1,1)) t .same
    rw [expansion] at s
    exact compose s (forward (fixedDiag _ _) g)

theorem seedGen (r : Reach n (seed n) w) : generated n w :=
  ⟨1,r⟩

theorem padIff : generated (n+1) (v.map pad) ↔ generated n v := by
  constructor
  · intro g
    rcases splitAt g 1 with r|⟨p,_⟩
    · exact seedIff.mp r
    · exact False.elim (excludes (n+1) v p)
  · exact fun g => seedGen (seedIff.mpr g)

open BM4RowLex BM4Digits

theorem entryZero (l : List Nat) (r : Nat) :
    entry (l ++ [0]) r = entry l r := by
  unfold entry
  rcases Nat.lt_or_ge r l.length with h|h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h,List.getElem?_eq_none h]
    cases r - l.length <;> simp

theorem digitsPad (w : Mat) : digit (columns (w.map pad)) = digit (columns w) := by
  funext i r
  simp only [digit,columns,List.length_map,List.getElem?_map]
  cases w[i]? with
  | none => rfl
  | some a => simp only [Option.map_some,Option.getD_some,column,pad,entryZero]

theorem unique (f : BM4Padded.fixed n u) (g : BM4Padded.fixed n v)
    (eq : digit (columns u) = digit (columns v)) : u = v := by
  have reject {x y : Mat} (a : BM4Padded.fixed n x) (b : BM4Padded.fixed n y)
      (e : digit (columns x) = digit (columns y)) (l : lt x y) : False := by
    have H := (agree (Nat.le_refl n) a b).mpr l
    unfold Earlier at H
    rw [e] at H
    exact incompatible H H
  rcases tri u v with L|E|L
  · exact False.elim (reject f g eq L)
  · exact E
  · exact False.elim (reject g f eq.symm L)

theorem extend (le : n ≤ m) (f : BM4Padded.fixed n w) :
    ∃ z, BM4Padded.fixed m z ∧ digit (columns z) = digit (columns w) ∧
      (generated m z ↔ generated n w) := by
  induction le with
  | refl => exact ⟨w,f,rfl,Iff.rfl⟩
  | step _ ih =>
    obtain ⟨a,F,E,G⟩ := ih
    exact ⟨_,fixedPad F,(digitsPad _).trans E,padIff.trans G⟩

theorem changeHeight (f : BM4Padded.fixed n u) (g : BM4Padded.fixed m v)
    (e : digit (columns u) = digit (columns v)) :
    generated n u ↔ generated m v := by
  obtain ⟨x,F,E,H⟩ := extend (Nat.le_max_left n m) f
  obtain ⟨y,G,Q,K⟩ := extend (Nat.le_max_right n m) g
  have q := unique F G (E.trans (e.trans Q.symm))
  rw [← H,← K,q]

-- The presentation with n+1 places per column includes
-- every seed height. Zero rows added above either matrix
-- do not participate in equality.
def rows (n : Nat) (w : Mat) :=
  BM4Padded.fixed n w ∧ ∃ m v, Reach m (seed m) v ∧
    digit (columns v) = digit (columns w)

theorem rowsIff : rows n w ↔ generated n w := by
  constructor
  · rintro ⟨F,m,v,R,E⟩
    have g := seedGen R
    exact (changeHeight (fixedWord g) F E).mp g
  · intro h
    exact ⟨fixedWord h,n+1,_,seedIff.mpr h,digitsPad w⟩

#print axioms seedIff
#print axioms padIff
#print axioms changeHeight
#print axioms rowsIff
end BM4Rows
