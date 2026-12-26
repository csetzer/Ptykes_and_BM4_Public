import BM4Palette

/- Padded form of Paper II, Definition 2.1. The row index n
   is the last of n+1 rows. A pair stores the n lower entries
   and the last entry. An expansion never shifts this last
   entry, even if the cutting row is lower. Retaining all
   n+1 rows avoids changing types when zero rows are trimmed.
   We start at all first expansions of the next taller seed.
   BM4Rows.rowsIff identifies the resulting words with
   generated matrices of bounded height in this code. -/
namespace BM4Padded
open BM4Palette
abbrev Col := List Nat × Nat
abbrev Mat := List Col

def value (n : Nat) (w : Mat) (j i : Nat) :=
  let a := w[i]?.getD ([],0)
  if j = n then a.2 else a.1[j]?.getD 0

def minima (f : Nat → Nat) (b : Nat) : List Nat → List Nat
  | [] => []
  | i :: l => if f i < b then i :: minima f (f i) l else minima f b l

-- The input to row zero is all earlier columns nearest first.
def chain (n : Nat) (w : Mat) (i : Nat) : Nat → List Nat
  | 0 => (List.range i).reverse
  | j+1 => minima (value n w j) (value n w j i) (chain n w i j)

def cut (n : Nat) (w : Mat) (z : Nat) : Option (Nat × Nat) :=
  (List.range (n+1)).reverse.findSome? fun j =>
    (chain n w z (j+1)).head?.map fun p => (j,p)

def shift (n : Nat) (w : Mat) (z m p s u : Nat) (a : List Nat) :=
  a.mapIdx fun j b =>
    if j < m && (u == 0 || (chain n w (p+u) (j+1)).contains p)
    then b + s * (value n w j z - value n w j p)
    else b

def expand (n : Nat) (stem : Mat) (last : Col) (k : Nat) : Mat :=
  let w := stem ++ [last]
  match cut n w stem.length with
  | none => stem
  | some (m,p) =>
    stem.take p ++ (copies (stem.drop p) k (shift n w stem.length m p)).flatten

def diag (n t : Nat) : Mat := diagonal (List.replicate n) t

inductive Reach (n : Nat) (start : Mat) : Mat → Prop where
  | same : Reach n start start
  | step {stem : Mat} {last : Col} (k : Nat) : Reach n start (stem ++ [last]) →
      Reach n start (expand n stem last k)

def generated (n : Nat) (w : Mat) := ∃ t, Reach n (diag n t) w

theorem one (n : Nat) (stem : Mat) (last : Col) (k : Nat) :
    Step (stem ++ [last]) (expand n stem last k) := by
  unfold expand
  dsimp only
  split
  · exact .delete _ _
  · rename_i m p h
    have a := Step.copiesAt (stem.take p) (stem.drop p) last k
      (shift n (stem ++ [last]) stem.length m p)
    rw [List.take_append_drop] at a
    exact a

theorem trace {n : Nat} {u v : Mat} (h : Reach n u v) : History u v := by
  induction h with
  | same => exact .refl _
  | step k _ ih => exact .next ih (one _ _ _ _)

theorem palette {n t : Nat} {w : Mat} (h : Reach n (diag n t) w) :
    Bounded t w := fromDiagonal (trace h)

def fixed (n : Nat) (w : Mat) := ∀ z ∈ w, z.1.length = n

theorem fixedStep {n : Nat} {stem : Mat} {last : Col} (k : Nat)
    (h : fixed n (stem ++ [last])) : fixed n (expand n stem last k) := by
  intro z hz
  unfold expand at hz
  dsimp only at hz
  split at hz
  · exact h z (List.mem_append_left _ hz)
  · rename_i m p hc
    rcases List.mem_append.mp hz with l|l
    · exact h z (List.mem_append_left _ (List.mem_of_mem_take l))
    obtain ⟨b,H,M⟩ := List.mem_flatten.mp l
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp H
    obtain ⟨i,hi,rfl⟩ := BM4ConstructiveList.member M
    simp only [shift, List.length_mapIdx]
    exact h _ (List.mem_append_left _ (List.mem_of_mem_drop (List.getElem_mem hi)))

theorem fixedDiag (n t : Nat) : fixed n (diag n t) := by
  intro z h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact List.length_replicate

theorem fixedWord {n : Nat} {w : Mat} (h : generated n w) : fixed n w := by
  obtain ⟨t,a⟩ := h
  induction a with
  | same => exact fixedDiag _ _
  | step _ _ ih => exact fixedStep _ ih

-- The two expansion examples in Paper II and a deletion.
example : expand 3 [([0,0,0],0)] ([1,1,1],1) 2 =
    [([0,0,0],0),([1,1,1],0),([2,2,2],0)] := by decide
example : expand 2 [([0,0],0),([1,1],1)] ([2,2],2) 1 =
    [([0,0],0),([1,1],1),([2,2],1)] := by decide
example : expand 2 [] ([0,0],0) 7 = [] := by decide

#print axioms trace
#print axioms palette
#print axioms fixedWord
end BM4Padded
