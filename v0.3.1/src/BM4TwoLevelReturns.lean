import BM4Wrapper

/- Codex and Anton Setzer. OpenAI grant-supported work.
   Check first returns in the level-two frame example. -/
namespace BM4TwoLevelReturns
open BM4CutWitness BM4Scan BM4Rise

/-- Choose the colour of the rise from level one to level two.
    Each of its two level-one returns encloses a level-zero leaf.
    Its other two children return directly to level zero. -/
def word (colour : Nat) : Word :=
  [(0,0,0),(1,1,1),(2,2,colour),
    (3,1,0),(4,0,0),(3,1,0),(4,0,0),(3,0,0),(3,0,0)]

theorem strict (t : Nat) (h : t ≤ 2) : accepted (word t) true = true := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

theorem ordinary (t : Nat) (h : t ≤ 2) : accepted (word t) false = true := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 16384 in
theorem firstReturns (t : Nat) (h : t ≤ 2) :
    (returns (level (word t)) 0 (children (word t) 0)).map Prod.fst =
      [4,6,7,8] ∧
    (returns (level (word t)) 1 (children (word t) 1)).map Prod.fst =
      [3,5] := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

theorem repeated (t : Nat) :
    read (word t) 3 false false = read (word t) 5 false false ∧
    read (word t) 7 false false = read (word t) 8 false false := by
  exact ⟨rfl,rfl⟩

def wordThree (t : Nat) : Word :=
  [(0,0,0),(1,1,1),(2,2,2),(3,3,t),
    (4,2,0),(5,1,0),(6,0,0),(4,2,0),(5,1,0),(6,0,0),
    (4,1,0),(5,0,0),(4,0,0),(4,0,0)]

set_option maxRecDepth 16384 in
theorem thirdRise (t : Nat) (h : t ≤ 3) :
    accepted (wordThree t) true = true ∧
    accepted (wordThree t) false = true ∧
    (returns (level (wordThree t)) 0 (children (wordThree t) 0)).map Prod.fst =
      [6,9,11,12,13] ∧
    (returns (level (wordThree t)) 1 (children (wordThree t) 1)).map Prod.fst =
      [5,8,10] ∧
    (returns (level (wordThree t)) 2 (children (wordThree t) 2)).map Prod.fst =
      [4,7] := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms thirdRise
#print axioms strict
#print axioms ordinary
#print axioms firstReturns
#print axioms repeated
end BM4TwoLevelReturns
