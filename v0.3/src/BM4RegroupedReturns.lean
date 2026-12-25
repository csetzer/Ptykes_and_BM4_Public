import BM4Wrapper

/- Codex and Anton Setzer. OpenAI grant-supported work.
   A drop past two colour frames followed by a new-colour rise. -/
namespace BM4RegroupedReturns
open BM4CutWitness BM4Scan BM4Rise

def word : Word :=
  [(0,0,0),(1,1,1),(2,2,2),(3,3,0),(4,4,1),
    (5,3,0),(6,2,0),(7,1,0),(8,0,0),
    (5,3,0),(6,2,0),(7,1,0),(8,0,0),
    (5,2,0),(6,1,0),(7,0,0),
    (5,1,0),(6,0,0),(5,0,0),(5,0,0)]

set_option maxRecDepth 32768 in
theorem acceptedBoth : accepted word true = true ∧ accepted word false = true := by
  decide +kernel

def exits (b : Nat) : List Nat :=
  (returns (level word) b (children word b)).map Prod.fst

set_option maxRecDepth 32768 in
theorem returnOwners :
    exits 0 = [8,12,15,17,18,19] ∧ exits 1 = [7,11,14,16] ∧
    exits 2 = [6,10,13] ∧ exits 3 = [5,9] := by
  decide +kernel

theorem repeatedAfterRise :
    read word 5 false false = read word 9 false false ∧
    read word 18 false false = read word 19 false false := by
  exact ⟨rfl,rfl⟩

#print axioms acceptedBoth
#print axioms returnOwners
#print axioms repeatedAfterRise
end BM4RegroupedReturns
