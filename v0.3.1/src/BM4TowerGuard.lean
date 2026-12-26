import BM4TowerBase

/- The nullary part of Paper II's iterated collapse.
   A slot j is still a parameter while higher slots are
   opened. Its occurrences include those inside those
   higher bodies. Opening j compares against the head
   being tested at j, keeping all its brackets closed. -/
namespace BM4Tower
open BM4Relabel

variable {A I : Type} (d : Nat)

inductive Edge : Node A I → Nat → Node A I → Prop where
  | mark (j b) : Edge (.mark j b) j b
  | word {w a b} (m : (a,b) ∈ w) : Edge (.word w) d b

inductive Uses : Node A I → Nat → Node A I → Prop where
  | here {x j b} (e : Edge d x j b) : Uses x j b
  | under {x k y j b} (e : Edge d x k y) (h : j < k)
      (u : Uses y j b) : Uses x j b

theorem edgeSize {x b : Node A I} {j} (e : Edge d x j b) :
    sizeOf b < sizeOf x := by
  cases e with
  | mark j b => simp +arith
  | @word w a b m =>
    have s := List.sizeOf_lt_of_mem m
    simp at s ⊢
    omega

theorem smaller {x b : Node A I} {j} (u : Uses d x j b) :
    sizeOf b < sizeOf x := by
  induction u with
  | here e => exact edgeSize d e
  | under e _ _ ih => exact Nat.lt_trans ih (edgeSize d e)

variable (P : Node A I → Prop) (L : Node A I → Node A I → Prop)

-- P checks the input head and L compares raw candidates.
-- The cutoff i is the first slot not yet a parameter.
inductive Accept : Nat → Node A I → Prop where
  | intro {i x} (head : P x)
      (body : ∀ j b, i ≤ j → Uses d x j b → Accept j b)
      (guard : ∀ j b, i ≤ j → Uses d x j b → L b x) :
      Accept i x

theorem unfoldAt (i : Nat) (x : Node A I) :
    Accept d P L i x ↔ P x ∧
      ∀ j b, i ≤ j → Uses d x j b → Accept d P L j b ∧ L b x :=
  ⟨fun a => by cases a with | intro h u g => exact ⟨h,fun j b l e => ⟨u j b l e,g j b l e⟩⟩,
    fun h => .intro h.1 (fun j b l e => (h.2 j b l e).1) (fun j b l e => (h.2 j b l e).2)⟩

-- Exactly one collapse step, including its support test.
theorem opening (i : Nat) (x : Node A I) :
    Accept d P L i x ↔ Accept d P L (i+1) x ∧
      ∀ b, Uses d x i b → Accept d P L i b ∧ L b x := by
  rw [unfoldAt,unfoldAt d P L (i+1)]
  constructor
  · exact fun h => ⟨⟨h.1,fun j b l => h.2 j b (Nat.le_of_succ_le l)⟩,
      fun b => h.2 i b (Nat.le_refl _)⟩
  · rintro ⟨⟨h,g⟩,f⟩
    refine ⟨h,?_⟩
    intro j b l
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · exact f b
    · exact g j b lt

-- Head checks are local. Nothing here assumes soundness
-- of the input language, or even linearity of L.
def input (U : Word A I → Prop) (c : I → I → Prop) (L : Node A I → Node A I → Prop) :
    Node A I → Prop
  | .atom _ => True
  | .mark j _ => j < d
  | .word w => image U c L w

theorem bound (U : Word A I → Prop) (c : I → I → Prop) {x b : Node A I} {j}
    (h : input d U c L x) (e : Edge d x j b) : j ≤ d := by
  cases e with
  | mark => exact Nat.le_of_lt h
  | word => exact Nat.le_refl _

theorem last (U : Word A I → Prop) (c : I → I → Prop) (x : Node A I) :
    Accept d (input d U c L) L (d+1) x ↔ input d U c L x := by
  rw [unfoldAt]
  refine ⟨And.left, fun h => ⟨h,?_⟩⟩
  intro j b le u
  cases u with
  | here e => exact False.elim (Nat.not_lt_of_le (bound d L U c h e) le)
  | under e l _ => exact False.elim (Nat.not_lt_of_le (bound d L U c h e) (Nat.lt_trans le l))

#print axioms smaller
#print axioms opening
#print axioms last
end BM4Tower
