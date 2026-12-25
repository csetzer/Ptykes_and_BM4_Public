import BM4TableResult

/-!
At slot i, the listing passes through edges above i and
stops at the first edge at or below i on each path. It
lists exactly the bodies reached at i. Thus counting one
for that edge and starting again in its body counts all
i-edges until a lower slot intervenes. The maximum of the
empty list is zero. Recursion uses only the syntax size.
-/
namespace BM4Table
open BM4Tower
variable {A I : Type}

private def peak : List Nat → Nat
  | [] => 0
  | a :: l => max a (peak l)

private theorem peakLe (l : List Nat) (n : Nat) :
    peak l ≤ n ↔ ∀ a ∈ l, a ≤ n := by
  induction l with
  | nil => simp [peak]
  | cons a l ih => simp [peak, Nat.max_le, ih]

def height (d i : Nat) (x : Node A I) : Nat :=
  peak ((listing d i x).attach.map fun b => height d i b.val + 1)
termination_by sizeOf x
decreasing_by exact smaller d ((listed d i x _).mp b.property)

variable {d i : Nat} {x b : Node A I}

theorem heightLe (n : Nat) :
    height d i x ≤ n ↔ ∀ b, Uses d x i b → height d i b < n := by
  rw [height, peakLe]
  constructor
  · intro h b u
    let b' : {y // y ∈ listing d i x} := ⟨b, (listed d i x b).mpr u⟩
    exact h _ (List.mem_map.mpr ⟨b', List.mem_attach _ _, rfl⟩)
  · intro h a m
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp m
    exact h b.val ((listed d i x b.val).mp b.property)

theorem shorter (u : Uses d x i b) : height d i b < height d i x :=
  (heightLe (d := d) (i := i) (x := x) _).mp (Nat.le_refl _) b u

theorem zeroHeight (h : ∀ b, ¬ Uses d x i b) : height d i x = 0 :=
  Nat.eq_zero_of_le_zero ((heightLe 0).mpr (fun b u => False.elim (h b u)))

#print axioms height
#print axioms heightLe
#print axioms shorter
#print axioms zeroHeight

end BM4Table
