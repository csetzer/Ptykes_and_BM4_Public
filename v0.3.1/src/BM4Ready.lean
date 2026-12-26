import Std

/- Accessibility from the order of ready terms.
   A term is ready when all its immediate components
   are accessible in the full order. The rank controls
   only the passage to a component. Strict predecessors
   themselves need not have smaller rank. -/
namespace BM4Ready
variable {X : Type}

-- The accessible part, with its inherited relation.
theorem part (r : X → X → Prop) :
    WellFounded (fun x y : {x : X // Acc r x} => r x.val y.val) := by
  constructor
  rintro ⟨x,h⟩
  induction h with
  | intro x _ ih =>
    constructor
    rintro ⟨y,_⟩ l
    exact ih y l

def Ready (r child : X → X → Prop) (x : X) :=
  ∀ a, child a x → Acc r a

variable {r : X → X → Prop} {child : X → X → Prop}

-- Rank induction applies both below a fixed term and
-- in the entire domain.
private theorem propagate (rank : X → Nat)
    (guard : ∀ {a x}, child a x → r a x ∧ rank a < rank x)
    (p : X → Prop) (down : ∀ {a x}, p x → r a x → p a)
    (step : ∀ x, p x → Ready r child x → Acc r x) :
    ∀ x, p x → Acc r x := by
  suffices ∀ n x, rank x < n → p x → Acc r x from
    fun x h => this _ x (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    intro x l h
    apply step x h
    intro a m
    have g := guard m
    exact ih a (Nat.lt_of_lt_of_le g.2 (Nat.le_of_lt_succ l)) (down h g.1)

theorem close (tr : ∀ {x y z}, r x y → r y z → r x z)
    (rank : X → Nat) (child : X → X → Prop)
    (guard : ∀ {a x}, child a x → r a x ∧ rank a < rank x)
    (wf : WellFounded (fun x y : {x : X // ∀ a, child a x → Acc r a} =>
      r x.val y.val)) : WellFounded r := by
  have ready (x : {x : X // Ready r child x}) : Acc r x.val := by
    induction x using wf.induction with
    | h x ih =>
      constructor
      exact propagate rank guard (fun y => r y x.val)
        (fun l k => tr k l) (fun y l h => ih ⟨y,h⟩ l)
  constructor
  intro x
  exact propagate rank guard (fun _ => True) (fun _ _ => trivial)
    (fun y _ h => ready ⟨y,h⟩) x trivial

#print axioms part
#print axioms close

end BM4Ready
