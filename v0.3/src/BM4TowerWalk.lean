import BM4TowerGuard

/- Simultaneous checking using one bound per slot.
   Only positions 0 through d are needed on valid heads.
   No accessibility or linearity hypothesis is used. -/
namespace BM4Tower
variable {A I : Type} (d : Nat) (P : Node A I → Prop)
    (L : Node A I → Node A I → Prop)

abbrev Bounds (A I : Type) := Nat → Node A I

def reset (f : Bounds A I) (i : Nat) (x : Node A I) : Bounds A I :=
  fun j => if i ≤ j then x else f j

-- f gives the active bounds after entering the head.
inductive Walk : Bounds A I → Node A I → Prop where
  | intro {f x} (head : P x)
      (check : ∀ j b, Edge d x j b → L b (f j))
      (visit : ∀ j b, Edge d x j b → Walk (reset f j b) b) :
      Walk f x

-- Include the obligations on the still free names of x.
def Obligations (f : Bounds A I) (x : Node A I) :=
  P x ∧ ∀ j b, Uses d x j b → Accept d P L j b ∧ L b (f j)

theorem localBound {f : Bounds A I} {x : Node A I} {i}
    (h : Obligations d P L (reset f i x) x) : Accept d P L i x := by
  refine (unfoldAt d P L i x).mpr ⟨h.1,?_⟩
  intro j b l u
  simpa only [reset,ite_eq_left l] using h.2 j b u

theorem collect {f : Bounds A I} {x : Node A I}
    (h : Walk d P L f x) : Obligations d P L f x := by
  induction h with
  | intro p check _ ih =>
    refine ⟨p,?_⟩
    intro j b u
    cases u with
    | here e => exact ⟨localBound d P L (ih _ _ e),check _ _ e⟩
    | under e l v =>
      simpa only [reset,ite_eq_right (Nat.not_le_of_lt l)] using (ih _ _ e).2 _ _ v

theorem descend {f : Bounds A I} {x : Node A I} {i y}
    (h : Obligations d P L f x) (e : Edge d x i y) :
    Obligations d P L (reset f i y) y := by
  have a := (unfoldAt d P L i y).mp (h.2 i y (.here e)).1
  refine ⟨a.1,?_⟩
  intro j b u
  by_cases l : i ≤ j
  · simpa only [reset,ite_eq_left l] using a.2 j b l u
  · simpa only [reset,ite_eq_right l] using h.2 _ _ (.under e (Nat.lt_of_not_ge l) u)

theorem traverse {f : Bounds A I} {x : Node A I}
    (h : Obligations d P L f x) : Walk d P L f x := by
  suffices ∀ n y, sizeOf y < n → ∀ g, Obligations d P L g y → Walk d P L g y from
    this _ x (Nat.lt_succ_self _) f h
  intro n
  induction n with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    intro y l g a
    refine .intro a.1 (fun j b e => (a.2 j b (.here e)).2) ?_
    intro j b e
    exact ih b (Nat.lt_of_lt_of_le (edgeSize d e) (Nat.le_of_lt_succ l)) _
      (descend d P L a e)

theorem onePass (x : Node A I) :
    Accept d P L 0 x ↔ Walk d P L (fun _ => x) x := by
  rw [unfoldAt]
  exact ⟨fun h => traverse d P L ⟨h.1,fun j b => h.2 j b (Nat.zero_le j)⟩,
    fun w => ⟨(collect d P L w).1,fun j b _ => (collect d P L w).2 j b⟩⟩

#print axioms onePass
end BM4Tower
