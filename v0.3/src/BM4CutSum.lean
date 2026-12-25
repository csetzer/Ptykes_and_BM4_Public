import Std

/- Paper 2, Theorem 1.2(c). A cover by initial sections
   gives the least admitting tag of each element. Use the
   corresponding local embedding in the dependent sum.
   The index is monotone by initiality. For reflection at
   unequal indices one also uses comparability in the source.
   No compatibility between different local embeddings or
   nesting of the sections is required.

   Both maps use bounded search. The abstract cover
   supplies a bound for each point. The local version
   accepts any hit as a bound and gives the same answer.
   BM4Diagonal supplies the matrix width as a bound. -/

namespace BM4CutSum
universe u v

-- Returns the first hit through n, or n if none exists.
def bounded (p : Nat → Prop) [DecidablePred p] : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := bounded p n
    if p i then i else n+1

theorem boundedSpec (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    bounded p n ≤ n ∧
    ∀ j, j ≤ n → p j → p (bounded p n) ∧ bounded p n ≤ j := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro j hj h
    have e := Nat.eq_zero_of_le_zero hj
    subst j
    exact ⟨h,Nat.le_refl _⟩
  | succ n ih =>
    by_cases ok : p (bounded p n)
    · rw [bounded,ite_eq_left ok]
      have le := Nat.le.step ih.1
      refine ⟨le,?_⟩
      intro j hj h
      rcases Nat.lt_or_eq_of_le hj with lower | rfl
      · exact ih.2 _ (Nat.le_of_lt_succ lower) h
      · exact ⟨ok,le⟩
    · rw [bounded,ite_eq_right ok]
      refine ⟨Nat.le_refl _,?_⟩
      intro j hj h
      rcases Nat.lt_or_eq_of_le hj with lower | rfl
      · exact False.elim (ok (ih.2 _ (Nat.le_of_lt_succ lower) h).1)
      · exact ⟨h,Nat.le_refl _⟩

theorem boundedLeast (p : Nat → Prop) [DecidablePred p] {t : Nat} (hit : p t) :
    p (bounded p t) ∧ ∀ i, p i → bounded p t ≤ i := by
  have b := boundedSpec p t
  refine ⟨(b.2 t (Nat.le_refl _) hit).1,?_⟩
  intro i hi
  rcases Nat.le_total i t with h | h
  · exact (b.2 i h hi).2
  · exact Nat.le_trans b.1 h

variable {A : Type u} {C : Nat → Type v} {r : A → A → Prop}
variable (U : Nat → A → Prop) (cover : ∀ x, {t // U t x})
variable (e : ∀ t, Subtype (U t) → C t)
variable (dec : ∀ t x, Decidable (U t x))

def index (x : A) :=
  @bounded (fun t => U t x) (fun t => dec t x) (cover x).val

theorem total (x : A) :
    U (index U cover dec x) x ∧ ∀ t, U t x → index U cover dec x ≤ t :=
  @boundedLeast (fun t => U t x) (fun t => dec t x) _ (cover x).property

theorem member (x : A) : U (index U cover dec x) x :=
  (total U cover dec x).1

theorem least {x : A} {t : Nat} (ht : U t x) : index U cover dec x ≤ t :=
  (total U cover dec x).2 t ht

theorem monotone (down : ∀ t x y, r x y → U t y → U t x)
    {x y : A} (h : r x y) : index U cover dec x ≤ index U cover dec y :=
  least U cover dec (down _ _ _ h (member U cover dec y))

def embed (x : A) : PSigma C :=
  ⟨index U cover dec x,e _ ⟨x,member U cover dec x⟩⟩

theorem tag (x : A) : (embed U cover e dec x).fst = index U cover dec x := rfl

theorem atIndex {x : A} {t : Nat} (h : index U cover dec x = t) :
    embed U cover e dec x = ⟨t,e t ⟨x,h ▸ member U cover dec x⟩⟩ := by
  subst t
  rfl

theorem injective (inj : ∀ t, Function.Injective (e t)) :
    Function.Injective (embed U cover e dec) := by
  intro x y h
  have eq : index U cover dec x = index U cover dec y := congrArg PSigma.fst h
  rw [atIndex U cover e dec eq] at h
  exact congrArg Subtype.val (inj _ (eq_of_heq (PSigma.mk.inj h).2))

variable (s : ∀ t, C t → C t → Prop)

theorem tagLe {a b : PSigma C} (h : PSigma.Lex (· < ·) s a b) :
    a.fst ≤ b.fst := by
  cases h with
  | left _ _ lt => exact Nat.le_of_lt lt
  | right => exact Nat.le_refl _

theorem sameTag {t : Nat} {a b : C t} :
    PSigma.Lex (· < ·) s ⟨t,a⟩ ⟨t,b⟩ ↔ s t a b := by
  constructor
  · intro h
    cases h with
    | left _ _ lt => exact False.elim (Nat.lt_irrefl _ lt)
    | right _ h => exact h
  · exact .right t

private theorem compareLeast
    (tri : ∀ x y, r x y ∨ x = y ∨ r y x)
    (down : ∀ t x y, r x y → U t y → U t x)
    (iso : ∀ t x y, s t (e t x) (e t y) ↔ r x.val y.val)
    {x y : A} {i j : Nat}
    (hi : U i x ∧ ∀ t, U t x → i ≤ t)
    (hj : U j y ∧ ∀ t, U t y → j ≤ t) :
    PSigma.Lex (· < ·) s ⟨i,e i ⟨x,hi.1⟩⟩ ⟨j,e j ⟨y,hj.1⟩⟩ ↔ r x y := by
  by_cases eq : i = j
  · subst j
    exact (sameTag s).trans (iso _ _ _)
  constructor
  · intro h
    have lt := Nat.lt_of_le_of_ne (tagLe s h) eq
    rcases tri x y with l | g | l
    · exact l
    · exact False.elim (Nat.not_le_of_lt lt (hj.2 _ (g ▸ hi.1)))
    · exact False.elim (Nat.not_le_of_lt lt (hj.2 _ (down _ _ _ l hi.1)))
  · intro h
    exact .left _ _ (Nat.lt_of_le_of_ne (hi.2 _ (down _ _ _ h hj.1)) eq)

theorem comparison
    (tri : ∀ x y, r x y ∨ x = y ∨ r y x)
    (down : ∀ t x y, r x y → U t y → U t x)
    (iso : ∀ t x y, s t (e t x) (e t y) ↔ r x.val y.val)
    (x y : A) :
    PSigma.Lex (· < ·) s (embed U cover e dec x) (embed U cover e dec y) ↔ r x y :=
  compareLeast U e s tri down iso
    ⟨member U cover dec x,fun _ h => least U cover dec h⟩
    ⟨member U cover dec y,fun _ h => least U cover dec h⟩

theorem indexEq (x : A) {t : Nat} (ht : U t x) :
    index U cover dec x = @bounded (fun i => U i x) (fun i => dec i x) t := by
  letI : DecidablePred (fun i => U i x) := fun i => dec i x
  have H := boundedLeast (fun i => U i x) ht
  exact Nat.le_antisymm (least U cover dec H.1) (H.2 _ (member U cover dec x))

def run (x : A) (t : Nat) (ht : U t x) :
    PSigma C :=
  letI : DecidablePred (fun i => U i x) := fun i => dec i x
  ⟨bounded (fun i => U i x) t,e _ ⟨x,(boundedLeast (fun i => U i x) ht).1⟩⟩

theorem runEq (x : A) (t : Nat) (ht : U t x) :
    run U e dec x t ht = embed U cover e dec x := by
  letI : DecidablePred (fun i => U i x) := fun i => dec i x
  exact (atIndex U cover e dec (indexEq U cover dec x ht)).symm

-- Different witnesses for the two endpoints are allowed.
-- In fact a single pair of witnesses suffices for reflection.
theorem runComparison
    (tri : ∀ x y, r x y ∨ x = y ∨ r y x)
    (down : ∀ t x y, r x y → U t y → U t x)
    (iso : ∀ t x y, s t (e t x) (e t y) ↔ r x.val y.val)
    {x y : A} {i j : Nat} (hx : U i x) (hy : U j y) :
    PSigma.Lex (· < ·) s (run U e dec x i hx) (run U e dec y j hy) ↔ r x y :=
  compareLeast U e s tri down iso
    (@boundedLeast (fun t => U t x) (fun t => dec t x) i hx)
    (@boundedLeast (fun t => U t y) (fun t => dec t y) j hy)

#print axioms runComparison
#print axioms index
#print axioms total
#print axioms injective
#print axioms comparison
#print axioms boundedLeast
#print axioms runEq
end BM4CutSum
