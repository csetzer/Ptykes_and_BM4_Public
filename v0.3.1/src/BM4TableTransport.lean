import BM4TableRule
import BM4TableSupport
import BM4TableSeed

/- Admission is local to the supplied fragment.
   Recode the old names, preserving each requested check
   and the pair entries on the used names only. Derive
   the corresponding facts at the next slot. This proof
   is independent of the semantic accuracy theorem. -/
namespace BM4Table
open BM4Tower

variable {A I : Type} (d i : Nat)

structure Match (B D : Supply A I) (T S : Tables A I)
    (f : Nat → Node A I → Node A I) (x : Node A I) : Prop where
  check : ∀ j a, Front d i x j a → (D j (f j a) ↔ B j a)
  pair : ∀ j a b, Front d i x j a → Front d i x j b → S j (f j a) (f j b) = T j a b

variable {d i} {B D : Supply A I} {T S : Tables A I}
  {f : Nat → Node A I → Node A I} {x y : Node A I}

theorem Match.child (m : Match d i B D T S f x) (u : Uses d x i y) :
    Match d i B D T S f y :=
  ⟨fun j a h => m.check j a (through u h),
    fun j a b h k => m.pair j a b (through u h) (through u k)⟩

variable (ra : A → A → Ordering) (ci : I → I → Ordering)

theorem Match.bodyCmp (m : Match d i B D T S f x)
    {a b : Node A I} (u : Uses d x i a) (v : Uses d x i b) :
    cmp d ra ci i S (rename d i f a) (rename d i f b) = cmp d ra ci i T a b :=
  cmpRenameLocal d ra ci i T S f f a b
    (fun j p q h k => m.pair j p q (through u h) (through v k))

variable [DecidableEq (Node A I)]

theorem Match.guard (m : Match d i B D T S f x) (u : Uses d x i y) :
    joint d ra ci i S (rename d i f y) (rename d i f x) = joint d ra ci i T y x := by
  rw [jointEq,jointEq]
  exact cmpRenameLocal d ra ci i T S f f y x
    (fun j p q h k => m.pair j p q (through u h) k)

theorem Match.advance (m : Match d i B D T S f x) :
    Match d (i+1) (supplyAt d i B x) (supplyAt d i D (rename d i f x))
      (matrixAt d ra ci i T x) (matrixAt d ra ci i S (rename d i f x))
      (liftNames d i f) x := by
  have h {a} (u : Front d (i+1) x i a) :
      rename d i f a ∈ symbols d i (rename d i f x) :=
    (used _ _ _ _).mpr ((usesRename d i f x _).mpr ⟨a,u.uses,rfl⟩)
  constructor
  · intro j a u
    by_cases e : j = i
    · subst j
      simp only [supplyAt,assign,liftNames,ite_true]
      exact iff_of_true (h u) ((used _ _ _ _).mpr u.uses)
    · simp only [supplyAt,assign,liftNames,ite_eq_right e]
      exact m.check j a (u.lower (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.lt) e))
  · intro j a b u v
    by_cases e : j = i
    · subst j
      simp only [matrixAt,put,liftNames,ite_true]
      rw [fillOn (h u) (h v),fillOn ((used _ _ _ _).mpr u.uses) ((used _ _ _ _).mpr v.uses)]
      exact m.bodyCmp ra ci u.uses v.uses
    · simp only [matrixAt,put,liftNames,ite_eq_right e]
      have l := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.lt) e
      exact m.pair j a b (u.lower l) (v.lower l)

def Natural (d i : Nat) (F : Check A I) :=
  ∀ B D T S f x, Match d i B D T S f x →
    (F D S (rename d i f x) ↔ F B T x)

theorem naturalStep {F : Check A I} (H : Natural d (i+1) F) :
    Natural d i (Bracket d ra ci i F) := by
  intro B D T S f x
  suffices ∀ n y, sizeOf y < n → Match d i B D T S f y →
      (Bracket d ra ci i F D S (rename d i f y) ↔ Bracket d ra ci i F B T y) from
    this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    intro y l m
    have h := H _ _ _ _ _ _ (m.advance ra ci)
    rw [liftEq] at h
    have recBody (b) (u : Uses d y i b) :=
      ih b (Nat.lt_of_lt_of_le (smaller d u) (Nat.le_of_lt_succ l)) (m.child u)
    have origin (z) (a : z ∈ symbols d i (rename d i f y)) :=
      (usesRename d i f y z).mp ((used _ _ _ _).mp a)
    have dest (b) (u : Uses d y i b) :=
      (used d i (rename d i f y) (rename d i f b)).mpr
        ((usesRename d i f y _).mpr ⟨b,u,rfl⟩)
    constructor
    · rintro ⟨g,p,q⟩
      refine .intro ?_ (h.mp p) ?_
      · intro b a
        have u := (used _ _ _ _).mp a
        exact (recBody b u).mp (g _ (dest b u))
      · intro b a
        have u := (used _ _ _ _).mp a
        rw [← m.guard ra ci u]
        exact q _ (dest b u)
    · rintro ⟨g,p,q⟩
      refine .intro ?_ (h.mpr p) ?_
      · intro z a
        obtain ⟨b,u,rfl⟩ := origin z a
        exact (recBody b u).mpr (g _ ((used _ _ _ _).mpr u))
      · intro z a
        obtain ⟨b,u,rfl⟩ := origin z a
        rw [m.guard ra ci u]
        exact q _ ((used _ _ _ _).mpr u)

variable [DecidableEq A]

theorem naturalIter (d : Nat) (U : BM4Relabel.Word A I → Prop)
    (n i : Nat) (a : i + n = d+1) :
    Natural d i (iter d ra ci (seed d ci U) n i) := by
  induction n generalizing i with
  | zero =>
    change i = d+1 at a
    subst i
    exact fun B D T S f x m => seedRename d ci U B D T S f x m.check m.pair
  | succ n ih =>
    rw [iter]
    exact naturalStep ra ci (ih (i+1) (by omega))

#print axioms naturalIter
#print axioms Match.advance
#print axioms naturalStep
end BM4Table
