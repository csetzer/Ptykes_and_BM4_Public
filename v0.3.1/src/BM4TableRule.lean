import BM4TableAgreement
import BM4TableUnion
import BM4TableNames

/- A restricted check of Paper I, Definition 3.6.
   Empty placements have no fresh lower arguments.
   Each slot is supplied once with the accepted symbols
   and with their pair table on that finite fragment.
   Opening a body uses the joint support with the head,
   which may be larger than the head's own support. -/
namespace BM4Table
open BM4Tower BM4Relabel BM4JointTable

variable {A I : Type} [DecidableEq (Node A I)] (d : Nat)
    (ra : A → A → Ordering) (ci : I → I → Ordering)

def symbols (i : Nat) (x : Node A I) := distinct (listing d i x)

theorem used (i : Nat) (x b : Node A I) :
    b ∈ symbols d i x ↔ Uses d x i b :=
  distinctMem.trans (listed d i x b)

def supplyAt (i : Nat) (B : Supply A I) (x : Node A I) :=
  assign B i (symbols d i x)

def matrixAt (i : Nat) (T : Tables A I) (x : Node A I) :=
  put T i (fill (symbols d i x) (cmp d ra ci i T))

abbrev Check (A I : Type) := Supply A I → Tables A I → Node A I → Prop

inductive Bracket (i : Nat) (F : Check A I)
    (B : Supply A I) (T : Tables A I) : Node A I → Prop where
  | intro {x}
      (bodies : ∀ b ∈ symbols d i x, Bracket i F B T b)
      (record : F (supplyAt d i B x) (matrixAt d ra ci i T x) x)
      (opens : ∀ b ∈ symbols d i x, joint d ra ci i T b x = .lt) :
      Bracket i F B T x

def iter (F : Check A I) : Nat → Nat → Check A I
  | 0, _ => F
  | n+1, i => Bracket d ra ci i (iter F n (i+1))

variable {ra ci} {r : A → A → Prop} {c : I → I → Prop}
    (R : Correct r ra) (C : Correct c ci)
    {i : Nat} {B : Supply A I} {T : Tables A I}

include R C in
theorem update (H : Agrees (BM4Tower.lt r c) i B T) (x : Node A I)
    (k : ∀ b ∈ symbols d i x, Covers d i B b) :
    Agrees (BM4Tower.lt r c) (i+1) (supplyAt d i B x) (matrixAt d ra ci i T x) := by
  intro j l a b u v
  unfold supplyAt assign at u v
  unfold matrixAt put
  by_cases e : j = i
  · subst j
    simp only [ite_true] at u v ⊢
    have p := accurate d R C H (k a u) (k b v)
    unfold Accurate
    rw [fillOn u v]
    exact p
  · rw [ite_eq_right e] at u v ⊢
    exact H j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l) e) a b u v

variable (U : Word A I → Prop)

abbrev Real (i : Nat) (B : Supply A I) :=
  Field d (input d U c (BM4Tower.lt r c)) (BM4Tower.lt r c) B i

-- Agreement for guarded candidates does not presume
-- acceptance of the parent. Checking its old names
-- suffices, even for overlapping body supports.
include R C in
theorem openIff {x y : Node A I} (H : Agrees (BM4Tower.lt r c) i B T)
    (X : Covers d i B x) (Y : Covers d i B y) :
    joint d ra ci i T x y = .lt ↔ BM4Tower.lt r c x y := by
  rw [jointEq]
  exact (accurate d R C H X Y).1

variable {F : Check A I}
    (law : ∀ D S, Coherent d (i+1) D →
      Agrees (BM4Tower.lt r c) (i+1) D S → ∀ x, F D S x ↔
      Real (r:=r) (c:=c) d U (i+1) D x)

include law R C in
theorem bracketEq (K : Coherent d i B) (H : Agrees (BM4Tower.lt r c) i B T)
    (x : Node A I) :
    Bracket d ra ci i F B T x ↔ Real (r:=r) (c:=c) d U i B x := by
  let P := input d U c (BM4Tower.lt r c)
  let L := BM4Tower.lt r c
  have recd (y : Node A I) (k : ∀ b ∈ symbols d i y, Field d P L B i b) :
      F (supplyAt d i B y) (matrixAt d ra ci i T y) y ↔
        Accept d P L (i+1) y ∧ Covers d i B y := by
    rw [law (supplyAt d i B y) _ (extend d P L i B K _ k)
      (update d R C H y (fun b m => (k b m).2))]
    refine and_congr Iff.rfl ?_
    constructor
    · intro h j b l u
      simpa only [supplyAt,assign,ite_eq_right (Nat.ne_of_lt l)] using
        h j b (Nat.lt_succ_of_lt l) u
    · intro h j b l u
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
      · simpa [supplyAt,assign] using (used d j y b).mpr u
      · simpa only [supplyAt,assign,ite_eq_right (Nat.ne_of_lt lt)] using h j b lt u
  constructor
  · intro h
    induction h with
    | @intro y _ f g ih =>
      have a := (recd y ih).mp f
      refine ⟨(opening d P L i y).mpr ⟨a.1,?_⟩,a.2⟩
      intro b u
      have m := (used d i y b).mpr u
      exact ⟨(ih b m).1,(openIff d R C H (ih b m).2 a.2).mp (g b m)⟩
  · intro h
    suffices ∀ n y, sizeOf y < n → Field d P L B i y → Bracket d ra ci i F B T y from
      this _ x (Nat.lt_succ_self _) h
    intro n
    induction n with
    | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
    | succ n ih =>
      intro y l a
      have p (b) (m : b ∈ symbols d i y) :=
        present d P L B a ((used d i y b).mp m)
      refine .intro ?_ ((recd y (fun b m => (p b m).1)).mpr
        ⟨((opening d P L i y).mp a.1).1,a.2⟩) ?_
      · intro b m
        exact ih b (Nat.lt_of_lt_of_le (smaller d ((used d i y b).mp m))
          (Nat.le_of_lt_succ l)) (p b m).1
      · intro b m
        exact (openIff d R C H (p b m).1.2 a.2).mpr (p b m).2

#print axioms update
#print axioms bracketEq
end BM4Table
