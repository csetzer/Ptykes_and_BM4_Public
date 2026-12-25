import BM4TowerStages
import BM4TowerSupport
import BM4TowerEmbedding

/- One uniform operation on predicates of supplied
   nullary names. Neither the operation nor its input
   mentions slot paths, the traversal, accessibility
   or a fixed-point equation for the result.
   Each symbol is represented by its closed body.
   A finite list presents a set by membership. -/
namespace BM4Tower
open BM4Relabel
variable {A I : Type}

abbrev Supply (A I : Type) := Nat → Node A I → Prop
abbrev Presentation (A I : Type) := Supply A I → Node A I → Prop

def assign (B : Supply A I) (i : Nat) (bs : List (Node A I)) : Supply A I :=
  fun j b => if j = i then b ∈ bs else B j b

inductive Collapse (L : Node A I → Node A I → Prop) (i : Nat)
    (F : Presentation A I) (B : Supply A I) : Node A I → Prop where
  | head {x} (bs : List (Node A I))
      (record : F (assign B i bs) x)
      (body : ∀ b ∈ bs, Collapse L i F B b)
      (guard : ∀ b ∈ bs, L b x) : Collapse L i F B x

def iterate (L : Node A I → Node A I → Prop) (F : Presentation A I) :
    Nat → Nat → Presentation A I
  | 0, _ => F
  | n+1, i => Collapse L i (iterate L F n (i+1))

-- An old name carries all of its lower parameters.
-- This condition is vacuous at the closed end.
def Coherent (d i : Nat) (B : Supply A I) :=
  ∀ k y, k < i → B k y → ∀ j b, j < k → Uses d y j b → B j b

variable (d : Nat) (P : Node A I → Prop) (L : Node A I → Node A I → Prop)
    (i : Nat) (F : Presentation A I)
    (law : ∀ B, Coherent d (i+1) B → ∀ x, F B x ↔ Field d P L B (i+1) x)

theorem extend (B : Supply A I) (H : Coherent d i B)
    (bs : List (Node A I)) (h : ∀ b ∈ bs, Field d P L B i b) :
    Coherent d (i+1) (assign B i bs) := by
  intro k y l v j b m e
  have a := Nat.le_of_lt_succ l
  rw [assign,ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le m a))]
  rcases Nat.eq_or_lt_of_le a with rfl|g
  · rw [assign,ite_eq_left rfl] at v
    exact (h y v).2 j b m e
  · rw [assign,ite_eq_right (Nat.ne_of_lt g)] at v
    exact H k y g v j b m e

include law in
theorem readRecord (B : Supply A I) (x : Node A I)
    (bs : List (Node A I)) (H : Coherent d (i+1) (assign B i bs)) :
    F (assign B i bs) x ↔
      Accept d P L (i+1) x ∧
      (∀ j b, j < i → Uses d x j b → B j b) ∧
      ∀ b, Uses d x i b → b ∈ bs := by
  rw [law _ H,Field]
  apply and_congr_right
  intro _
  constructor
  · intro u
    constructor
    · intro j b l e
      simpa only [assign,ite_eq_right (Nat.ne_of_lt l)] using
        u j b (Nat.lt_succ_of_lt l) e
    · intro b e
      simpa [assign] using u i b (Nat.lt_succ_self _) e
  · rintro ⟨a,h⟩ j b l e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|lt
    · simpa [assign] using h b e
    · simpa only [assign,ite_eq_right (Nat.ne_of_lt lt)] using a j b lt e

include law in
theorem collapseEq (B : Supply A I) (H : Coherent d i B) (x : Node A I) :
    Collapse L i F B x ↔ Field d P L B i x := by
  constructor
  · intro t
    induction t with
    | @head x bs recd _ guard ih =>
      have k := (readRecord d P L i F law B x bs (extend d P L i B H bs ih)).mp recd
      refine ⟨(opening d P L i x).mpr ⟨k.1,?_⟩,k.2.1⟩
      intro b u
      have m := k.2.2 b u
      exact ⟨(ih b m).1,guard b m⟩
  · suffices ∀ n y, sizeOf y < n → Field d P L B i y → Collapse L i F B y from
      this _ x (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
    | succ n ih =>
      intro y l h
      apply Collapse.head (listing d i y)
      · have v : ∀ b ∈ listing d i y, Field d P L B i b :=
          fun b m => (present d P L B h ((listed d i y b).mp m)).1
        exact (readRecord d P L i F law B y _ (extend d P L i B H _ v)).mpr
          ⟨((opening d P L i y).mp h.1).1,h.2,fun b => (listed d i y b).mpr⟩
      · intro b m
        have u := (listed d i y b).mp m
        exact ih b (Nat.lt_of_lt_of_le (smaller d u) (Nat.le_of_lt_succ l))
          (present d P L B h u).1
      · intro b m
        exact (present d P L B h ((listed d i y b).mp m)).2

-- The uncollapsed head operation checks immediate
-- arguments only, each in its designated input.
def start : Presentation A I := fun B x =>
  P x ∧ ∀ j b, Edge d x j b → B j b

variable (r : A → A → Prop) (c : I → I → Prop) (U : Word A I → Prop)

abbrev initial := start d (input d U c (lt r c))

theorem initialEq (B : Supply A I) (H : Coherent d (d+1) B) (x : Node A I) :
    initial d r c U B x ↔ Field d (input d U c (lt r c)) (lt r c) B (d+1) x := by
  rw [Field,last]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h,?_⟩
    intro j b _ u
    cases u with
    | here v => exact e j b v
    | under v l w =>
      exact H _ _ (Nat.lt_succ_of_le (bound d (lt r c) U c h v)) (e _ _ v) j b l w
  · rintro ⟨h,u⟩
    exact ⟨h,fun j b e => u j b (Nat.lt_succ_of_le (bound d (lt r c) U c h e)) (.here e)⟩

theorem stages (n i : Nat) (a : i + n = d+1)
    (B : Supply A I) (H : Coherent d i B) (x : Node A I) :
    iterate (lt r c) (initial d r c U) n i B x ↔
      Field d (input d U c (lt r c)) (lt r c) B i x := by
  induction n generalizing i B x with
  | zero =>
    change i = d+1 at a
    subst i
    exact initialEq d r c U B H x
  | succ n ih =>
    rw [iterate]
    exact collapseEq d _ _ i _ (ih (i+1) (by omega)) B H x

def closed := iterate (lt r c) (initial d r c U) (d+1) 0 (fun _ _ => False)

theorem identification (x : Node A I) :
    closed d r c U x ↔ ok r c U d 0 x := by
  rw [closed,stages d r c U _ _ (Nat.zero_add _)
    _ (fun k _ l => False.elim (Nat.not_lt_zero k l))]
  exact ⟨And.left,fun h => ⟨h,fun j _ l => False.elim (Nat.not_lt_zero j l)⟩⟩

abbrev ClosedTerm := Subtype (closed d r c U)
def closedLt (x y : ClosedTerm d r c U) := lt r c x.val y.val

def insert (w : Subtype U) : ClosedTerm d r c U :=
  ⟨encode d w.val,(identification d r c U _).mpr (send r c U d w).property⟩

theorem insertion :
    Emb (insert d r c U) (order U r c) (closedLt d r c U) := by
  refine ⟨?_,fun {x y} => cmp r c d x.val y.val⟩
  intro x y h
  apply (embed r c U d).inj
  have e := congrArg Subtype.val h
  exact Subtype.ext e

open BM4BoundedRows BM4RowLex BM4PathEmbedding
variable (n : Nat)

abbrev Part (t : Nat) := ClosedTerm d lower (· < ·) (BM4BoundedRows.U n t)
abbrev before (t : Nat) := closedLt d lower (· < ·) (BM4BoundedRows.U n t)
def intoBlock (t : Nat) := insert d lower (· < ·) (BM4BoundedRows.U n t)

def intoSum : Row n → PSigma (Part d n) :=
  BM4TowerRows.map n (intoBlock d n)

theorem strictIteration :
    BM4Strict.Linear (Descent (n:=n)) ∧
    BM4Strict.Linear (PSigma.Lex (· < ·) (before d n)) ∧
    Emb (intoSum d n) Descent (PSigma.Lex (· < ·) (before d n)) := by
  apply BM4TowerRows.strict n (intoBlock d n) (before d n)
  · exact fun t => insertion d lower (· < ·) (BM4BoundedRows.U n t)
  · intro t
    exact BM4Strict.pull (f:=Subtype.val) ⟨fun _ _ e => Subtype.ext e,Iff.rfl⟩
      (linear (r:=lower) (c:=fun i j : Fin (t+1) => i < j)
        ⟨lowerIrrefl,lowerTrans,lowerTri⟩
        ⟨fun i => Nat.lt_irrefl i.val,fun {_ _ _} => Fin.lt_trans,BM4WordInput.finTri _⟩)

#print axioms collapseEq
#print axioms stages
#print axioms identification
#print axioms insert
#print axioms intoSum
#print axioms strictIteration
end BM4Tower
