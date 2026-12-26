import BM4Relabel

/- A word has a list of lower letters and one position
   per occurrence of an upper letter. One table covers
   all positions of both words, including repetitions.
   Comparison reads only mixed entries at equal indices.
   Its three answers agree with the strict word order,
   equality and reverse strict order on a realised table.
   No well-ordering hypothesis enters this calculation. -/
namespace BM4JointTable
open BM4Relabel

variable {A X Y : Type}

abbrev Positions (u : Word A X) (v : Word A Y) :=
  Fin u.length ⊕ Fin v.length

abbrev Joint (u : Word A X) (v : Word A Y) :=
  Positions u v → Positions u v → Ordering

def slot (u v : Word A X) : Positions u v → X
  | .inl i => (u.get i).2
  | .inr j => (v.get j).2

def table (cmp : X → X → Ordering) (u v : Word A X) : Joint u v :=
  fun i j => cmp (slot u v i) (slot u v j)

private def tail {a : A × X} {b : A × Y} {u : Word A X} {v : Word A Y}
    (joint : Joint (a :: u) (b :: v)) : Joint u v :=
  fun i j => joint (Sum.map Fin.succ Fin.succ i) (Sum.map Fin.succ Fin.succ j)

def compareWords (ra : A → A → Ordering) :
    (u : Word A X) → (v : Word A Y) → Joint u v → Ordering
  | [], [], _ => .eq
  | [], _ :: _, _ => .lt
  | _ :: _, [], _ => .gt
  | a :: u, b :: v, joint =>
    (ra a.1 b.1).then <|
      (joint (.inl 0) (.inr 0)).then (compareWords ra u v (tail joint))

def Correct (r : X → X → Prop) (cmp : X → X → Ordering) :=
  ∀ x y, (cmp x y = .lt ↔ r x y) ∧ (cmp x y = .eq ↔ x = y) ∧
    (cmp x y = .gt ↔ r y x)

private theorem consLex {T : Type} {r : T → T → Prop} {x y : T} {u v : List T} :
    List.Lex r (x :: u) (y :: v) ↔ r x y ∨ x = y ∧ List.Lex r u v := by
  constructor
  · intro h
    cases h with
    | rel h => exact .inl h
    | cons h => exact .inr ⟨rfl,h⟩
  · rintro (h|⟨rfl,h⟩)
    · exact .rel h
    · exact .cons h

variable {r : A → A → Prop} {s : X → X → Prop}
  {ra : A → A → Ordering} {cmp : X → X → Ordering}

private theorem letter (R : Correct r ra) (S : Correct s cmp) :
    Correct (Prod.Lex r s) (fun p q => (ra p.1 q.1).then (cmp p.2 q.2)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩
  obtain ⟨l,e,g⟩ := R a b
  obtain ⟨l',e',g'⟩ := S x y
  simp only [Ordering.then_eq_lt,Ordering.then_eq_eq,Ordering.then_eq_gt,
    Prod.lex_def,Prod.mk.injEq,l,e,g,l',e',g',true_and]
  exact or_congr Iff.rfl (and_congr eq_comm Iff.rfl)

private theorem tail_table (cmp : X → X → Ordering) (u v : Word A X) (a b : A × X) :
    tail (table cmp (a :: u) (b :: v)) = table cmp u v := by
  funext i j
  cases i <;> cases j <;> rfl

theorem correct (R : Correct r ra) (S : Correct s cmp) :
    Correct (Less r s) (fun u v => compareWords ra u v (table cmp u v)) := by
  intro u v
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨⟨nofun,nofun⟩,⟨fun _ => rfl,fun _ => rfl⟩,⟨nofun,nofun⟩⟩
    | cons _ _ => exact ⟨⟨fun _ => .nil,fun _ => rfl⟩,⟨nofun,nofun⟩,⟨nofun,nofun⟩⟩
  | cons a u ih =>
    cases v with
    | nil => exact ⟨⟨nofun,nofun⟩,⟨nofun,nofun⟩,⟨fun _ => .nil,fun _ => rfl⟩⟩
    | cons b v =>
      obtain ⟨l,e,g⟩ := letter R S a b
      obtain ⟨l',e',g'⟩ := ih v
      have head : table cmp (a :: u) (b :: v) (.inl 0) (.inr 0) = cmp a.2 b.2 := rfl
      simp only [Less,compareWords,tail_table,head,← Ordering.then_assoc]
      simp only [Less] at l' e' g'
      simp only [consLex,List.cons.injEq,Ordering.then_eq_lt,Ordering.then_eq_eq,
        Ordering.then_eq_gt,l',e',g',l,e,g,true_and]
      exact or_congr Iff.rfl (and_congr eq_comm Iff.rfl)

-- Entries outside the aligned mixed positions can be
-- changed arbitrarily. Even an aligned pair is unnecessary
-- if the comparison of its lower letters already decides.
theorem ext {u : Word A X} {v : Word A Y} {J K : Joint u v}
    (h : ∀ i j, i.val = j.val → ra (u.get i).1 (v.get j).1 = .eq →
      J (.inl i) (.inr j) = K (.inl i) (.inr j)) :
    compareWords ra u v J = compareWords ra u v K := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [compareWords,compareWords]
      cases e : ra a.1 b.1 with
      | lt | gt => rfl
      | eq =>
        have q := h 0 0 rfl e
        rw [q,ih (v:=v) (J:=tail J) (K:=tail K)]
        exact fun i j l c => h i.succ j.succ (congrArg Nat.succ l) c

variable {Z : Type}

-- The two words may use distinct alphabets. For mixed
-- comparisons it suffices to interpret both in one order.
theorem relabel (ra : A → A → Ordering) (d : Z → Z → Ordering)
    (f : X → Z) (g : Y → Z) {u : Word A X} {v : Word A Y} {J : Joint u v}
    (h : ∀ i j, i.val = j.val → ra (u.get i).1 (v.get j).1 = .eq →
      J (.inl i) (.inr j) = d (f (u.get i).2) (g (v.get j).2)) :
    compareWords ra u v J = compareWords ra (change f u) (change g v)
      (table d (change f u) (change g v)) := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [show change f (a :: u) = (a.1,f a.2) :: change f u from rfl,
        show change g (b :: v) = (b.1,g b.2) :: change g v from rfl]
      simp only [compareWords,tail_table]
      cases e : ra a.1 b.1 with
      | lt | gt => rfl
      | eq =>
        have q := h 0 0 rfl e
        rw [q,ih (v:=v) (J:=tail J)]
        · rfl
        · exact fun i j l c => h i.succ j.succ (congrArg Nat.succ l) c

theorem realised {t : Z → Z → Prop} {d : Z → Z → Ordering}
    (R : Correct r ra) (D : Correct t d)
    (f : X → Z) (g : Y → Z) {u : Word A X} {v : Word A Y} {J : Joint u v}
    (h : ∀ i j, i.val = j.val → ra (u.get i).1 (v.get j).1 = .eq →
      J (.inl i) (.inr j) = d (f (u.get i).2) (g (v.get j).2)) :
    (compareWords ra u v J = .lt ↔ Less r t (change f u) (change g v)) ∧
    (compareWords ra u v J = .eq ↔ change f u = change g v) ∧
    (compareWords ra u v J = .gt ↔ Less r t (change g v) (change f u)) := by
  rw [relabel ra d f g h]
  exact correct R D _ _

#print axioms correct
#print axioms ext
#print axioms relabel
#print axioms realised
end BM4JointTable
