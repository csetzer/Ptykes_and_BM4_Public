import BM4TableRename

/- Changing names commutes with supplying the next slot.
   First track the exact image of the visible occurrences
   under any renaming. At cutoff i + 1 these occurrences
   in slot i are exactly the bodies opened at stage i.
   The formulas allow several names to have the same image. -/
namespace BM4Table
open BM4Tower BM4Tower.Node BM4Relabel

variable {A I : Type}

theorem Front.lower {d i : Nat} {x : Node A I} {j : Nat} {b : Node A I}
    (u : Front d (i+1) x j b) (h : j < i) : Front d i x j b := by
  induction u with
  | here e _ => exact .here e h
  | under e l _ ih => exact .under e (Nat.le_of_succ_le l) (ih h)

theorem through {d i : Nat} {x b : Node A I} {j : Nat} {a : Node A I}
    (u : Uses d x i b) (v : Front d i b j a) : Front d i x j a := by
  induction u with
  | here e => exact .under e (Nat.le_refl _) v
  | under e l _ ih => exact .under e (Nat.le_of_lt l) (ih v)

variable (d i : Nat) (f : Nat → Node A I → Node A I)

def liftNames := fun j => if j = i then rename d i f else f j

theorem edgeRename (x : Node A I) (j : Nat) (y : Node A I) :
    Edge d (rename d i f x) j y ↔ ∃ b, Edge d x j b ∧ y = renameBody d i f j b := by
  constructor
  · cases x with
    | atom => intro e; cases e
    | mark k b =>
      rw [renameMark]
      intro e
      cases e
      exact ⟨b,.mark _ _,rfl⟩
    | word w =>
      rw [renameWord]
      intro e
      cases e with
      | word m =>
        obtain ⟨⟨a,b⟩,h,k⟩ := List.mem_map.mp m
        exact ⟨b,.word h,(Prod.mk.inj k).2.symm⟩
  · rintro ⟨b,e,rfl⟩
    cases e with
    | mark => exact .mark _ _
    | @word w a b h =>
      rw [renameWord]
      exact .word (a:=a) (List.mem_map_of_mem h)

theorem frontRename (x : Node A I) (j : Nat) (y : Node A I) :
    Front d i (rename d i f x) j y ↔ ∃ b, Front d i x j b ∧ y = f j b := by
  constructor
  · intro u
    generalize h : rename d i f x = z at u
    induction u generalizing x with
    | here e l =>
      rw [← h] at e
      obtain ⟨b,k,q⟩ := (edgeRename d i f _ _ _).mp e
      rw [renameBody,ite_eq_left l] at q
      exact ⟨b,.here k l,q⟩
    | under e l _ ih =>
      rw [← h] at e
      obtain ⟨b,k,q⟩ := (edgeRename d i f _ _ _).mp e
      rw [renameBody,ite_eq_right (Nat.not_lt_of_ge l)] at q
      obtain ⟨a,u,p⟩ := ih b q.symm
      exact ⟨a,.under k l u,p⟩
  · rintro ⟨b,u,rfl⟩
    induction u with
    | here e l =>
      exact .here ((edgeRename d i f _ _ _).mpr ⟨_,e,by rw [renameBody,ite_eq_left l]⟩) l
    | under e l _ ih =>
      exact .under ((edgeRename d i f _ _ _).mpr
        ⟨_,e,by rw [renameBody,ite_eq_right (Nat.not_lt_of_ge l)]⟩) l ih

private theorem liftBody (j : Nat) (x : Node A I)
    (ih : rename d (i+1) (liftNames d i f) x = rename d i f x) :
    renameBody d (i+1) (liftNames d i f) j x = renameBody d i f j x := by
  unfold renameBody
  rcases Nat.lt_trichotomy j i with l|rfl|l
  · rw [ite_eq_left (Nat.lt_succ_of_lt l),ite_eq_left l,liftNames,ite_eq_right (Nat.ne_of_lt l)]
  · rw [ite_eq_left (Nat.lt_succ_self _),ite_eq_right (Nat.lt_irrefl _),liftNames,ite_eq_left rfl]
  · rw [ite_eq_right (Nat.not_lt_of_ge l),
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt l)),ih]

theorem liftEq (x : Node A I) :
    rename d (i+1) (liftNames d i f) x = rename d i f x := by
  induction x using rename.induct
      (motive_2 := fun v => renameWords d (i+1) (liftNames d i f) v = renameWords d i f v)
  case case1 => rfl
  case case2 j x ih => rw [renameMark,renameMark,liftBody d i f j x ih]
  case case3 _ ih => exact congrArg word ih
  case case4 => rfl
  case case5 a x u ih t =>
    have eq := liftBody d i f d x ih
    unfold renameBody at eq
    rw [renameWords,renameWords,eq,t]

theorem usesRename (x y : Node A I) :
    Uses d (rename d i f x) i y ↔ ∃ b, Uses d x i b ∧ y = rename d i f b := by
  rw [← Front.lastSlot,← liftEq d i f x,frontRename]
  refine exists_congr fun b => and_congr Front.lastSlot ?_
  rw [liftNames,ite_eq_left rfl]

#print axioms Front.lower
#print axioms through
#print axioms frontRename
#print axioms liftEq
#print axioms usesRename
end BM4Table
