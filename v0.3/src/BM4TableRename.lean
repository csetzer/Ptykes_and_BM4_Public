import BM4TableLocal

/- Rename the names in each supplied slot independently.
   The two trees being compared may even use different
   maps. Equality of the mixed entries on the original
   frontiers suffices. No injectivity, order laws or
   admission tests are needed for this result. -/
namespace BM4Table
open BM4Tower BM4Tower.Node BM4Relabel

variable {A I : Type} (d : Nat) (ra : A → A → Ordering)
  (ci : I → I → Ordering) (i : Nat) (T S : Tables A I)
  (f g : Nat → Node A I → Node A I)

mutual
def rename : Node A I → Node A I
  | atom a => atom a
  | mark j x => mark j (if j < i then f j x else rename x)
  | word u => word (renameWords u)

def renameWords : Word A (Node A I) → Word A (Node A I)
  | [] => []
  | (a,x) :: u => (a,if d < i then f d x else rename x) :: renameWords u
end

-- A supplied name is opaque. In particular its interior
-- does not get renamed a second time.
def renameBody (j : Nat) (x : Node A I) :=
  if j < i then f j x else rename d i f x

@[simp] theorem renameAtom (a : I) : rename d i f (atom a) = atom a := rfl

@[simp] theorem renameMark (j : Nat) (x : Node A I) :
    rename d i f (mark j x) = mark j (renameBody d i f j x) := rfl

theorem renameWordsEq (u : Word A (Node A I)) :
    renameWords d i f u = change (renameBody d i f d) u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨a,x⟩ := p
    rw [renameWords,ih]
    rfl

@[simp] theorem renameWord (u : Word A (Node A I)) :
    rename d i f (word u) = word (change (renameBody d i f d) u) :=
  congrArg word (renameWordsEq d i f u)

def pull : Tables A I := fun j a b => S j (f j a) (g j b)

private theorem pullSlot (j : Nat) (x y : Node A I)
    (ih : cmp d ra ci i S (rename d i f x) (rename d i g y) =
      cmp d ra ci i (pull S f g) x y) :
    (if j < i then S j (renameBody d i f j x) (renameBody d i g j y)
      else cmp d ra ci i S (renameBody d i f j x) (renameBody d i g j y)) =
    (if j < i then pull S f g j x y else cmp d ra ci i (pull S f g) x y) := by
  unfold renameBody
  split
  · rfl
  · exact ih

theorem cmpPull (x y : Node A I) :
    cmp d ra ci i S (rename d i f x) (rename d i g y) =
      cmp d ra ci i (pull S f g) x y := by
  induction x, y using cmp.induct
      (motive_2 := fun u v =>
        wordCmp d ra ci i S (renameWords d i f u) (renameWords d i g v) =
          wordCmp d ra ci i (pull S f g) u v)
  case case5 j x k y ih =>
    rw [renameMark,renameMark,cmp,cmp]
    rcases Nat.lt_trichotomy j k with l|rfl|l
    · rw [Nat.compare_eq_lt.mpr l]; rfl
    · rw [pullSlot d ra ci i S f g j x y ih]
    · rw [Nat.compare_eq_gt.mpr l]; rfl
  case case9 _ _ ih => exact ih
  case case13 a x u b y v ih tail =>
    rw [renameWords,renameWords,wordCmp,wordCmp,tail]
    have eq := pullSlot d ra ci i S f g d x y ih
    unfold renameBody at eq
    rw [eq]
  all_goals rfl

theorem cmpRenameLocal (x y : Node A I)
    (h : ∀ j a b, Front d i x j a → Front d i y j b →
      S j (f j a) (g j b) = T j a b) :
    cmp d ra ci i S (rename d i f x) (rename d i g y) = cmp d ra ci i T x y :=
  (cmpPull d ra ci i S f g x y).trans (cmpLocal d ra ci i (pull S f g) T x y h)

theorem cmpRename (x y : Node A I)
    (h : ∀ j, j < i → ∀ a b, S j (f j a) (f j b) = T j a b) :
    cmp d ra ci i S (rename d i f x) (rename d i f y) = cmp d ra ci i T x y :=
  cmpRenameLocal d ra ci i T S f f x y (fun j a b u _ => h j u.lt a b)

#print axioms cmpPull
#print axioms cmpRenameLocal
#print axioms cmpRename
end BM4Table
