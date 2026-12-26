import BM4TableBase

/- A comparison at cutoff i reads the tables at slots
   j < i. At higher slots it compares the bodies directly.
   Replacing recursion at slot i by its own result leaves
   every comparison unchanged, regardless of admission or
   the order laws of the supplied tables. -/
namespace BM4Table
open BM4Tower BM4Tower.Node BM4Relabel

variable {A I : Type} (d : Nat) (ra : A → A → Ordering)
  (ci : I → I → Ordering) (i : Nat) (T : Tables A I)

mutual
def cmp : Node A I → Node A I → Ordering
  | atom a, atom b => ci a b
  | atom _, mark _ _ => .lt
  | atom _, word _ => .lt
  | mark _ _, atom _ => .gt
  | mark j x, mark k y =>
    (compare j k).then (if j < i then T j x y else cmp x y)
  | mark _ _, word _ => .lt
  | word _, atom _ => .gt
  | word _, mark _ _ => .gt
  | word u, word v => wordCmp u v

def wordCmp : Word A (Node A I) → Word A (Node A I) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (a,x) :: u, (b,y) :: v =>
    (ra a b).then <|
      (if d < i then T d x y else cmp x y).then (wordCmp u v)
end

-- It suffices to check the lookup at one slot, assuming
-- the recursive comparison already agrees on its bodies.
private theorem bySlot (k : Nat) (S : Tables A I)
    (h : ∀ j x y, cmp d ra ci k S x y = cmp d ra ci i T x y →
      (if j < k then S j x y else cmp d ra ci k S x y) =
      (if j < i then T j x y else cmp d ra ci i T x y))
    (x y : Node A I) : cmp d ra ci k S x y = cmp d ra ci i T x y := by
  induction x, y using cmp.induct
      (motive_2 := fun u v => wordCmp d ra ci k S u v = wordCmp d ra ci i T u v)
  case case5 j x l y ih =>
    rw [cmp,cmp,h j x y ih]
  case case9 _ _ ih => exact ih
  case case13 a x u b y v hx hu =>
    rw [wordCmp,wordCmp,h d x y hx,hu]
  all_goals rfl

theorem step (x y : Node A I) :
    cmp d ra ci (i+1) (put T i (cmp d ra ci i T)) x y = cmp d ra ci i T x y := by
  refine bySlot d ra ci i T _ _ ?_ x y
  intro j u v recEq
  rcases Nat.lt_trichotomy j i with h|rfl|h
  · rw [ite_eq_left (Nat.lt_succ_of_lt h),ite_eq_left h,put,ite_eq_right (Nat.ne_of_lt h)]
  · rw [ite_eq_left (Nat.lt_succ_self _),put,ite_eq_left rfl,ite_eq_right (Nat.lt_irrefl _)]
  · rw [ite_eq_right (Nat.not_lt_of_ge h),
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt h)),recEq]

theorem wordStep (u v : Word A (Node A I)) :
    wordCmp d ra ci (i+1) (put T i (cmp d ra ci i T)) u v = wordCmp d ra ci i T u v :=
  step d ra ci i T (word u) (word v)

theorem zero (S : Tables A I) (x y : Node A I) :
    cmp d ra ci 0 T x y = cmp d ra ci 0 S x y := by
  refine bySlot d ra ci 0 S 0 T ?_ x y
  intro j u v recEq
  rw [ite_eq_right (Nat.not_lt_zero j),ite_eq_right (Nat.not_lt_zero j),recEq]

theorem wordZero (S : Tables A I) (u v : Word A (Node A I)) :
    wordCmp d ra ci 0 T u v = wordCmp d ra ci 0 S u v :=
  zero d ra ci T S (word u) (word v)

#print axioms cmp
#print axioms step
#print axioms zero
end BM4Table
