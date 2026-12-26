import BM4TableCompare

/- The comparison at cutoff i consults only pairs
   from the two frontiers, in the same slot below i.
   No order law or admission is assumed. -/
namespace BM4Table
open BM4Tower BM4Tower.Node BM4Relabel
variable {A I : Type}

inductive Front (d i : Nat) : Node A I → Nat → Node A I → Prop where
  | here {x j b} (e : Edge d x j b) (hj : j < i) : Front d i x j b
  | under {x k y j b} (e : Edge d x k y) (hi : i ≤ k)
      (u : Front d i y j b) : Front d i x j b

namespace Front
variable {d i j : Nat} {x y b : Node A I}

theorem lt (h : Front d i x j b) : j < i := by
  induction h with
  | here _ l => exact l
  | under _ _ _ ih => exact ih

theorem uses (h : Front d i x j b) : Uses d x j b := by
  induction h with
  | here e _ => exact .here e
  | under e k u ih => exact .under e (Nat.lt_of_lt_of_le u.lt k) ih

-- At the slot just supplied, every immediate opening
-- is visible. Lower slots may be hidden by an old name.
theorem lastSlot : Front d (i+1) x i b ↔ Uses d x i b := by
  refine ⟨uses,?_⟩
  intro u
  induction u with
  | here e => exact .here e (Nat.lt_succ_self _)
  | under e l _ ih => exact .under e l ih

theorem cons {w : Word A (Node A I)} (a : A) (y : Node A I)
    (h : Front d i (.word w) j b) : Front d i (.word ((a,y)::w)) j b := by
  cases h with
  | here e l =>
    cases e with
    | word m => exact .here (.word (.tail _ m)) l
  | under e k u =>
    cases e with
    | word m => exact .under (.word (.tail _ m)) k u

end Front

variable (d : Nat) (ra : A → A → Ordering) (ci : I → I → Ordering)
    (i : Nat) (T S : Tables A I)

private def Agree (x y : Node A I) :=
  ∀ j u v, Front d i x j u → Front d i y j v → T j u v = S j u v

private theorem argument {x y u v : Node A I} {j : Nat}
    (e : Edge d x j u) (f : Edge d y j v)
    (ih : Agree d i T S u v → cmp d ra ci i T u v = cmp d ra ci i S u v)
    (h : Agree d i T S x y) :
    (if j < i then T j u v else cmp d ra ci i T u v) =
    (if j < i then S j u v else cmp d ra ci i S u v) := by
  split
  · exact h j u v (.here e ‹j < i›) (.here f ‹j < i›)
  · have l := Nat.le_of_not_lt ‹¬ j < i›
    exact ih fun k a b p q => h k a b (.under e l p) (.under f l q)

theorem cmpLocal (x y : Node A I)
    (h : ∀ j u v, Front d i x j u → Front d i y j v → T j u v = S j u v) :
    cmp d ra ci i T x y = cmp d ra ci i S x y := by
  refine cmp.induct
    (fun x y => Agree d i T S x y → cmp d ra ci i T x y = cmp d ra ci i S x y)
    (fun u v => Agree d i T S (.word u) (.word v) →
      wordCmp d ra ci i T u v = wordCmp d ra ci i S u v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x y h
  all_goals try intros; rfl
  · intro j u k v ih a
    rw [cmp,cmp]
    rcases Nat.lt_trichotomy j k with l|rfl|l
    · rw [Nat.compare_eq_lt.mpr l]; rfl
    · rw [argument d ra ci i T S (.mark j u) (.mark j v) ih a]
    · rw [Nat.compare_eq_gt.mpr l]; rfl
  · exact fun _ _ ih => ih
  · intro a u l b v m ih tail r
    have f : Edge d (.word ((a,u)::l)) d u := .word (.head _)
    have g : Edge d (.word ((b,v)::m)) d v := .word (.head _)
    rw [wordCmp,wordCmp,argument d ra ci i T S f g ih r,
      tail (fun j w z p q => r j w z (p.cons a u) (q.cons b v))]

#print axioms Front.uses
#print axioms Front.lastSlot
#print axioms cmpLocal
end BM4Table
