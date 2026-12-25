import BM4TableCompare

/- Correctness of the finite comparison with externally
   supplied signs for earlier slots. The induction is on
   the two raw expressions. No admission or well-foundedness
   of their comparison is assumed. At zero the supplied
   tables have no effect. -/

namespace BM4Table
open BM4Tower BM4Tower.Node BM4Relabel BM4JointTable

variable {A I : Type} {r : A → A → Prop} {c : I → I → Prop}
variable {ra : A → A → Ordering} {ci : I → I → Ordering}

private def agrees {X : Type} (p : X → X → Prop) (x y : X) (k : Ordering) :=
  (k = .lt ↔ p x y) ∧ (k = .eq ↔ x = y) ∧ (k = .gt ↔ p y x)

theorem correct (d : Nat) (R : Correct r ra) (C : Correct c ci)
    (i : Nat) (T : Tables A I)
    (H : ∀ j, j < i → Correct (BM4Tower.lt r c) (T j)) :
    Correct (BM4Tower.lt r c) (cmp d ra ci i T) := by
  have body (j : Nat) (x y : Node A I)
      (ih : agrees (BM4Tower.lt r c) x y (cmp d ra ci i T x y)) :
      agrees (BM4Tower.lt r c) x y (if j < i then T j x y else cmp d ra ci i T x y) := by
    split
    · rename_i h
      exact H j h x y
    · exact ih
  intro x y
  refine cmp.induct
    (fun u v => agrees (BM4Tower.lt r c) u v (cmp d ra ci i T u v))
    (fun u v => agrees (wordLt r c) u v (wordCmp d ra ci i T u v))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x y
  · intro a b
    simp only [agrees,cmp,atomLtAtom,atom.injEq]
    exact C a b
  · intros; simp [agrees,cmp]
  · intros; simp [agrees,cmp]
  · intros; simp [agrees,cmp]
  · intro j x k y ih
    obtain ⟨l,e,g⟩ := body j x y ih
    simp only [agrees,cmp,markLtMark,mark.injEq,Ordering.then_eq_lt,
      Ordering.then_eq_eq,Ordering.then_eq_gt,Nat.compare_eq_lt,
      Nat.compare_eq_eq,Nat.compare_eq_gt,l,e,g]
    simp only [eq_comm (a := j) (b := k),iff_self,and_self]
  · intros; simp [agrees,cmp]
  · intros; simp [agrees,cmp]
  · intros; simp [agrees,cmp]
  · intro u v ih
    rw [agrees,cmp,word.injEq]
    exact ih
  · simp [agrees,wordCmp,wordLt]
  · intros; simp [agrees,wordCmp,wordLt]
  · intros; simp [agrees,wordCmp,wordLt]
  · intro a x u b y v child tail
    obtain ⟨l,e,g⟩ := body d x y child
    obtain ⟨tl,te,tg⟩ := tail
    obtain ⟨al,ae,ag⟩ := R a b
    rw [agrees,wordCmp,← Ordering.then_assoc,wordLt,wordLt]
    simp only [Ordering.then_eq_lt,Ordering.then_eq_eq,Ordering.then_eq_gt,
      al,ae,ag,l,e,g,tl,te,tg,List.cons.injEq,Prod.mk.injEq]
    simp only [eq_comm (a := a) (b := b),eq_comm (a := x) (b := y),iff_self,and_self]

theorem correctZero (d : Nat) (R : Correct r ra) (C : Correct c ci) (T : Tables A I) :
    Correct (BM4Tower.lt r c) (cmp d ra ci 0 T) :=
  correct d R C 0 T (fun j h => False.elim (Nat.not_lt_zero j h))

theorem wordCorrect (d : Nat) (R : Correct r ra) (C : Correct c ci)
    (i : Nat) (T : Tables A I)
    (H : ∀ j, j < i → Correct (BM4Tower.lt r c) (T j)) :
    Correct (Less r (BM4Tower.lt r c)) (wordCmp d ra ci i T) := by
  intro u v
  have k := correct d R C i T H (word u) (word v)
  simpa only [cmp,wordLtWord,word.injEq] using k

#print axioms wordCorrect
#print axioms correct
#print axioms correctZero
end BM4Table
