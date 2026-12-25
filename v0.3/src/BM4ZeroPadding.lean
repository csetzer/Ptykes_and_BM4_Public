import BM4Padded

/- Paper II. Appending a zero row to fixed-height words
   preserves every old row value and every parent chain.
   The new row has no cutting parent. The previous top
   entry, now in the lower list, still receives no shift.
   The conclusion is one-step commutation for all fixed
   words, independently of generation. -/
namespace BM4ZeroPadding
open BM4Padded BM4Palette

def pad (z : Col) : Col := (z.1 ++ [z.2],0)

theorem padInj : Function.Injective pad := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have h : a ++ [i] = b ++ [j] := congrArg Prod.fst e
  have l := congrArg List.length h
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at l
  obtain ⟨rfl,eq⟩ := List.append_inj h l
  simp only [List.cons.injEq,and_true] at eq
  rw [eq]

variable {n : Nat} {w stem : Mat} {last : Col}

theorem fixedPad (h : fixed n w) : fixed (n+1) (w.map pad) := by
  intro a m
  obtain ⟨b,H,rfl⟩ := List.mem_map.mp m
  simp [pad,h _ H]

theorem valuePad (h : fixed n w) (j : Nat) :
    value (n+1) (w.map pad) j = value n w j := by
  funext i
  unfold value
  rw [List.getElem?_map]
  cases e : w[i]? with
  | none => simp
  | some a =>
    have N := h a (List.mem_of_getElem? e)
    rcases Nat.lt_trichotomy j n with l | rfl | l
    · have u : j < a.1.length := by omega
      simp [pad,Nat.ne_of_lt l,show j ≠ n+1 by omega,List.getElem?_append_left u]
    · simp only [pad,← N,Option.map_some,Option.getD_some,
        Nat.ne_of_lt (Nat.lt_succ_self _),ite_false,ite_true,List.getElem?_concat_length]
    · have u : a.1.length ≤ j := by omega
      have v : (a.1 ++ [a.2]).length ≤ j := by simp; omega
      simp [pad,Nat.ne_of_gt l,List.getElem?_eq_none u,List.getElem?_eq_none v]

theorem chainPad (h : fixed n w) (i m : Nat) :
    chain (n+1) (w.map pad) i m = chain n w i m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,chain,ih,valuePad h]

private theorem zeroMin (f : Nat → Nat) (xs : List Nat) : minima f 0 xs = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [minima,ih]

theorem cutPad (h : fixed n w) (z : Nat) :
    cut (n+1) (w.map pad) z = cut n w z := by
  have Z : value (n+1) (w.map pad) (n+1) z = 0 := by
    unfold value
    rw [List.getElem?_map]
    cases w[z]? <;> simp [pad]
  have E : chain (n+1) (w.map pad) z (n+1+1) = [] := by
    rw [chain,Z,zeroMin]
  unfold cut
  rw [List.range_succ (n := n+1),List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append,List.findSome?_cons,
    E,List.head?_nil,Option.map_none]
  simp only [chainPad h]

theorem shiftPad (h : fixed n w) (z m p s u : Nat) (hm : m ≤ n)
    (a : Col) (ha : a.1.length = n) :
    shift (n+1) (w.map pad) z m p s u (pad a).1 =
      shift n w z m p s u a.1 ++ [a.2] := by
  simp only [shift,pad,valuePad h,chainPad h,BM4ConstructiveList.snoc]
  simp only [ha,decide_eq_false (Nat.not_lt_of_ge hm),Bool.false_and,
    Bool.false_eq_true,ite_false]

theorem copiesPad (h : fixed n w) {b : Mat} (B : fixed n b)
    (z m p k : Nat) (hm : m ≤ n) :
    copies (b.map pad) k (shift (n+1) (w.map pad) z m p) =
    (copies b k (shift n w z m p)).map (List.map pad) := by
  unfold copies
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  have l : i < b.length := by simpa using h₁
  simp only [Function.comp_apply,BM4ConstructiveList.atIndex,List.getElem_map]
  exact Prod.ext (shiftPad h z m p s i hm _ (B _ (List.getElem_mem l))) rfl

theorem expandPad {n : Nat} {stem : Mat} {last : Col} (k : Nat)
    (h : fixed n (stem ++ [last])) :
    expand (n+1) (stem.map pad) (pad last) k = (expand n stem last k).map pad := by
  have E : stem.map pad ++ [pad last] = (stem ++ [last]).map pad := by simp
  unfold expand
  dsimp only
  rw [E,List.length_map,cutPad h]
  cases c : cut n (stem ++ [last]) stem.length with
  | none => rfl
  | some v =>
    obtain ⟨m,p⟩ := v
    obtain ⟨j,H,e⟩ := List.exists_of_findSome?_eq_some c
    obtain ⟨a,_,Q⟩ := Option.map_eq_some_iff.mp e
    change (j,a) = (m,p) at Q
    cases Q
    have M : m ≤ n := by simpa [Nat.lt_succ_iff] using H
    have B : fixed n (stem.drop p) :=
      fun a l => h a (List.mem_append_left _ (List.mem_of_mem_drop l))
    simp only [← List.map_drop, copiesPad h B stem.length m p k M]
    rw [List.map_append,List.map_take,List.map_flatten]

#print axioms padInj
#print axioms chainPad
#print axioms cutPad
#print axioms expandPad

end BM4ZeroPadding
