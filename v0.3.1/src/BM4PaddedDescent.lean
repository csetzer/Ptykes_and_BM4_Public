import BM4PaddedPrefix
import BM4RowLex

/- Paper II. Strict descent of the padded expansion
   needs only fixed height. The selected parent is
   strictly smaller at every row up to the cut.
   After the unchanged block the first new column
   restores the lower entries, leaving a strict
   decrease at the cut. This proves one direction
   of the relation between expansion and word order. -/

namespace BM4PaddedDescent
open BM4Padded BM4Palette

variable {n m p z : Nat} {w stem : Mat} {last : Col}

theorem selected {f : Nat → Nat} {b : Nat} {xs : List Nat}
    (h : p ∈ minima f b xs) : p ∈ xs ∧ f p < b := by
  induction xs generalizing b with
  | nil => simp [minima] at h
  | cons i xs ih =>
    rw [minima] at h
    split at h
    · rename_i l
      rcases List.mem_cons.mp h with rfl|a
      · exact ⟨List.mem_cons_self,l⟩
      obtain ⟨a,b⟩ := ih a
      exact ⟨List.mem_cons_of_mem _ a,Nat.lt_trans b l⟩
    · obtain ⟨a,b⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ a,b⟩

theorem ancestry (h : p ∈ chain n w z m) :
    p < z ∧ ∀ j, j < m → value n w j p < value n w j z := by
  induction m with
  | zero => simpa [chain] using h
  | succ m ih =>
    rw [chain] at h
    obtain ⟨a,b⟩ := selected h
    obtain ⟨l,k⟩ := ih a
    refine ⟨l,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with s|rfl
    · exact k j s
    · exact b

theorem cutInfo (h : cut n w z = some (m,p)) :
    m ≤ n ∧ p < z ∧ ∀ j, j ≤ m → value n w j p < value n w j z := by
  obtain ⟨j,l,e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a,b,q⟩ := Option.map_eq_some_iff.mp e
  change (j,a) = (m,p) at q
  cases q
  obtain ⟨u,H⟩ := List.head?_eq_some_iff.mp b
  have M : p ∈ chain n w z (m+1) := by rw [H]; exact List.mem_cons_self
  obtain ⟨g,t⟩ := ancestry M
  exact ⟨by simpa [Nat.lt_succ_iff] using l,g,fun i v => t i (Nat.lt_succ_of_le v)⟩

private theorem mismatch {x y : List Nat} (a : m < x.length) (b : m < y.length)
    (h : ∀ i, i < m → x[i]?.getD 0 = y[i]?.getD 0)
    (l : x[m]?.getD 0 < y[m]?.getD 0) : BM4RowLex.lower x y := by
  induction m generalizing x y with
  | zero =>
    cases x with
    | nil => simp at a
    | cons _ _ =>
      cases y with
      | nil => simp at b
      | cons _ _ => exact .rel l
  | succ m ih =>
    cases x with
    | nil => simp at a
    | cons x xs =>
      cases y with
      | nil => simp at b
      | cons y ys =>
        have eq : x = y := h 0 (Nat.zero_lt_succ _)
        subst y
        exact .cons (ih (Nat.lt_of_succ_lt_succ a) (Nat.lt_of_succ_lt_succ b)
          (fun i v => h (i+1) (Nat.succ_lt_succ v)) l)

private theorem atParent {j : Nat} (hp : p < stem.length) (hj : j < n) :
    value n (stem ++ [last]) j p = stem[p].1[j]?.getD 0 := by
  simp [value,List.getElem?_append_left hp,List.getElem?_eq_getElem hp,Nat.ne_of_lt hj]

private theorem atLast {j : Nat} (hj : j < n) :
    value n (stem ++ [last]) j stem.length = last.1[j]?.getD 0 := by
  simp [value,Nat.ne_of_lt hj]

def first (n : Nat) (stem : Mat) (last : Col) (m p : Nat) (hp : p < stem.length) : Col :=
  (shift n (stem ++ [last]) stem.length m p 1 0 stem[p].1,stem[p].2)

theorem firstLess (h : fixed n (stem ++ [last]))
    (hm : m ≤ n) (hp : p < stem.length)
    (l : ∀ j, j ≤ m → value n (stem ++ [last]) j p <
      value n (stem ++ [last]) j stem.length) :
    BM4RowLex.letter (first n stem last m p hp) last := by
  have N := h _ (List.mem_append_left _ (List.getElem_mem hp))
  have B := h last (List.mem_append_right _ List.mem_cons_self)
  have A : (first n stem last m p hp).1.length = n := by
    simp only [first,shift,List.length_mapIdx,N]
  have M (j : Nat) (hj : j < m) :
      (first n stem last m p hp).1[j]?.getD 0 = last.1[j]?.getD 0 := by
    have J := Nat.lt_of_lt_of_le hj hm
    have V := l j (Nat.le_of_lt hj)
    rw [atParent hp J,atLast J] at V
    have U : j < stem[p].1.length := N ▸ J
    have D : j < (first n stem last m p hp).1.length := by rw [A]; exact J
    rw [List.getElem?_eq_getElem D]
    simp only [first,shift,BM4ConstructiveList.atIndex,decide_eq_true hj,
      Bool.true_and,atParent hp J,atLast J,
      List.getElem?_eq_getElem U,Option.getD_some,Nat.one_mul] at V ⊢
    exact Nat.add_sub_of_le (Nat.le_of_lt V)
  have K := l m (Nat.le_refl m)
  rcases Nat.lt_or_eq_of_le hm with j|rfl
  · refine .left _ _ (mismatch (x := (first n stem last m p hp).1) (m := m) (by omega) (by omega) M ?_)
    rw [atParent hp j,atLast j] at K
    have U : m < stem[p].1.length := N ▸ j
    have D : m < (first n stem last m p hp).1.length := by rw [A]; exact j
    rw [List.getElem?_eq_getElem D]
    simpa only [first,shift,BM4ConstructiveList.atIndex,
      decide_eq_false (Nat.lt_irrefl _),Bool.false_and,Bool.false_eq_true,ite_false,
      List.getElem?_eq_getElem U,Option.getD_some] using K
  · have eq : (first m stem last m p hp).1 = last.1 := by
      refine List.ext_getElem (A.trans B.symm) ?_
      intro i hi hy
      have q := M i (by omega)
      simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hy] using q
    have J : (first m stem last m p hp).2 < last.2 := by
      simpa [first,value,List.getElem?_append_left hp,List.getElem?_eq_getElem hp,
        List.getElem?_append_right] using K
    conv => lhs; change ((first m stem last m p hp).1,(first m stem last m p hp).2); rw [eq]
    exact .right _ J

private theorem common (a : Mat) {x y : Mat} (l : BM4RowLex.lt x y) :
    BM4RowLex.lt (a ++ x) (a ++ y) := by
  induction a with
  | nil => exact l
  | cons _ _ ih => exact .cons ih

private theorem deletion (stem : Mat) (last : Col) :
    BM4RowLex.lt stem (stem ++ [last]) := by
  simpa using common stem (x := []) (y := [last]) .nil

theorem decreases (k : Nat) (h : fixed n (stem ++ [last])) :
    BM4RowLex.lt (expand n stem last k) (stem ++ [last]) := by
  cases k with
  | zero =>
    rw [BM4PaddedPrefix.expandZero]
    exact deletion _ _
  | succ k =>
    unfold expand
    dsimp only
    split
    · exact deletion _ _
    · rename_i m p e
      obtain ⟨hm,hp,l⟩ := cutInfo e
      simp only [copies,List.range_succ_eq_map,List.map_cons,BM4PaddedPrefix.copyZero,
        List.flatten_cons,← List.append_assoc,List.take_append_drop]
      rw [List.drop_eq_getElem_cons hp,BM4ConstructiveList.cons,List.append_assoc,List.cons_append]
      exact common stem (.rel (firstLess h hm hp l))

theorem descent {u v : Mat} (f : fixed n u) (h : Reach n u v) :
    v = u ∨ BM4RowLex.lt v u := by
  have K {w : Mat} (a : Reach n u w) : fixed n w := by
    induction a with
    | same => exact f
    | step k _ ih => exact fixedStep k ih
  induction h with
  | same => exact .inl rfl
  | step k h ih =>
    have L := decreases k (K h)
    exact .inr (ih.elim (fun e => e ▸ L) (BM4RowLex.trans L))

#print axioms cutInfo
#print axioms firstLess
#print axioms decreases
#print axioms descent

end BM4PaddedDescent
