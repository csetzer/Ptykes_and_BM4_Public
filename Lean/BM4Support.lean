/-
Sub-checks for §14.65 and the closure argument. Lean 4.36, standard library.
From src, take a fresh temporary directory D and run
  lean -o "$D/BM4CutWitness.olean" BM4CutWitness.lean
  LEAN_PATH="$D" lean -o "$D/BM4Scan.olean" BM4Scan.lean
  LEAN_PATH="$D" lean -o "$D/BM4Names.olean" BM4Names.lean
  LEAN_PATH="$D" lean BM4Support.lean
Use lists retain occurrences. Membership gives the finite support.
A = old names and generator symbols, K = local bound places.
This verifies the support arithmetic, not existence of table lifts.
-/
import BM4Names
namespace BM4Support
variable {A B C K : Type}

def free : Sum A K → List A
  | .inl a => [a]
  | .inr _ => []

def under (s : A → List B) : Sum A K → List (Sum B K)
  | .inl a => (s a).map Sum.inl
  | .inr k => [.inr k]

theorem throughBinder (s : A → List B) (xs : List (Sum A K)) :
    (xs.flatMap (under s)).flatMap free =
      (xs.flatMap free).flatMap s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inr k => simp [free, under, ih]
    | inl a =>
      have h (bs : List B) :
          (bs.map (Sum.inl : B → Sum B K)).flatMap free = bs := by
        induction bs <;> simp_all [free]
      simp [free, under, ih, h]

theorem twoSubstitutions (s : A → List B) (t : B → List C) (xs : List A) :
    (xs.flatMap s).flatMap t = xs.flatMap (fun x => (s x).flatMap t) := by
  induction xs <;> simp_all

def covered (ok : A → Prop) (xs : List A) : Prop :=
  ∀ x ∈ xs, ok x

theorem imageTest (s : A → List B) (ok : B → Prop) (xs : List A) :
    covered ok (xs.flatMap s) ↔ covered (fun x => covered ok (s x)) xs := by
  simp only [covered, List.mem_flatMap]
  constructor
  · intro h x hx y hy
    exact h y ⟨x, hx, hy⟩
  · intro h y hy
    obtain ⟨x,hx,hxy⟩ := hy
    exact h x hx y hxy

-- The old block is on the left. A fresh coordinate keeps its index.
def place {X Y : Type} (f : X → Y) : Sum X K → Sum Y K :=
  Sum.map f id

theorem opening (f : A → B) (g : B → C) (x : Sum A K) :
    place g (place f x) = place (g ∘ f) x := by
  cases x <;> rfl

#print axioms throughBinder
#print axioms twoSubstitutions
#print axioms imageTest
#print axioms opening
end BM4Support

namespace BM4Support
open BM4CutWitness

-- For these padded three-row words, parameter zero deletes
-- the final column. Below the top row only the bottom shifts
-- at a middle cut, and there is no shift at a bottom cut.
def step (a : Word) (q : Nat) : Word :=
  let z := a.length - 1
  if q == 0 then a.take z else
  match expandTop a q with
  | some w => w
  | none =>
    let mid := (middle a z).head?
    match mid.or ((bottom a z).head?) with
    | none => a.take z
    | some p =>
      a.take p ++ (List.range (q+1)).flatMap fun k =>
        (List.range (z-p)).map fun j =>
          let i := p+j
          let delta := if mid.isSome && (i == p || (bottom a i).contains p)
                       then k*(depth a z - depth a p) else 0
          (depth a i + delta, level a i, colour a i)

def seed : Word := [(0,0,0),(1,1,1),(2,2,2),(3,3,3)]
def replay (bits : String) : Word :=
  bits.toList.foldl (fun w b => step w (if b == '1' then 1 else 0)) seed

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def history0 := "1101011101001001110001000010000110001000111000001100000"
def forest0 : Word := [(0,0,0), (1,1,1), (2,2,2), (3,3,0), (4,2,0), (4,1,0), (4,0,0)]
theorem generated0 : replay history0 = forest0 ∧ accepted forest0 true = true := by
  decide +kernel
#print axioms generated0

def history1 := "11010111010010011100010000100001100010001110000111101000000"
def forest1 : Word := [(0,0,0), (1,1,1), (2,2,2), (3,3,0), (4,2,0), (4,1,0), (5,0,0), (4,0,0)]
theorem generated1 : replay history1 = forest1 ∧ accepted forest1 true = true := by
  decide +kernel
#print axioms generated1

def history2 := "110101110100100111000100011100000110000010100001000011100000011000000"
def forest2 : Word := [(0,0,0), (1,1,1), (2,2,2), (3,3,0), (4,2,0), (5,1,0), (4,1,0), (4,0,0)]
theorem generated2 : replay history2 = forest2 ∧ accepted forest2 true = true := by
  decide +kernel
#print axioms generated2

def history3 := "1101011101001001110001000111000001100000101000010000111000001111010000000"
def forest3 : Word := [(0,0,0), (1,1,1), (2,2,2), (3,3,0), (4,2,0), (5,1,0), (4,1,0), (5,0,0), (4,0,0)]
theorem generated3 : replay history3 = forest3 ∧ accepted forest3 true = true := by
  decide +kernel
#print axioms generated3
end BM4Support

namespace BM4Support
open BM4CutWitness

-- The two unequal-cut words of BM4Tie.Branching.Witness.
-- Start at the three-column diagonal, not the four-column one.
def smallReplay (bits : String) : Word :=
  bits.toList.foldl (fun w b => step w (if b == '1' then 1 else 0)) (seed.take 3)

theorem mixedCutHistory :
    smallReplay "1101101" = [(0,0,0),(1,1,1),(2,0,0),(3,1,1)] ∧
    smallReplay "11011010" = [(0,0,0),(1,1,1),(2,0,0)] := by
  decide +kernel
#print axioms mixedCutHistory
end BM4Support

namespace BM4Support.Prune
open BM4CutWitness
variable {w : Word} {n i j : Nat} {s : Bool}

theorem truncate {α : Type} [Ord α] (x y : List α) (a b : Nat) (h : a < b)
    (l : compare x y ≠ .gt) :
    compare (x.take a) (y.take b) ≠ .gt ∧
    (compare x y = .lt → compare (x.take a) (y.take b) = .lt) := by
  induction a generalizing x y b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      cases x <;> cases y <;> simp_all
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases x with
      | nil => cases y <;> simp
      | cons u x =>
        cases y with
        | nil => contradiction
        | cons v y =>
          simp only [List.take_succ_cons,List.compare_cons_cons] at l ⊢
          cases e : compare u v <;> simp [e] at l ⊢
          exact ih x y b (by omega) l

theorem depthEq (w : Word) (h : i < n) : depth (w.take n) i = depth w i := by
  simp [depth,List.getElem?_take_of_lt h]
theorem levelEq (w : Word) (h : i < n) : level (w.take n) i = level w i := by
  simp [level,List.getElem?_take_of_lt h]
theorem colourEq (w : Word) (h : i < n) : colour (w.take n) i = colour w i := by
  simp [colour,List.getElem?_take_of_lt h]

def small (n : Nat) (xs : List Nat) := ∀ j ∈ xs, j < n

theorem shrink (f : Nat → Nat) (t : Bool) (b : Nat) (xs : List Nat) :
    (minima f t b xs).Sublist xs := by
  induction xs generalizing b with
  | nil => exact .slnil
  | cons j xs ih =>
    rw [minima]
    split
    · exact .cons_cons _ (ih _)
    · exact .cons _ (ih _)

theorem agree (f g : Nat → Nat) (H : ∀ j, j < n → f j = g j)
    (t : Bool) (b : Nat) (xs : List Nat) (h : small n xs) :
    minima f t b xs = minima g t b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons j xs ih =>
    have a := H j (h j List.mem_cons_self)
    have k : small n xs := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [minima,minima,a,ih _ k,ih _ k]

theorem rangeLt (h : i ≤ n) : small n (List.range i).reverse := by
  intro j hj
  exact Nat.lt_of_lt_of_le (List.mem_range.mp (List.mem_reverse.mp hj)) h

theorem chainLt (w : Word) (i : Nat) : small i (bottom w i) :=
  fun _ h => rangeLt (Nat.le_refl _) _ ((shrink _ _ _ _).subset h)

theorem bottomEq (w : Word) (h : i < n) : bottom (w.take n) i = bottom w i := by
  unfold bottom
  rw [depthEq w h]
  exact agree _ _ (fun _ l => depthEq w l) _ _ _ (rangeLt (Nat.le_of_lt h))

theorem scanEq (w : Word) (h : i < n) (t : Bool) :
    minima (level (w.take n)) t (level (w.take n) i) (bottom (w.take n) i) =
    minima (level w) t (level w i) (bottom w i) := by
  rw [bottomEq w h,levelEq w h]
  exact agree _ _ (fun _ l => levelEq w l) _ _ _
    (fun j hj => Nat.lt_trans (chainLt w i j hj) h)

theorem whileEq (f g : Nat → Bool) (xs : List Nat) (H : ∀ j ∈ xs, f j = g j) :
    xs.takeWhile f = xs.takeWhile g := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.takeWhile_cons,H _ List.mem_cons_self,
      ih (fun x hx => H x (List.mem_cons_of_mem _ hx))]

theorem subEq (w : Word) (h : i < n) :
    subtree (w.take n) i = (subtree w i).take (n-i) := by
  unfold subtree
  rw [List.take_takeWhile,List.length_take,← List.take_range,List.drop_take]
  apply whileEq
  intro j hj
  rw [← List.drop_take,List.take_range] at hj
  have l := List.mem_range.mp (List.mem_of_mem_drop hj)
  rw [depthEq w h,depthEq w (show j < n by omega)]


theorem anyEq (f g : Nat → Bool) (xs : List Nat) (H : ∀ j ∈ xs, f j = g j) :
    xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.any_cons,H _ List.mem_cons_self,
      ih (fun x hx => H x (List.mem_cons_of_mem _ hx))]

theorem findEq (f g : Nat → Bool) (xs : List Nat) (H : ∀ j ∈ xs, f j = g j) :
    xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.find?_cons,H _ List.mem_cons_self,
      ih (fun x hx => H x (List.mem_cons_of_mem _ hx))]

theorem readEq (w : Word) (h : i < n) (a b : Bool) :
    read (w.take n) i a b = (read w i a b).take (n-i) := by
  unfold BM4CutWitness.read
  rw [← List.map_take,subEq w h]
  apply List.map_congr_left
  intro j hj
  rw [← subEq w h] at hj
  unfold subtree at hj
  have K := List.mem_range.mp (List.mem_of_mem_drop ((List.takeWhile_sublist _).subset hj))
  rw [List.length_take] at K
  have l : j < n := by omega
  have E : (j :: bottom w j).any (fun k => decide (i < k) &&
      (decide (level (w.take n) k < level w i) || (b && level (w.take n) k == level w i))) =
      (j :: bottom w j).any (fun k => decide (i < k) &&
      (decide (level w k < level w i) || (b && level w k == level w i))) := by
    apply anyEq
    intro k hk
    have H : k < n := by
      rcases List.mem_cons.mp hk with rfl|e
      · exact l
      · exact Nat.lt_trans (chainLt w j k e) l
    rw [levelEq w H]
  simp only [bottomEq w l,depthEq w h,depthEq w l,levelEq w h,levelEq w l,colourEq w l,E]

theorem keepGuard (h : i < n) (l : j < i) (g : guard w i j s = true) :
    guard (w.take n) i j s = true := by
  have a := Nat.lt_trans l h
  simp only [BM4CutWitness.guard,beq_iff_eq,levelEq w h,levelEq w a,readEq w h,readEq w a] at g ⊢
  exact (truncate _ _ _ _ (by omega) (by rw [g]; decide)).2 g

theorem scanLt (w : Word) (i : Nat) (t : Bool) :
    small i (minima (level w) t (level w i) (bottom w i)) :=
  fun _ h => chainLt w i _ ((shrink _ _ _ _).subset h)

theorem keep (h : i < n) (ok : checkAt w s i = true) : checkAt (w.take n) s i = true := by
  have A := scanEq w h true
  have M : middle (w.take n) i = middle w i := scanEq w h false
  have N := findEq (fun j => decide (depth (w.take n) j ≤ depth (w.take n) i))
    (fun j => decide (depth w j ≤ depth w i)) (List.range i).reverse
    (fun j hj => by rw [depthEq w h,depthEq w (rangeLt (Nat.le_of_lt h) j hj)])
  have C := findEq (fun j => decide (colour (w.take n) j ≤ colour (w.take n) i))
    (fun j => decide (colour w j ≤ colour w i))
    (minima (level w) true (level w i) (bottom w i))
    (fun j hj => by rw [colourEq w h,colourEq w (Nat.lt_trans (scanLt w i true j hj) h)])
  unfold checkAt at ok ⊢
  dsimp only
  rw [M,A,N,C,bottomEq w h,levelEq w h,colourEq w h,depthEq w h]
  simp only [Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  refine ⟨⟨⟨⟨⟨a,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · split
    · rename_i E; rwa [E] at b
    · rename_i j E
      have l := Nat.lt_trans (chainLt w i j (List.mem_of_mem_head? E)) h
      rw [depthEq w l,levelEq w l]
      rwa [E] at b
  · split
    · rename_i E; rwa [E] at c
    · rename_i j E
      have l := Nat.lt_trans (scanLt w i false j (List.mem_of_mem_head? E)) h
      rw [colourEq w l]
      rwa [E] at c
  · split
    · rfl
    · rename_i j E
      have l := rangeLt (Nat.le_refl i) j (List.mem_of_find?_eq_some E)
      have k := Nat.lt_trans l h
      rw [E] at d
      rw [depthEq w k,readEq w h,readEq w k]
      simp only [Bool.or_eq_true,bne_iff_ne] at d ⊢
      exact d.imp_right (fun L => (truncate _ _ _ _ (by omega) L).1)
  · split
    · rfl
    · rename_i j E
      have l := scanLt w i true j (List.mem_of_mem_head? E)
      rw [E] at e
      rw [levelEq w (Nat.lt_trans l h)]
      simp only [Bool.or_eq_true] at e ⊢
      exact e.imp_right (keepGuard h l)
  · split
    · rfl
    · rename_i j E
      have l := scanLt w i true j (List.mem_of_find?_eq_some E)
      rw [E] at f
      rw [colourEq w (Nat.lt_trans l h)]
      simp only [Bool.or_eq_true] at f ⊢
      exact f.imp_right (keepGuard h l)



theorem prefixAccepted (ok : accepted w s = true) (n : Nat) : accepted (w.take n) s = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have H := List.mem_range.mp hi
  rw [List.length_take] at H
  exact keep (by omega) (List.all_eq_true.mp ok i (List.mem_range.mpr (by omega)))

theorem deletion (ok : accepted w s = true) : accepted (step w 0) s = true :=
  prefixAccepted ok _

#print axioms prefixAccepted

theorem strictMin (f : Nat → Nat) (b : Nat) (xs : List Nat) :
    ∀ j ∈ minima f false b xs, f j < b := by
  induction xs generalizing b with
  | nil => simp [minima]
  | cons i xs ih =>
    rw [minima]
    split
    · rename_i h
      simp at h
      intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · exact h
      · exact Nat.lt_trans (ih _ _ e) h
    · exact ih b

def col (w : Word) (i : Nat) := (depth w i,level w i,colour w i)

theorem atCol (h : i < w.length) : col w i = w[i] := by
  simp [col,depth,level,colour,List.getElem?_eq_getElem h]

local instance : Ord Column := ⟨fun x y => (compare x.1 y.1).then ((compare x.2.1 y.2.1).then (compare x.2.2 y.2.2))⟩
theorem selfCol (x : Column) : compare x x = .eq := by
  change (compare x.1 x.1).then ((compare x.2.1 x.2.1).then (compare x.2.2 x.2.2)) = .eq
  simp

theorem cancel (u a b : Word) : compare (u++a) (u++b) = compare a b := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.cons_append,List.cons_append,List.compare_cons_cons,selfCol,
      Ordering.eq_then,ih]

theorem firstBlock {p z : Nat} (h : p ≤ z) (l : z ≤ w.length) :
    w.take p ++ (List.range (z-p)).map (fun j => col w (p+j)) = w.take z := by
  suffices ∀ m, p+m ≤ w.length →
      w.take p ++ (List.range m).map (fun j => col w (p+j)) = w.take (p+m) by
    simpa [Nat.add_sub_of_le h] using this (z-p) (by omega)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro H
    rw [List.range_succ,List.map_append,← List.append_assoc,ih (by omega),
      List.map_singleton,atCol (by omega),List.take_append_getElem]
    rfl

def bounded (r : Nat) (w : Word) := ∀ i, i < w.length → colour w i ≤ r

theorem boundedIff (r : Nat) (w : Word) :
    bounded r w ↔ ∀ c ∈ w, c.2.2 ≤ r := by
  constructor
  · intro h c hc
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (show (col w i).2.2 ≤ r from h i l) |> fun e => by rwa [atCol l] at e
  · intro h i l
    change (col w i).2.2 ≤ r
    rw [atCol l]
    exact h _ (List.getElem_mem l)

def result (w v : Word) := compare v w = .lt ∧ ∀ r, (∀ i, i < w.length-1 → colour w i ≤ r) → bounded r v

theorem lastEq {z : Nat} (h : w.length = z+1) :
    w.take z ++ [col w z] = w := by
  rw [atCol (by omega),List.take_append_getElem,← h,List.take_length]

theorem dropResult {z : Nat} (h : w.length = z+1) : result w (w.take z) := by
  constructor
  · have L := cancel (w.take z) [] [col w z]
    rw [lastEq h,List.append_nil] at L
    exact L
  · intro r b i l
    rw [List.length_take] at l
    rw [colourEq w (show i < z by omega)]
    exact b _ (by omega)

def copies (w : Word) (p z q : Nat) (F : Nat → Nat → Column) :=
  w.take p ++ (List.range (q+1)).flatMap fun k =>
    (List.range (z-p)).map fun j => F k (p+j)

theorem copyResult {p z : Nat} (h : w.length = z+1) (l : p < z) (q : Nat)
    (F : Nat → Nat → Column) (zero : ∀ i, F 0 i = col w i)
    (keepColour : ∀ k i, (F k i).2.2 = colour w i)
    (lower : compare (F 1 p) (col w z) = .lt) :
    result w (copies w p z q F) := by
  constructor
  · unfold copies
    rw [List.range_succ_eq_map,List.flatMap_cons,← List.append_assoc]
    simp only [zero,firstBlock (Nat.le_of_lt l) (show z ≤ w.length by omega)]
    cases q with
    | zero => simpa [result,copies] using (dropResult h).1
    | succ q =>
      rw [List.range_succ_eq_map,List.map_cons,List.flatMap_cons]
      obtain ⟨a,E⟩ := Nat.exists_eq_succ_of_ne_zero (show z-p ≠ 0 by omega)
      rw [E,List.range_succ_eq_map,List.map_cons,List.cons_append]
      generalize (List.map _ _ ++ _) = tail
      have L := cancel (w.take z) (F 1 p :: tail) [col w z]
      rw [lastEq h,List.compare_cons_cons,lower] at L
      exact L
  · intro r b
    apply (boundedIff _ _).mpr
    intro c hc
    rcases List.mem_append.mp hc with a|a
    · obtain ⟨i,H,rfl⟩ := List.mem_iff_getElem.mp a
      rw [List.getElem_take,← atCol]
      rw [List.length_take] at H
      exact b i (by omega)
    obtain ⟨k,_,H⟩ := List.mem_flatMap.mp a
    obtain ⟨j,J,rfl⟩ := List.mem_map.mp H
    have := List.mem_range.mp J
    rw [keepColour]
    exact b _ (by omega)

theorem triple (a b c d e f : Nat) :
    compare (a,b,c) (d,e,f) =
      (compare a d).then ((compare b e).then (compare c f)) := by rfl



theorem topResult {p z : Nat} (h : w.length = z+1) (q : Nat)
    (t : (top w z).head? = some p) :
    result w (copies w p z q (fun k i =>
      (depth w i + if i == p || (bottom w i).contains p then k*(depth w z-depth w p) else 0,
       level w i + if i == p || (middle w i).contains p then k*(level w z-level w p) else 0,
       colour w i))) := by
  have P : p ∈ top w z := List.mem_of_mem_head? t
  have M : p ∈ middle w z := (shrink _ _ _ _).subset P
  have B : p ∈ bottom w z := (shrink _ _ _ _).subset M
  have D := strictMin (depth w) (depth w z) _ _ B
  have L := strictMin (level w) (level w z) _ _ M
  have C := strictMin (colour w) (colour w z) _ _ P
  apply copyResult h (chainLt w z p B)
  · intro i; simp [col]
  · intro k i; rfl
  · simp [col,triple,Nat.add_sub_of_le (Nat.le_of_lt D),
      Nat.add_sub_of_le (Nat.le_of_lt L),Nat.compare_eq_lt.mpr C]

theorem lowResult {p z : Nat} (h : w.length = z+1) (q : Nat)
    (t : (middle w z).head?.or ((bottom w z).head?) = some p) :
    result w (copies w p z q (fun k i =>
      (depth w i + if (middle w z).head?.isSome && (i == p || (bottom w i).contains p)
        then k*(depth w z-depth w p) else 0,level w i,colour w i))) := by
  cases E : (middle w z).head? with
  | none =>
    rw [E] at t
    have B : p ∈ bottom w z := List.mem_of_mem_head? t
    have D := strictMin (depth w) (depth w z) _ _ B
    apply copyResult h (chainLt w z p B)
    · intro i; simp [col]
    · intro k i; rfl
    · simp [col,triple,Nat.compare_eq_lt.mpr D]
  | some j =>
    rw [E] at t
    have e : j = p := Option.some.inj t
    subst j
    have M : p ∈ middle w z := List.mem_of_mem_head? E
    have B : p ∈ bottom w z := (shrink _ _ _ _).subset M
    have D := strictMin (depth w) (depth w z) _ _ B
    have L := strictMin (level w) (level w z) _ _ M
    apply copyResult h (chainLt w z p B)
    · intro i; simp [col]
    · intro k i; rfl
    · simp [col,triple,Nat.add_sub_of_le (Nat.le_of_lt D),Nat.compare_eq_lt.mpr L]

theorem expansion (h : 0 < w.length) (q : Nat) : result w (step w q) := by
  have H : w.length = (w.length-1)+1 := by omega
  unfold step
  dsimp only
  split
  · exact dropResult H
  unfold expandTop
  dsimp only
  cases E : (top w (w.length-1)).head? with
  | some p => exact topResult H q E
  | none =>
    cases e : (middle w (w.length-1)).head?.or ((bottom w (w.length-1)).head?) with
    | none => exact dropResult H
    | some p => exact lowResult H q e

#print axioms expansion


def weak (w : Word) (i : Nat) := minima (level w) true (level w i) (bottom w i)

-- Every retained bottom ancestor has its own complete parent
-- chain as the remaining suffix, even after skipped columns.
def linked (w : Word) : List Nat → Prop
  | [] => True
  | j::js => js = bottom w j ∧ linked w js

theorem links (w : Word) (i b : Nat) :
    linked w (minima (depth w) false b (List.range i).reverse) := by
  induction i generalizing b with
  | zero => trivial
  | succ i ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,minima]
    split
    · exact ⟨rfl,ih _⟩
    · exact ih _

theorem paired (w : Word) (b : Nat) (xs : List Nat) (h : linked w xs) :
    let a := minima (level w) true b xs
    let m := minima (level w) false b xs
    (a = [] ∧ m = []) ∨ ∃ j, a = j::weak w j ∧
      ((level w j = b ∧ m = middle w j) ∨
       (level w j < b ∧ m = j::middle w j)) := by
  induction xs with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons j xs ih =>
    obtain ⟨e,H⟩ := h
    dsimp only
    by_cases L : level w j < b
    · subst xs
      exact .inr ⟨j,by simp [minima,L,weak],.inr ⟨L,by simp [minima,L,middle]⟩⟩
    by_cases E : level w j = b
    · subst xs b
      exact .inr ⟨j,by simp [minima,weak],.inl ⟨rfl,by simp [minima,middle]⟩⟩
    simpa only [minima,L,E,decide_false,beq_eq_false_iff_ne.mpr E,
      Bool.and_false,Bool.or_self,Bool.false_eq_true,ite_false] using ih H

theorem firstRead (h : i < w.length) :
    ∃ ys, read w i false false = [0,0,level w i,colour w i] :: ys := by
  unfold BM4CutWitness.read subtree
  rw [List.drop_eq_getElem_cons (by simpa using h),List.getElem_range,
    List.takeWhile_cons]
  simp

theorem tieColour (ok : accepted w s = true) (h : i < w.length)
    (e : weak w i = j :: weak w j) (l : level w j = level w i) :
    colour w i ≤ colour w j := by
  have E := scanLt w i true
  change small i (weak w i) at E
  rw [e] at E
  have H := List.all_eq_true.mp ok i (List.mem_range.mpr h)
  unfold checkAt at H
  simp only [Bool.and_eq_true] at H
  have G := H.1.2
  obtain ⟨_,a⟩ := firstRead h
  obtain ⟨_,b⟩ := firstRead (Nat.lt_trans (E j List.mem_cons_self) h)
  apply Classical.byContradiction
  intro no
  have gt := Nat.compare_eq_gt.mpr (Nat.lt_of_not_ge no)
  unfold weak at e
  simp [e,BM4CutWitness.guard,l,a,b,gt] at G

def target (w : Word) (i t : Nat) :=
  (minima (colour w) false t (middle w i)).head?

theorem passage {i : Nat} (ok : accepted w s = true) (h : i < w.length) {p t : Nat}
    (c : t ≤ colour w i) (e : target w i t = some p) :
    t = colour w p+1 ∧ ∃ xs, weak w i = xs ++ p :: weak w p ∧
      ∀ a ∈ xs, t ≤ colour w a := by
  have H : ((weak w i = [] ∧ middle w i = []) ∨ ∃ j, weak w i = j::weak w j ∧
      ((level w j = level w i ∧ middle w i = middle w j) ∨
       (level w j < level w i ∧ middle w i = j::middle w j))) :=
    paired w _ _ (links w i _)
  rcases H with ⟨_,m⟩|⟨j,W,M⟩
  · simp [target,m,minima] at e
  have L : j < i := scanLt w i true j (by change j ∈ weak w i; rw [W]; simp)
  have extend (a : t ≤ colour w j) (b : target w j t = some p) :
      t = colour w p+1 ∧ ∃ xs, weak w i = xs ++ p :: weak w p ∧
        ∀ x ∈ xs, t ≤ colour w x := by
    obtain ⟨r,ys,y,k⟩ := passage ok (Nat.lt_trans L h) a b
    exact ⟨r,j::ys,by rw [W,y,List.cons_append],by simp [a]; exact k⟩
  rcases M with ⟨l,m⟩|⟨_,m⟩
  · exact extend (Nat.le_trans c (tieColour ok h W l)) (by simpa [target,m] using e)
  by_cases a : colour w j < t
  · have E := List.all_eq_true.mp ok i (List.mem_range.mpr h)
    unfold checkAt at E
    simp only [Bool.and_eq_true] at E
    have B := E.1.1.1.2
    simp [m] at B
    simp [target,m,minima,a] at e
    subst p
    exact ⟨by omega,[],W,by simp⟩
  · exact extend (Nat.le_of_not_gt a) (by simpa [target,m,minima,a] using e)
termination_by i



theorem noTarget {i : Nat} (ok : accepted w s = true) (h : i < w.length) {t : Nat}
    (c : t ≤ colour w i) (e : target w i t = none) : t = 0 := by
  have E := List.all_eq_true.mp ok i (List.mem_range.mpr h)
  unfold checkAt at E
  simp only [Bool.and_eq_true] at E
  have H := E.1.1.1.2
  have K : ((weak w i = [] ∧ middle w i = []) ∨ ∃ j, weak w i = j::weak w j ∧
      ((level w j = level w i ∧ middle w i = middle w j) ∨
       (level w j < level w i ∧ middle w i = j::middle w j))) :=
    paired w _ _ (links w i _)
  rcases K with ⟨_,m⟩|⟨j,W,M⟩
  · simp [m] at H
    have := of_decide_eq_true E.1.1.1.1.1
    omega
  have L : j < i := scanLt w i true j (by change j ∈ weak w i; rw [W]; simp)
  rcases M with ⟨l,m⟩|⟨_,m⟩
  · exact noTarget ok (Nat.lt_trans L h) (Nat.le_trans c (tieColour ok h W l))
      (by simpa [target,m] using e)
  by_cases a : colour w j < t
  · simp [target,m,minima,a] at e
  · exact noTarget ok (Nat.lt_trans L h) (Nat.le_of_not_gt a)
      (by simpa [target,m,minima,a] using e)
termination_by i

theorem pivot (ok : accepted w s = true) (h : i < w.length) {p : Nat}
    (e : (top w i).head? = some p) :
    colour w i = colour w p+1 ∧
    (weak w i).find? (fun j => decide (colour w j ≤ colour w p)) = some p := by
  obtain ⟨a,xs,X,H⟩ := passage ok h (Nat.le_refl _) e
  have N : xs.find? (fun j => decide (colour w j ≤ colour w p)) = none := by
    apply List.find?_eq_none.mpr
    intro j hj
    have := H j hj
    simp; omega
  exact ⟨a,by simp [X,List.find?_append,N]⟩

theorem noTop (ok : accepted w s = true) (h : i < w.length) :
    (top w i).head? = none ↔ colour w i = 0 := by
  constructor
  · exact noTarget ok h (Nat.le_refl _)
  intro z
  cases e : (top w i).head? with
  | none => rfl
  | some p => have := (pivot ok h e).1; omega

#print axioms pivot
#print axioms noTop


def diagonal (r : Nat) : Word := (List.range (r+1)).map fun i => (i,i,i)

theorem coords {r : Nat} (h : i ≤ r) :
    depth (diagonal r) i = i ∧ level (diagonal r) i = i ∧ colour (diagonal r) i = i := by
  have E : i < (diagonal r).length := by simp [diagonal]; omega
  have A := atCol E
  simp [col,diagonal] at A
  exact A

theorem allMin (f : Nat → Nat) (t : Bool) (i : Nat) (eq : ∀ j, j < i → f j = j) :
    minima f t i (List.range i).reverse = (List.range i).reverse := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      minima,eq i (by omega),ite_eq_left (by simp),ih (fun j h => eq j (by omega))]

theorem diagonalAccepted (r : Nat) (s : Bool) : accepted (diagonal r) s = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have I : i ≤ r := by simp [diagonal] at hi; omega
  have D (j) (h : j < i) := (coords (r:=r) (i:=j) (by omega)).1
  have L (j) (h : j < i) := (coords (r:=r) (i:=j) (by omega)).2.1
  obtain ⟨d,l,c⟩ := coords I
  have B : bottom (diagonal r) i = (List.range i).reverse := by
    rw [bottom,d,allMin _ _ _ D]
  have M (t : Bool) : minima (level (diagonal r)) t (level (diagonal r) i)
      (bottom (diagonal r) i) = (List.range i).reverse := by
    rw [B,l,allMin _ _ _ L]
  have A : middle (diagonal r) i = (List.range i).reverse := M false
  unfold checkAt
  dsimp only
  rw [A,M,B,d,l,c]
  cases i with
  | zero => rfl
  | succ i =>
    obtain ⟨a,b,k⟩ := coords (r:=r) (i:=i) (by omega)
    simp [List.range_succ,a,b,k]

-- A positive number of steps. Keep the start on the right,
-- in the same orientation as the paper's reachability order.
inductive Below : Word → Word → Prop where
  | first (w : Word) (q : Nat) (h : 0 < w.length) : Below (step w q) w
  | next {u w : Word} (q : Nat) (h : 0 < u.length) (e : Below u w) : Below (step u q) w

theorem colourDrop {u : Word} (e : Below u w) (r : Nat)
    (b : ∀ i, i < w.length-1 → colour w i ≤ r) : bounded r u := by
  induction e with
  | first w q h => exact (expansion h q).2 r b
  | next q h _ ih => exact (expansion h q).2 r (fun i l => ih b i (by omega))

theorem exactCut (r : Nat) (w : Word)
    (total : Below w (diagonal (r+1)) ∨ w = diagonal (r+1) ∨ Below (diagonal (r+1)) w) :
    Below w (diagonal (r+1)) ↔ bounded r w := by
  have L : (diagonal (r+1)).length = r+2 := by simp [diagonal]
  have no : ¬ bounded r (diagonal (r+1)) := by
    intro b
    have H := b (r+1) (by omega)
    rw [(coords (Nat.le_refl (r+1))).2.2] at H
    omega
  constructor
  · intro e
    apply colourDrop e
    intro i hi
    rw [(coords (r:=r+1) (i:=i) (by omega)).2.2]
    omega
  · intro b
    rcases total with e|e|e
    · exact e
    · exact False.elim (no (e ▸ b))
    · exact False.elim (no (colourDrop e r (fun i h => b i (by omega))))

#print axioms diagonalAccepted
#print axioms exactCut
end BM4Support.Prune

namespace BM4Names.Cross
open BM4CutWitness BM4Scan
variable {w : Word} {a b c d i j p v : Nat}

-- The threshold and the base need not agree. At the root
-- neither version of the checker stops on equality.
def line (base d m t : Nat) (raw : Bool) :=
  if raw then [d,0,m,t] else [d,1,m-base,t]

def render (base limit : Nat) (h : Mask) (root : Bool) : Word → Key
  | [] => []
  | (d,m,t)::xs =>
    let low := !root && decide (m < limit)
    line base d m t (low || h d) :: render base limit (push h d low) false xs

def liftAt (b delta : Nat) (h : Mask) : Word → Word
  | [] => []
  | (d,m,t)::xs =>
    let stop := decide (m ≤ b)
    (d,if stop || h d then m else m+delta,t) ::
      liftAt b delta (push h d stop) xs

theorem samePush {h : Mask} {l r : Bool} (E : (l || h d) = (r || h d)) :
    push h d l = push h d r := by
  funext k
  simp only [push,E]

theorem sameTag {a c d e m n t u : Nat} {l r : Bool}
    (E : line c d m t l = line a e n u r) : d = e ∧ l = r := by
  cases l <;> cases r <;> simp [line] at * <;> simp_all

theorem highExit (c delta d m t a e n u : Nat) (r : Bool)
    (h : r = true → n < m) :
    compare (line (c+delta) d (m+delta) t true) (line a e n u r) =
    compare (line c d m t true) (line a e n u r) ∧
    line c d m t true ≠ line a e n u r := by
  cases r with
  | false => simp [line,List.compare_cons_cons,show compare (0:Nat) 1 = .lt by rfl]
  | true =>
    have H := h rfl
    simp [line,List.compare_cons_cons,Nat.compare_eq_gt.mpr H,
      Nat.compare_eq_gt.mpr (show n < m+delta by omega)]
    omega

theorem cross (a b c delta : Nat) (C : b < c)
    (limit : Nat) (K : limit ≤ b+1) (xs ys : Word) (h : Mask) (root : Bool) :
    compare (mark (c+delta) h (liftAt b delta h xs)) (render a limit h root ys) =
    compare (mark c h xs) (render a limit h root ys) := by
  induction xs generalizing ys h root with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    obtain ⟨d,m,t⟩ := x
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨e,n,u⟩ := y
      let l := decide (m ≤ b)
      let r := !root && decide (n < limit)
      let z := if l || h d then m else m+delta
      let q := decide (m < c)
      let f := decide (z < c+delta)
      have F : (f || h d) = (q || h d) := by
        by_cases H : h d = true
        · simp [H]
        by_cases L : m ≤ b
        · simp [f,q,z,l,L,show m < c by omega,show m < c+delta by omega]
        · simp [f,q,z,l,L,H]
      let X := line c d m t (q || h d)
      let Y := line a e n u (r || h e)
      have sign : compare (line (c+delta) d z t (f || h d)) Y = compare X Y ∧
          (X = Y → (l || h d) = (q || h d)) := by
        rw [F]
        by_cases B : (l || h d) = true
        · have Q : (q || h d) = true := by
            simp [l] at B
            simp [q]; exact B.imp_left (fun H => Nat.lt_of_le_of_lt H C)
          simp [X,Q,line,z,B]
        · have D : b < m ∧ h d = false := by simpa [l] using B
          have Z : z = m+delta := by simp [z,B]
          by_cases Q : (q || h d) = true
          · have R : (r || h e) = true → e = d → n < m := by
              rintro E rfl
              simp [r,D.2] at E
              omega
            by_cases de : d = e
            · have H := highExit c delta d m t a e n u (r || h e) (fun E => R E de.symm)
              simp only [X,Y,Z,Q]
              exact ⟨H.1,fun e => False.elim (H.2 e)⟩
            · have ne : compare d e ≠ .eq := fun E => de (Std.LawfulEqOrd.compare_eq_iff_eq.mp E)
              simp only [X,Y,Z,Q]
              constructor
              · cases E : compare d e <;> first | contradiction |
                  (cases V : (r || h e) <;> simp [line,List.compare_cons_cons,E])
              · intro eq
                exact False.elim (de (sameTag eq).1)
          · simp [X,Z,Q,line,B,show m+delta-(c+delta) = m-c by omega]
      simp only [liftAt,mark,render,List.compare_cons_cons]
      change (compare (line (c+delta) d z t (f || h d)) Y).then
        (compare (mark (c+delta) (push h d f) (liftAt b delta (push h d l) xs))
          (render a limit (push h e r) false ys)) =
        (compare X Y).then (compare (mark c (push h d q) xs)
          (render a limit (push h e r) false ys))
      rw [sign.1]
      cases E : compare X Y with
      | lt | gt => rfl
      | eq =>
        have G := Std.LawfulEqOrd.compare_eq_iff_eq.mp E
        obtain ⟨de,T⟩ := sameTag G
        subst e
        rw [samePush F,samePush (sign.2 G),← samePush T,ih]

def stopAt (w : Word) (v limit j : Nat) :=
  decide (v < j) && decide (level w j < limit)

def priorAt (w : Word) (v limit j : Nat) : Mask :=
  fun k => (before (depth w) j (depth w v + k)).any (stopAt w v limit)

theorem start (w : Word) (v limit : Nat) : priorAt w v limit v = clear := by
  funext k
  apply List.any_eq_false.mpr
  intro j hj
  have := beforeLt _ _ _ _ hj
  simp [stopAt]; omega

theorem advance (w : Word) (v limit j : Nat) (hd : depth w v ≤ depth w j) :
    priorAt w v limit (j+1) =
    push (priorAt w v limit j) (depth w j-depth w v) (stopAt w v limit j) := by
  funext k
  unfold priorAt push
  rw [beforeStep]
  by_cases a : depth w j < depth w v + k
  · simp [a,show depth w j-depth w v < k by omega,Nat.add_sub_of_le hd]
  · simp [a,show ¬depth w j-depth w v < k by omega]

def entry (w : Word) (v limit j : Nat) :=
  line (level w v) (depth w j-depth w v) (level w j) (colour w j)
    ((j :: bottom w j).any (stopAt w v limit))

theorem renderMap (w : Word) (v limit j n : Nat) (xs : List Nat)
    (hv : v ≤ j) (pre : xs <+: List.range' j n)
    (hd : ∀ k ∈ xs, depth w v ≤ depth w k) :
    xs.map (entry w v limit) =
      render (level w v) limit (priorAt w v limit j) (decide (v = j)) (xs.map (rel w v)) := by
  induction xs generalizing j n with
  | nil => rfl
  | cons k ks ih =>
    cases n with
    | zero => simp at pre
    | succ n =>
      rw [List.range'_succ,List.cons_prefix_cons] at pre
      obtain ⟨rfl,hp⟩ := pre
      have a := hd k (by simp)
      have b : (!decide (v = k) && decide (level w k < limit)) = stopAt w v limit k := by
        rcases Nat.eq_or_lt_of_le hv with rfl|e <;> simp [stopAt, *] <;> omega
      have c : priorAt w v limit k (depth w k-depth w v) =
          (bottom w k).any (stopAt w v limit) := by
        unfold priorAt
        rw [Nat.add_sub_of_le a]
        rfl
      have e := ih (k+1) n (by omega) hp (fun l h => hd l (by simp [h]))
      rw [advance w v limit k a] at e
      simp only [List.map_cons,e,rel,render,entry,List.any_cons,c,b,
        show decide (v = k+1) = false by simp; omega]

theorem interval (w : Word) (v : Nat) :
    subtree w v <+: List.range' v (w.length-v) ∧
    ∀ k ∈ subtree w v, depth w v ≤ depth w k := by
  constructor
  · unfold subtree
    rw [List.range_eq_range',List.drop_range']
    simp only [Nat.mul_one,Nat.zero_add]
    exact List.takeWhile_prefix _
  · intro j hj
    unfold subtree at hj
    have e := List.all_eq_true.mp List.all_takeWhile j hj
    simp at e
    rcases e with rfl|h <;> omega

theorem renderRead (w : Word) (v : Nat) (s : Bool) :
    read w v true s =
    render (level w v) (level w v + s.toNat) clear true (cells w v) := by
  obtain ⟨P,H⟩ := interval w v
  have e := renderMap w v (level w v + s.toNat) v _ _ (Nat.le_refl _) P H
  rw [start,decide_eq_true rfl] at e
  rw [cells,← e]
  unfold BM4CutWitness.read
  apply List.map_congr_left
  intro j _
  have E : (fun k => decide (v < k) &&
      (decide (level w k < level w v) || (s && level w k == level w v))) =
      stopAt w v (level w v + s.toNat) := by
    funext k
    cases s
    · simp [stopAt]
    · have R : (decide (level w k < level w v) || level w k == level w v) =
          decide (level w k < level w v + 1) := by
        apply Bool.eq_iff_iff.mpr
        simp; omega
      simp only [stopAt,R,Bool.toNat_true,Bool.true_and]
  simp only [entry,E,line]
  cases (j::bottom w j).any (stopAt w v (level w v+s.toNat)) <;> rfl

theorem minBound (f : Nat → Nat) (k : Nat) (xs : List Nat) (h : p ∈ minima f false k xs) :
    f p < k ∧ p ∈ xs := by
  induction xs generalizing k with
  | nil => simp [minima] at h
  | cons i xs ih =>
    rw [minima] at h
    split at h
    · rename_i L
      simp at L
      rcases List.mem_cons.mp h with rfl|e
      · exact ⟨L,List.mem_cons_self⟩
      have H := ih _ e
      exact ⟨Nat.lt_trans H.1 L,List.mem_cons_of_mem _ H.2⟩
    · exact ⟨(ih k h).1,List.mem_cons_of_mem _ (ih k h).2⟩

theorem earlier (P : p ∈ middle w v) : p < v :=
  beforeLt (depth w) v (depth w v) p (minBound _ _ _ P).2

theorem reduceBound (f : Nat → Nat) (k m : Nat) (xs : List Nat) (l : m ≤ k)
    (h : p ∈ minima f false k xs) (b : f p < m) : p ∈ minima f false m xs := by
  induction xs generalizing k with
  | nil => simp [minima] at h
  | cons i xs ih =>
    rw [minima] at h ⊢
    by_cases M : f i < m
    · have K : f i < k := by omega
      simpa [K,M] using h
    simp [M]
    split at h
    · rcases List.mem_cons.mp h with rfl|e
      · omega
      exact ih _ (by omega) e
    · exact ih k l h

theorem active (P : p ∈ middle w v) (J : v ≤ j) (K : depth w v ≤ d)
    (root : d = depth w v ↔ j = v)
    (H : ∀ i, v < i → i < j → depth w v < depth w i)
    (m : Nat) (init : j = v → m ≤ level w v) :
    p ∈ minima (level w) false m (before (depth w) j d) ↔
      level w p < m ∧ (before (depth w) j d).any (stopAt w v (level w p+1)) = false := by
  have B : level w p < level w v := (minBound _ _ _ P).1
  have E := earlier P
  induction j generalizing d m with
  | zero => omega
  | succ j ih =>
    by_cases V : j+1 = v
    · have L := init V
      rw [root.mpr V,V]
      have N : (bottom w v).any (stopAt w v (level w p+1)) = false := by
        apply List.any_eq_false.mpr
        intro i l
        have := beforeLt (depth w) v (depth w v) i l
        simp [stopAt]; omega
      exact ⟨fun h => ⟨(minBound _ _ _ h).1,N⟩,fun h => reduceBound _ _ _ _ L P h.1⟩
    rw [beforeStep]
    split
    · have D : depth w v ≤ depth w j ∧ (depth w j = depth w v ↔ j = v) := by
        rcases Nat.eq_or_lt_of_le (show v ≤ j by omega) with rfl|a
        · simp
        · have := H _ a (by omega)
          omega
      have R := ih (by omega) D.1 D.2 (fun i a k => H i a (by omega))
      rw [minima,List.any_cons]
      split
      · rename_i M
        simp at M
        have S := R (level w j) (fun e => by rw [e]; omega)
        rw [List.mem_cons,propext S]
        simp [stopAt,show p ≠ j by omega]
        have : j = v → level w p < level w j := fun e => e.symm ▸ B
        constructor
        · rintro ⟨L,Q⟩; exact ⟨by omega,by omega,Q⟩
        · rintro ⟨_,L,Q⟩; exact ⟨by omega,Q⟩
      · rename_i M
        simp at M
        have S := R m (fun e => by rw [e] at M; omega)
        rw [propext S]
        simp [stopAt]
        omega
    · rename_i l
      have T : j ≠ v := by intro e; rw [e] at l; omega
      exact ih (by omega) K (by omega) (fun i a k => H i a (by omega))
        m (by omega)

theorem stays (P : p ∈ bottom w v) (J : v ≤ j) (K : depth w v ≤ d)
    (root : d = depth w v ↔ j = v)
    (H : ∀ i, v < i → i < j → depth w v < depth w i) :
    p ∈ before (depth w) j d := by
  induction j generalizing d with
  | zero =>
    have := beforeLt (depth w) v (depth w v) p P
    omega
  | succ j ih =>
    by_cases V : j+1 = v
    · rw [root.mpr V,V]
      exact P
    rw [beforeStep]
    split
    · have D : depth w v ≤ depth w j ∧ (depth w j = depth w v ↔ j = v) := by
        rcases Nat.eq_or_lt_of_le (show v ≤ j by omega) with rfl|a
        · simp
        · have := H _ a (by omega)
          omega
      exact List.mem_cons_of_mem _ (ih (by omega) D.1 D.2 (fun i a k => H i a (by omega)))
    · rename_i l
      have T : j ≠ v := by intro e; rw [e] at l; omega
      exact ih (by omega) K (by omega) (fun i a k => H i a (by omega))

-- Use the two native membership tests of expandTop, before
-- pruning the restored last leaf. Offsets can be independent.
def translated (w : Word) (p off delta i : Nat) : Column :=
  (depth w i + if i == p || (bottom w i).contains p then off else 0,
   level w i + if i == p || (middle w i).contains p then delta else 0,
   colour w i)

def localCol (w : Word) (p v off delta j : Nat) : Column :=
  let x := translated w p off delta j
  (x.1 - (translated w p off delta v).1,x.2)

theorem lifted (P : p ∈ middle w v) (off delta j n : Nat) (xs : List Nat)
    (J : v ≤ j) (pre : xs <+: List.range' j n)
    (H : ∀ i, v < i → i < j → depth w v < depth w i)
    (D : ∀ i ∈ xs, i = v ∨ depth w v < depth w i) :
    xs.map (localCol w p v off delta) =
      liftAt (level w p) delta (priorAt w v (level w p+1) j) (xs.map (rel w v)) := by
  induction xs generalizing j n with
  | nil => rfl
  | cons i xs ih =>
    cases n with
    | zero => simp at pre
    | succ n =>
      rw [List.range'_succ,List.cons_prefix_cons] at pre
      obtain ⟨rfl,hp⟩ := pre
      have B : p ∈ bottom w v := (minBound _ _ _ P).2
      have E := earlier P
      have L := D i List.mem_cons_self
      have K : depth w v ≤ depth w i ∧ (depth w i = depth w v ↔ i = v) := by
        rcases L with rfl|h
        · simp
        · have : i ≠ v := by rintro rfl; omega
          omega
      have M := active P J K.1 K.2 H (level w i) (fun e => by rw [e]; omega)
      have I : p ∈ bottom w i := stays B J K.1 K.2 H
      have T := ih (i+1) n (by omega) hp (by
        intro x a b
        by_cases e : x = i
        · subst x; exact L.resolve_left (by omega)
        · exact H _ a (by omega))
        (fun x hx => D x (List.mem_cons_of_mem _ hx))
      have S : stopAt w v (level w p+1) i = decide (level w i ≤ level w p) := by
        have := (minBound _ _ _ P).1
        apply Bool.eq_iff_iff.mpr
        simp [stopAt]
        by_cases e : i = v
        · subst i; omega
        · omega
      rw [advance w v _ i K.1,S] at T
      have R : ((i == p || (middle w i).contains p) =
          !(decide (level w i ≤ level w p) ||
            priorAt w v (level w p+1) i (depth w i-depth w v))) := by
        change p ∈ middle w i ↔ _ at M
        apply Bool.eq_iff_iff.mpr
        simp only [priorAt,Nat.add_sub_of_le K.1,Bool.or_eq_true,beq_iff_eq,
          List.contains_iff_mem,M,Bool.not_eq_true',Bool.or_eq_false_iff,
          decide_eq_false_iff_not]
        have ne : i ≠ p := by omega
        simp [ne]
      rw [List.map_cons,List.map_cons,liftAt,T]
      congr 1
      unfold localCol translated rel
      rw [R]
      generalize (decide (level w i ≤ level w p) || priorAt w v (level w p+1) i (depth w i-depth w v)) = test
      cases test <;> simp [B,I,show depth w i+off-(depth w v+off) = depth w i-depth w v by omega]

def restored (w : Word) (p v off delta : Nat) :=
  mark (level w v+delta) clear ((subtree w v).map (localCol w p v off delta))

theorem restoredSign (w : Word) (p v u off delta : Nat) (s : Bool)
    (P : p ∈ middle w v) (A : level w u ≤ level w p) :
    compare (restored w p v off delta) (read w u true s) =
      compare (read w v true false) (read w u true s) := by
  obtain ⟨pre,_⟩ := interval w v
  have E := lifted P off delta v _ _ (Nat.le_refl _) pre (by intros; omega)
    (fun i hi => by
      unfold subtree at hi
      have L := List.all_eq_true.mp List.all_takeWhile i hi
      simpa using L)
  rw [start] at E
  have L : level w u+s.toNat ≤ level w p+1 := by cases s <;> simp <;> omega
  rw [restored,E,normRead,renderRead w u s]
  exact cross _ _ _ _ (minBound _ _ _ P).1 _ L _ _ _ _

theorem markLength (c : Nat) (h : Mask) (xs : Word) :
    (mark c h xs).length = xs.length := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d,m,t⟩ := x
    rw [mark,List.length_cons,List.length_cons,ih]

theorem short (P : p ∈ middle w v) (off delta : Nat) (u : Nat) (U : u < p)
    (V : v < w.length) : (restored w p v off delta).length < w.length-1-u := by
  have L := (interval w v).1.length_le
  rw [List.length_range'] at L
  rw [restored,markLength,List.length_map]
  have := earlier P
  omega

theorem keepRight (x y z : Key) (n : Nat) (h : x.length < n)
    (fixed : y.take n = z.take n) (old : compare x y = .lt) :
    compare x z = .lt := by
  induction n generalizing x y z with
  | zero => omega
  | succ n ih =>
    cases y with
    | nil => cases x <;> contradiction
    | cons b y =>
      cases z with
      | nil => contradiction
      | cons c z =>
        rw [List.take_succ_cons,List.take_succ_cons,List.cons.injEq] at fixed
        obtain ⟨rfl,F⟩ := fixed
        cases x with
        | nil => rfl
        | cons a x =>
          rw [List.compare_cons_cons] at old ⊢
          rw [List.length_cons] at h
          cases E : compare a b <;> rw [E] at old
          · rfl
          · exact ih x y z (by omega) F old
          · contradiction

theorem outside (P : p ∈ middle w v) (off delta u : Nat) (s : Bool)
    (U : u < p) (V : v < w.length) (A : level w u ≤ level w p)
    (G : BM4CutWitness.guard w v u s = true) (x y : Key)
    (left : (compare x (restored w p v off delta)).isLE)
    (right : (read w u true s).take (w.length-1-u) = y.take (w.length-1-u)) :
    compare x y = .lt := by
  have H := (minBound _ _ _ P).1
  have L : level w u < level w v := by omega
  simp [BM4CutWitness.guard,L] at G
  have R := keepRight _ _ _ _ (short P off delta u U V) right
    (by rwa [restoredSign w p v u off delta s P A])
  rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp left with e|e
  · exact Std.TransCmp.lt_trans e R
  · rwa [Std.LawfulEqOrd.compare_eq_iff_eq.mp e]

#print axioms restoredSign
#print axioms outside

open BM4Support.Prune

theorem increase (f : Nat → Nat) (k m : Nat) (xs : List Nat) (l : k ≤ m)
    (h : p ∈ minima f false k xs) : p ∈ minima f false m xs := by
  induction xs generalizing k m with
  | nil => simp [minima] at h
  | cons i xs ih =>
    rw [minima] at h ⊢
    by_cases M : f i < k
    · have K : f i < m := by omega
      simpa [K,M] using h
    simp [M] at h
    split
    · exact List.mem_cons_of_mem _ (ih _ _ (by omega) h)
    · exact ih _ _ l h

-- A column strictly between a pivot and the cut belongs to
-- the bottom subtree even when it is on a side branch.
theorem between {z : Nat} (P : p ∈ bottom w z) (lo : p < i) (hi : i ≤ z) :
    p ∈ bottom w i := by
  by_cases e : i = z
  · subst i; exact P
  suffices ∀ n k, i < n → p ∈ before (depth w) n k →
      p ∈ before (depth w) i (depth w i) from this z _ (by omega) P
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro k h mem
    rw [beforeStep] at mem
    split at mem
    · rcases List.mem_cons.mp mem with e|m
      · omega
      by_cases I : i = n
      · subst i; exact m
      exact ih _ (by omega) m
    · rename_i D
      by_cases I : i = n
      · subst i
        exact increase (depth w) k (depth w n) _ (by omega) mem
      exact ih _ (by omega) mem

def slice (w : Word) (v i n : Nat) (F : Nat → Column) :=
  ((List.range' i n).takeWhile fun j => j == v || depth w v < depth w j).map F

theorem whole (w : Word) (v : Nat) (F : Nat → Column) :
    (subtree w v).map F = slice w v v (w.length-v) F := by
  unfold subtree slice
  rw [List.range_eq_range',List.drop_range']
  simp

theorem colourLess (b d m t u : Nat) (lt : t < u) (h : Mask) (xs ys : Word) :
    (compare (mark b h ((d,m,t)::xs)) (mark b h ((d,m,u)::ys))).isLE := by
  rw [mark,mark,List.compare_cons_cons]
  split <;> simp [List.compare_cons_cons,Nat.compare_eq_lt.mpr lt]

-- Match the two interval tests up to the last leaf. At the
-- replacement point the new suffix may have arbitrary length.
theorem sliceBound (w y : Word) (v r b i n count : Nat) (F : Nat → Column)
    (len : n ≤ count)
    (test : ∀ j, i ≤ j → j ≤ i+n → j < i+count →
      (r+j == r+v || depth y (r+v) < depth y (r+j)) =
      (j == v || depth w v < depth w j))
    (eq : ∀ j, i ≤ j → j < i+n → rel y (r+v) (r+j) = F j)
    (last : n < count →
      ∃ d m t u, rel y (r+v) (r+(i+n)) = (d,m,t) ∧ F (i+n) = (d,m,u) ∧ t < u)
    (h : Mask) :
    (compare (mark b h (slice y (r+v) (r+i) count (rel y (r+v))))
      (mark b h (slice w v i (n+1) F))).isLE := by
  induction n generalizing i count h with
  | zero =>
    cases count with
    | zero =>
      have T (xs : Word) : (compare ([] : Key) (mark b h xs)).isLE := by cases xs <;> rfl
      exact T _
    | succ k =>
      obtain ⟨d,m,t,u,L,R,G⟩ := last (by omega)
      simp only [Nat.add_zero] at L R
      simp only [slice,List.range'_succ,List.takeWhile_cons,test i (by omega) (by omega) (by omega)]
      split
      · rw [List.map_cons,List.map_cons,L,R]
        exact colourLess _ _ _ _ _ G _ _ _
      · rfl
  | succ n ih =>
    cases count with
    | zero => omega
    | succ k =>
      have I := ih (i+1) k (by omega) (fun j a l b => test j (by omega) (by omega) (by omega))
        (fun j a l => eq j (by omega) (by omega)) (fun l => by
          rw [show i+1+n = i+n.succ by omega]
          exact last (by omega))
      unfold slice at I ⊢
      rw [List.range'_succ,List.range'_succ (s:=i),List.takeWhile_cons,List.takeWhile_cons,
        test i (by omega) (by omega) (by omega)]
      split
      · rw [List.map_cons,List.map_cons,eq i (by omega) (by omega),Nat.add_assoc r i 1]
        obtain ⟨d,m,t⟩ := F i
        rw [mark,mark,List.compare_cons_cons,Std.compare_self,Ordering.eq_then]
        exact I _
      · rfl

variable {q k z : Nat} {y : Word}

def block (p z : Nat) (F : Nat → Nat → Column) (k : Nat) :=
  (List.range (z-p)).map fun j => F k (p+j)

theorem blocksLen (p z q : Nat) (F : Nat → Nat → Column) :
    ((List.range q).flatMap (block p z F)).length = q*(z-p) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp [block]

theorem blocksAt (F : Nat → Nat → Column) (K : k < q) (L : p ≤ i) (H : i < z)
    (len : k*(z-p)+i-p < ((List.range q).flatMap (block p z F)).length) :
    ((List.range q).flatMap (block p z F))[k*(z-p)+i-p] = F k i := by
  induction q with
  | zero => omega
  | succ q ih =>
    revert len
    rw [List.range_succ,List.flatMap_append]
    intro len
    by_cases E : k = q
    · subst k
      rw [List.getElem_append_right (by rw [blocksLen]; omega)]
      simp only [blocksLen]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,block,List.getElem_map,
        List.getElem_range]
      congr 1
      omega
    · have h : k*(z-p)+i-p < ((List.range q).flatMap (block p z F)).length := by
        have := Nat.mul_le_mul_right (z-p) (show k+1 ≤ q by omega)
        rw [Nat.succ_mul] at this
        rw [blocksLen]
        omega
      rw [List.getElem_append_left h]
      exact ih (by omega) h

def produce (w : Word) (p z k : Nat) :=
  translated w p (k*(depth w z-depth w p)) (k*(level w z-level w p))

structure Cut (w y : Word) (p z q : Nat) : Prop where
  endAt : w.length = z+1
  topAt : (top w z).head? = some p
  output : expandTop w q = some y

namespace Cut
variable (T : Cut w y p z q)
include T

theorem data :
    p ∈ middle w z ∧ p ∈ bottom w z ∧ p < z ∧ colour w p < colour w z := by
  have P : p ∈ top w z := List.mem_of_mem_head? T.topAt
  have M : p ∈ middle w z := (minBound _ _ _ P).2
  exact ⟨M,(minBound _ _ _ M).2,earlier M,(minBound _ _ _ P).1⟩

theorem word :
    y = w.take p ++ (List.range (q+1)).flatMap (block p z (produce w p z)) := by
  have H := T.output
  unfold expandTop at H
  dsimp only at H
  rw [T.endAt,Nat.add_sub_cancel,T.topAt] at H
  exact (Option.some.inj H).symm

theorem length : y.length = p+(q+1)*(z-p) := by
  have := T.data.2.2.1
  rw [T.word,List.length_append,List.length_take,blocksLen,T.endAt,Nat.min_eq_left (by omega)]

theorem full (K : k ≤ q) : k*(z-p)+z ≤ y.length := by
  have := T.data.2.2.1
  have L := Nat.mul_le_mul_right (z-p) (Nat.succ_le_succ K)
  simp only [Nat.succ_mul] at L
  rw [T.length,Nat.succ_mul]
  omega

theorem atCopy (K : k ≤ q) (L : p ≤ i) (H : i < z) :
    col y (k*(z-p)+i) = produce w p z k i := by
  have F := T.full K
  have D := T.endAt
  rw [T.word,atCol (by rw [← T.word]; omega),List.getElem_append_right (by rw [List.length_take]; omega)]
  simp only [List.length_take,Nat.min_eq_left (show p ≤ w.length by omega)]
  apply blocksAt _ (by omega) L H

theorem retained : y.take z = w.take z := by
  have l := T.data.2.2.1
  have E : block p z (produce w p z) 0 = (List.range (z-p)).map (fun j => col w (p+j)) := by
    simp [block,produce,translated,col]
  rw [T.word,List.range_succ_eq_map,List.flatMap_cons,← List.append_assoc,E,
    firstBlock (by omega) (by rw [T.endAt]; omega)]
  have L : (w.take z).length = z := by rw [List.length_take,T.endAt]; omega
  rw [List.take_append_of_le_length (by omega),List.take_take,Nat.min_self]

theorem attachment (K : k ≤ q) (L : k*(z-p)+z < y.length) :
    col y (k*(z-p)+z) =
      (depth w z+k*(depth w z-depth w p),level w z+k*(level w z-level w p),colour w p) := by
  obtain ⟨M,B,H,_⟩ := T.data
  have D := (minBound _ _ _ B).1
  have A := (minBound _ _ _ M).1
  have N : k+1 ≤ q := by
    by_cases E : k = q
    · subst k; rw [T.length,Nat.succ_mul] at L; omega
    · omega
  have R := T.atCopy N (Nat.le_refl p) H
  rw [show (k+1)*(z-p)+p = k*(z-p)+z by rw [Nat.succ_mul]; omega] at R
  rw [R]
  simp [produce,translated,Nat.succ_mul]
  omega

theorem depthCopy (K : k ≤ q) (L : p < i) (J : i ≤ z) (F : k*(z-p)+i < y.length) :
    depth y (k*(z-p)+i) = depth w i+k*(depth w z-depth w p) := by
  change (col y _).1 = _
  rcases Nat.eq_or_lt_of_le J with rfl|e
  · rw [T.attachment K F]
  · have B := between T.data.2.1 L J
    rw [T.atCopy K (Nat.le_of_lt L) e]
    simp [produce,translated,B]

theorem leftBound (K : k ≤ q) (P : p ∈ middle w v) (V : v < z) :
    (compare (read y (k*(z-p)+v) true false)
      (restored w p v (k*(depth w z-depth w p)) (k*(level w z-level w p)))).isLE := by
  have F := T.full K
  have L := earlier P
  have D := T.depthCopy K L (Nat.le_of_lt V) (by omega)
  have A := T.atCopy K (Nat.le_of_lt L) V
  have B : level y (k*(z-p)+v) = level w v+k*(level w z-level w p) := by
    change (col y _).2.1 = _
    rw [A]
    simp [produce,translated,P]
  rw [normRead,cells,whole,restored,whole,B,show w.length-v = z-v+1 by rw [T.endAt]; omega]
  apply sliceBound
  · omega
  · intro j l h t
    rw [T.depthCopy (i:=j) K (by omega) (by omega) (by omega),D]
    apply Bool.eq_iff_iff.mpr; simp
  · intro j l h
    have X := T.atCopy K (show p ≤ j by omega) (by omega)
    change ((col y _).1-(col y _).1,(col y _).2) = _
    rw [A,X]
    rfl
  · intro h
    rw [show v+(z-v) = z by omega]
    have X := T.attachment K (by omega)
    obtain ⟨M,R,_,C⟩ := T.data
    refine ⟨depth w z+k*(depth w z-depth w p)-(depth w v+k*(depth w z-depth w p)),
      level w z+k*(level w z-level w p),_,_,?_,?_,C⟩
    · unfold rel
      simp only [col,Prod.mk.injEq] at X
      rw [X.1,X.2.1,X.2.2,D]
    · have Q : p ∈ bottom w v := (minBound _ _ _ P).2
      simp [localCol,translated,Q,R,M]

theorem callerGuard (K : k ≤ q) (P : p ∈ middle w v) (V : v < z)
    (u : Nat) (s : Bool) (U : u < p) (A : level w u ≤ level w p)
    (G : BM4CutWitness.guard w v u s = true) :
    BM4CutWitness.guard y (k*(z-p)+v) u s = true := by
  have L := earlier P
  have F := T.full K
  have H := T.endAt
  have B : level y u = level w u := by
    rw [← levelEq y (show u < z by omega),T.retained,levelEq w (by omega)]
  have C : level y u < level y (k*(z-p)+v) := by
    rw [B]
    change level w u < (col y _).2.1
    rw [T.atCopy K (Nat.le_of_lt L) V]
    have := (minBound _ _ _ P).1
    simp [produce,translated,P]
    omega
  simp only [BM4CutWitness.guard,C,decide_true,beq_iff_eq]
  apply outside P _ _ u s U (by omega) A G _ _ (T.leftBound K P V)
  rw [H,Nat.add_sub_cancel,← readEq w (show u < z by omega),
    ← readEq y (show u < z by omega),T.retained]

#print axioms callerGuard
end Cut

theorem pivotPath {v : Nat} (P : p ∈ middle w v) :
    ∃ xs, weak w v = xs ++ p :: weak w p ∧ ∀ i ∈ xs, p < i := by
  have K : ((weak w v = [] ∧ middle w v = []) ∨ ∃ j, weak w v = j::weak w j ∧
      ((level w j = level w v ∧ middle w v = middle w j) ∨
       (level w j < level w v ∧ middle w v = j::middle w j))) :=
    paired w _ _ (links w v _)
  rcases K with ⟨_,m⟩|⟨j,W,M⟩
  · simp [m] at P
  have L : j < v := scanLt w v true j (by change j ∈ weak w v; rw [W]; simp)
  have extend (H : p ∈ middle w j) :
      ∃ xs, weak w v = xs ++ p :: weak w p ∧ ∀ i ∈ xs, p < i := by
    obtain ⟨xs,X,B⟩ := pivotPath H
    exact ⟨j::xs,by rw [W,X,List.cons_append],by simp [earlier H]; exact B⟩
  rcases M with ⟨_,m⟩|⟨_,m⟩
  · exact extend (by rwa [← m])
  rw [m] at P
  rcases List.mem_cons.mp P with rfl|e
  · exact ⟨[],W,by simp⟩
  · exact extend e
termination_by v

theorem weakLevel (f : Nat → Nat) (m : Nat) (xs : List Nat) (h : i ∈ minima f true m xs) :
    f i ≤ m := by
  induction xs generalizing m with
  | nil => simp [minima] at h
  | cons j xs ih =>
    rw [minima] at h
    split at h
    · rename_i e
      simp at e
      rcases List.mem_cons.mp h with rfl|h
      · omega
      · have := ih _ h
        omega
    · exact ih m h

theorem resume {u : Nat} (P : p ∈ middle w v) (U : u < p) (S : caller w v = some u) :
    level w u ≤ level w p ∧ colour w v < colour w p ∧
    (weak w p).find? (fun i => decide (colour w i ≤ colour w v)) = some u := by
  obtain ⟨xs,E,B⟩ := pivotPath P
  change (weak w v).find? _ = some u at S
  rw [E,List.find?_append] at S
  cases F : xs.find? (fun i => decide (colour w i ≤ colour w v)) with
  | some i =>
    rw [F] at S
    have := B i (List.mem_of_find?_eq_some F)
    have : i = u := Option.some.inj S
    omega
  | none =>
    rw [F] at S
    by_cases C : colour w p ≤ colour w v
    · simp [C] at S
      omega
    · simp [C] at S
      exact ⟨weakLevel _ _ _ (List.mem_of_find?_eq_some S),by omega,S⟩

theorem outsideCaller {u : Nat} {s : Bool} (T : Cut w y p z q) (K : k ≤ q)
    (ok : accepted w s = true) (V : v < z) (P : p ∈ middle w v)
    (U : u < p) (S : caller w v = some u) (E : colour w u = colour w v) :
    BM4CutWitness.guard y (k*(z-p)+v) u s = true := by
  have H := T.endAt
  have C := List.all_eq_true.mp ok v (List.mem_range.mpr (by omega))
  unfold checkAt at C
  simp only [Bool.and_eq_true] at C
  have G := C.2
  apply T.callerGuard K P V u s U (resume P U S).1
  unfold caller at S
  simpa [S,E] using G

#print axioms outsideCaller

-- A scan just before column j, with an explicit depth, running
-- level and colour threshold. The column at j need not exist.
def seek (w : Word) (j d m t : Nat) :=
  (minima (level w) true m (before (depth w) j d)).find?
    (fun x => decide (colour w x ≤ t))

theorem seekStep (w : Word) (j d m t : Nat) :
    seek w (j+1) d m t =
      if depth w j < d then
        if level w j ≤ m then
          if colour w j ≤ t then some j
          else seek w j (depth w j) (level w j) t
        else seek w j (depth w j) m t
      else seek w j d m t := by
  unfold seek
  rw [beforeStep]
  split
  · have E : (decide (level w j < m) || (true && level w j == m)) = true ↔ level w j ≤ m := by
      simp; omega
    simp only [minima,E]
    split
    · by_cases H : colour w j ≤ t <;> simp [H]
    · rfl
  · rfl

namespace Cut
variable {u t : Nat} (T : Cut w y p z q)
include T

theorem coords (K : k ≤ q) (L : p ≤ i) (J : i < z) (M : i = p ∨ p ∈ middle w i) :
    depth y (k*(z-p)+i) = depth w i+k*(depth w z-depth w p) ∧
    level y (k*(z-p)+i) = level w i+k*(level w z-level w p) ∧
    colour y (k*(z-p)+i) = colour w i := by
  have B : i = p ∨ p ∈ bottom w i := M.imp_right fun h => (minBound _ _ _ h).2
  have E := T.atCopy K L J
  simpa [col,produce,translated,B,M] using E

def move (p r i : Nat) := if i < p then i else r+i

omit T in
theorem fixed (w : Word) (p r t : Nat) :
    (seek w p (depth w p) (level w p) t).map (move p r) =
    seek w p (depth w p) (level w p) t := by
  cases E : seek w p (depth w p) (level w p) t with
  | none => rfl
  | some i =>
    have H := scanLt w p true i (List.mem_of_find?_eq_some E)
    simp [move,H]

theorem through (K : k ≤ q) (j d m : Nat) (J : p < j) (Z : j ≤ z)
    (P : p ∈ minima (level w) false m (before (depth w) j d))
    (base : t < colour w p →
      seek y (k*(z-p)+p) (depth w p+k*(depth w z-depth w p))
      (level w p+k*(level w z-level w p)) t = seek w p (depth w p) (level w p) t) :
    seek y (k*(z-p)+j) (d+k*(depth w z-depth w p))
      (m+k*(level w z-level w p)) t = (seek w j d m t).map (move p (k*(z-p))) := by
  induction j generalizing d m with
  | zero => omega
  | succ j ih =>
    rw [seekStep w]
    rw [← Nat.add_assoc,seekStep]
    rw [beforeStep] at P
    by_cases D : depth w j < d
    · rw [ite_eq_left D] at P ⊢
      have A : j = p ∨ p ∈ middle w j := by
        by_cases e : j = p
        · exact .inl e
        right
        rw [minima] at P
        split at P
        · exact (List.mem_cons.mp P).resolve_left (Ne.symm e)
        · rename_i h
          simp at h
          exact increase _ _ _ _ (by omega) P
      obtain ⟨Y,L,C⟩ := T.coords K (show p ≤ j by omega) (by omega) A
      rw [Y,L,C,ite_eq_left (by omega)]
      by_cases W : level w j ≤ m
      · rw [ite_eq_left W]
        rw [ite_eq_left (by omega)]
        by_cases R : colour w j ≤ t
        · simp [R,move,show ¬j < p by omega]

        rw [ite_eq_right R,ite_eq_right R]
        rcases A with rfl|a
        · rw [base (Nat.lt_of_not_ge R),fixed]
        · exact ih _ _ (earlier a) (by omega) a
      · rw [ite_eq_right W]
        rw [ite_eq_right (by omega)]
        simp [minima,show ¬level w j < m by omega] at P
        exact ih _ _ (beforeLt _ _ _ _ (minBound _ _ _ P).2) (by omega) P
    · rw [ite_eq_right D] at P ⊢
      have R := beforeLt (depth w) j d p (minBound _ _ _ P).2
      have Y := T.depthCopy (i:=j) K R (by omega) (by have := T.full K; omega)
      rw [Y,ite_eq_right (by omega)]
      exact ih _ _ R (by omega) P

theorem oldPath :
    weak y p = weak w p := by
  have H := T.data.2.2.1
  unfold weak
  rw [← scanEq y H true,T.retained,scanEq w H true]

theorem pivotSeek (K : k ≤ q) {s : Bool} (ok : accepted w s = true)
    (L : t < colour w p) :
    seek y (k*(z-p)+p) (depth w p+k*(depth w z-depth w p))
      (level w p+k*(level w z-level w p)) t = seek w p (depth w p) (level w p) t := by
  obtain ⟨M,B,H,C⟩ := T.data
  induction k with
  | zero =>
    have D := T.coords K (Nat.le_refl p) H (.inl rfl)
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at D ⊢
    conv => lhs; rw [← D.1,← D.2.1]
    change (weak y p).find? _ = seek w p (depth w p) (level w p) t
    rw [T.oldPath]
    apply findEq
    intro i hi
    have I : i < z := Nat.lt_trans (scanLt w p true i hi) H
    rw [← colourEq y I,T.retained,colourEq w I]
  | succ k ih =>
    have E : seek w z (depth w z) (level w z) t = seek w p (depth w p) (level w p) t := by
      have W := T.endAt
      obtain ⟨_,xs,X,G⟩ := passage ok (show z < w.length by omega)
        (Nat.le_refl _) T.topAt
      have F : xs.find? (fun i => decide (colour w i ≤ t)) = none := by
        apply List.find?_eq_none.mpr
        intro i hi
        have := G i hi
        simp; omega
      change (weak w z).find? _ = seek w p (depth w p) (level w p) t
      rw [X,List.find?_append,F]
      simp [Nat.not_le_of_lt L,seek,weak,bottom,before]
    have R := T.through (t:=t) (k:=k) (by omega) z _ _ H (Nat.le_refl _) M (fun _ => ih (by omega))
    rw [E,fixed] at R
    have D := (minBound _ _ _ B).1
    have A := (minBound _ _ _ M).1
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,
        show k*(z-p)+(z-p)+p = k*(z-p)+z by omega,
        show depth w p+(k*(depth w z-depth w p)+(depth w z-depth w p)) =
          depth w z+k*(depth w z-depth w p) by omega,
        show level w p+(k*(level w z-level w p)+(level w z-level w p)) =
          level w z+k*(level w z-level w p) by omega]
    exact R

/-- Exact transport of the second scan for any proper active node. -/
theorem selected (K : k ≤ q) {s : Bool} (ok : accepted w s = true)
    (V : v < z) (P : p ∈ middle w v) :
    caller y (k*(z-p)+v) = (caller w v).map (move p (k*(z-p))) := by

  obtain ⟨D,M,C⟩ := T.coords K (Nat.le_of_lt (earlier P)) V (.inr P)
  unfold caller bottom
  rw [D,M,C]
  exact T.through K v _ _ (earlier P) (Nat.le_of_lt V) P (fun L => T.pivotSeek K ok L)

theorem outsideIff (K : k ≤ q) {s : Bool} (ok : accepted w s = true)
    (V : v < z) (P : p ∈ middle w v) (U : u < p) :
    caller y (k*(z-p)+v) = some u ↔ caller w v = some u := by
  rw [T.selected K ok V P]
  cases caller w v with
  | none => simp
  | some i =>
    by_cases h : i < p
    · simp [move,h]
    · simp [move,h]; omega

/-- The selected outside caller and its guard survive in every copy. -/
theorem crossing (K : k ≤ q) {s : Bool} (ok : accepted w s = true)
    (V : v < z) (P : p ∈ middle w v) (U : u < p) (S : caller w v = some u) :
    caller y (k*(z-p)+v) = some u ∧
    (colour y u = colour y (k*(z-p)+v) →
      BM4CutWitness.guard y (k*(z-p)+v) u s = true) := by
  refine ⟨(T.outsideIff K ok V P U).mpr S,?_⟩
  have I : u < z := by have := earlier P; omega
  have D := T.coords K (Nat.le_of_lt (earlier P)) V (.inr P)
  rw [D.2.2,← colourEq y I,T.retained,colourEq w I]
  exact outsideCaller T K ok V P U S

#print axioms selected
#print axioms crossing
end Cut
end BM4Names.Cross

namespace BM4Names.Cross.Example
open BM4CutWitness BM4Scan

def sourceWord : Word := [(0,0,0),(1,1,1),(2,2,2),(3,3,0),(4,2,0),(2,2,2)]
def outputWord := (expandTop sourceWord 2).getD []

theorem highExitExample :
    accepted sourceWord true = true ∧ Cut sourceWord outputWord 1 5 2 ∧
    1 ∈ middle sourceWord 3 ∧ caller sourceWord 3 = some 0 ∧
    caller outputWord 11 = some 0 ∧
    read sourceWord 3 true false = [[0,1,0,0],[1,0,2,0]] ∧
    read outputWord 11 true false = [[0,1,0,0],[1,0,4,0]] ∧
    BM4CutWitness.guard outputWord 11 0 true = true := by
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩ <;> decide +kernel

#print axioms highExitExample
end BM4Names.Cross.Example

namespace BM4Names.Cross.Cut
open BM4CutWitness BM4Scan BM4Support.Prune
variable {w y : Word} {p z q k : Nat}

theorem preceding (T : Cut w y p z q) (K : k+1 ≤ q) {s : Bool}
    (ok : accepted w s = true) :
    caller y ((k+1)*(z-p)+p) = some (k*(z-p)+p) := by
  obtain ⟨M,B,H,_⟩ := T.data
  have E : seek w z (depth w z) (level w z) (colour w p) = some p :=
    (pivot ok (show z < w.length by rw [T.endAt]; omega) T.topAt).2
  have R := T.through (t:=colour w p) (k:=k) (by omega) z _ _ H (Nat.le_refl _) M
    (by intro h; omega)
  rw [E,Option.map_some,move,ite_eq_right (by omega)] at R
  obtain ⟨D,L,C⟩ := T.coords K (Nat.le_refl p) H (.inl rfl)
  have A := (minBound _ _ _ M).1
  have G := (minBound _ _ _ B).1
  unfold caller bottom
  rw [D,L,C,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,
      show k*(z-p)+(z-p)+p = k*(z-p)+z by omega,
      show depth w p+(k*(depth w z-depth w p)+(depth w z-depth w p)) =
        depth w z+k*(depth w z-depth w p) by omega,
      show level w p+(k*(level w z-level w p)+(level w z-level w p)) =
        level w z+k*(level w z-level w p) by omega]
  exact R

#print axioms preceding
end BM4Names.Cross.Cut

namespace BM4Names.Cross.Cut
open BM4CutWitness BM4Scan BM4Support.Prune
variable {w y : Word} {p z q k j m i d r a : Nat}

-- No exit on the path strictly between the base and the
-- hypothetical next column of depth d at position j.
def clean (y : Word) (r a j d : Nat) :=
  (before (depth y) j d).any (stopAt y r a) = false

theorem cleanStep (y : Word) (r a j d : Nat) :
    clean y r a (j+1) d ↔
      if depth y j < d then
        (r < j → a ≤ level y j) ∧ clean y r a j (depth y j)
      else clean y r a j d := by
  unfold clean
  rw [beforeStep]
  split <;> simp [stopAt]

theorem cleanStart (y : Word) (r a d : Nat) : clean y r a r d := by
  apply List.any_eq_false.mpr
  intro i h
  have := beforeLt (depth y) r d i h
  simp [stopAt]; omega

variable (T : Cut w y p z q)
include T

theorem deep (P : p < i) (I : i ≤ z) : depth w p < depth w i :=
  (minBound _ _ _ (between T.data.2.1 P I)).1

theorem rawLevel (K : k ≤ q) (L : p < i) (I : i < z) (N : p ∉ middle w i) :
    level y (k*(z-p)+i) = level w i := by
  change (col y _).2.1 = _
  rw [T.atCopy K (Nat.le_of_lt L) I]
  simp [produce,translated,N,show i ≠ p by omega]

-- The root may be in an earlier block. Its threshold a can
-- describe either normalization. It must exclude level b.
structure Window (w y : Word) (p z k r a : Nat) : Prop where
  start : r ≤ k*(z-p)+p
  high : level w p < a
  limit : a ≤ level w p+k*(level w z-level w p)+1
  later : r < k*(z-p)+p → a ≤ level w p+k*(level w z-level w p)
  path : clean y r a (k*(z-p)+p) (depth w p+k*(depth w z-depth w p))

theorem inside (K : k ≤ q) (W : Window w y p z k r a)
    (J : p < j) (Z : j ≤ z) (D : depth w p < d) (m : Nat) :
    p ∈ minima (level w) false m (before (depth w) j d) ↔
    level w p < m ∧ clean y r a (k*(z-p)+j) (d+k*(depth w z-depth w p)) := by
  have R := W.start
  have A := W.high
  have B := W.limit
  induction j generalizing d m with
  | zero => omega
  | succ j ih =>
    rw [beforeStep,← Nat.add_assoc,cleanStep]
    by_cases E : j = p
    · subst j
      obtain ⟨Y,L,_⟩ := T.coords K (Nat.le_refl p) T.data.2.2.1 (.inl rfl)
      rw [Y,L,ite_eq_left D,ite_eq_left (by omega),minima]
      have F : p ∉ minima (level w) false m (before (depth w) p (depth w p)) := by
        intro h
        have := beforeLt _ _ _ _ (minBound _ _ _ h).2
        omega
      by_cases A : level w p < m
      · simp [A,W.path]; exact W.later
      · simp [A,F]
    have H : p < j := by omega
    have Y := T.depthCopy (i:=j) K H (by omega) (by have := T.full K; omega)
    rw [Y]
    by_cases L : depth w j < d
    · rw [ite_eq_left L,ite_eq_left (by omega),minima]
      have G := T.deep H (by omega)
      have I := ih H (by omega) G
      have X : p ∈ middle w j ↔ level w p < level w j ∧
          clean y r a (k*(z-p)+j) (depth w j+k*(depth w z-depth w p)) := I (level w j)
      have Q : (r < k*(z-p)+j → a ≤ level y (k*(z-p)+j)) ∧
          clean y r a (k*(z-p)+j) (depth w j+k*(depth w z-depth w p)) ↔ p ∈ middle w j := by
        by_cases M : p ∈ middle w j
        · have V := T.coords K (Nat.le_of_lt H) (by omega) (.inr M)
          have F := X.mp M
          exact iff_of_true ⟨by rw [V.2.1]; omega,F.2⟩ M
        · have V := T.rawLevel K H (by omega) M
          exact iff_of_false (fun h => M (X.mpr ⟨by have := h.1 (by omega); omega,h.2⟩)) M
      rw [Q]
      split
      · rename_i h
        simp at h
        rw [List.mem_cons]
        change p = j ∨ p ∈ middle w j ↔ _
        have := (minBound (p:=p) (level w) (level w j) (bottom w j))
        constructor
        · intro e
          have u := e.resolve_left (by omega)
          have := (this u).1
          exact ⟨by omega,u⟩
        · exact fun h => .inr h.2
      · rename_i h
        simp at h
        rw [propext (I m),X]
        exact ⟨fun g => ⟨g.1,by have := g.1; omega,g.2⟩,fun g => ⟨g.1,g.2.2⟩⟩
    · rw [ite_eq_right L,ite_eq_right (by omega)]
      exact ih H (by omega) D m

theorem window (K : k ≤ q) (I : i ≤ k) (B : level w p < a)
    (L : a ≤ level w p+i*(level w z-level w p)+1) :
    Window w y p z k (i*(z-p)+p) a := by
  obtain ⟨M,F,P,_⟩ := T.data
  have D := (minBound _ _ _ F).1
  have C := (minBound _ _ _ M).1
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨Nat.le_refl _,B,L,by omega,cleanStart _ _ _ _⟩
  | succ k ih =>
    by_cases E : i = k+1
    · subst i; exact ⟨Nat.le_refl _,B,L,by omega,cleanStart _ _ _ _⟩
    have H := ih (by omega) (by omega)
    have G := T.inside (k:=k) (by omega) H P (Nat.le_refl _) D (level w z)
    have A := (G.mp M).2
    have U := H.start
    have V := H.limit
    refine ⟨by rw [Nat.succ_mul]; omega,B,by rw [Nat.succ_mul]; omega,by simp only [Nat.succ_mul]; omega,?_⟩
    rw [Nat.succ_mul,Nat.succ_mul]
    rw [show k*(z-p)+(z-p)+p = k*(z-p)+z by omega,
      show depth w p+(k*(depth w z-depth w p)+(depth w z-depth w p)) =
        depth w z+k*(depth w z-depth w p) by omega]
    exact A

theorem visible (K : k ≤ q) (W : Window w y p z k r a)
    (J : p ≤ j) (Z : j < z) :
    (((k*(z-p)+j) :: bottom y (k*(z-p)+j)).any (stopAt y r a) = false) ↔
      j = p ∨ p ∈ middle w j := by
  rw [List.any_cons,Bool.or_eq_false_iff]
  have S := W.start
  have L := W.limit
  have B := W.high
  by_cases E : j = p
  · subst j
    obtain ⟨D,M,_⟩ := T.coords K J Z (.inl rfl)
    refine iff_of_true ⟨?_,?_⟩ (.inl rfl)
    · simp [stopAt,M]; exact W.later
    · unfold bottom
      rw [D]
      exact W.path
  have P : p < j := by omega
  have D := T.depthCopy (i:=j) K P (by omega) (by have := T.full K; omega)
  have I := T.inside K W P (by omega) (T.deep P (by omega)) (level w j)
  change p ∈ middle w j ↔ _ at I
  unfold bottom
  rw [D]
  by_cases H : p ∈ middle w j
  · have M := (T.coords K J Z (.inr H)).2.1
    have G := I.mp H
    exact iff_of_true ⟨by simp [stopAt,M]; omega,G.2⟩ (.inr H)
  · have M := T.rawLevel K P Z H
    refine iff_of_false (fun g => H (I.mpr ⟨?_,g.2⟩)) (by simp [E,H])
    have := g.1
    simp [stopAt,M] at this
    omega

theorem locate (R : i*(z-p)+p ≤ j) (J : j < y.length) :
    ∃ k x, i ≤ k ∧ k ≤ q ∧ p ≤ x ∧ x < z ∧ j = k*(z-p)+x := by
  let k := (j-p)/(z-p)
  have P := T.data.2.2.1
  have E := Nat.div_add_mod (j-p) (z-p)
  rw [Nat.mul_comm] at E
  have M := Nat.mod_lt (j-p) (show 0 < z-p by omega)
  change k*(z-p)+(j-p)%(z-p) = j-p at E
  rw [T.length] at J
  refine ⟨k,p+(j-p)%(z-p),?_,?_,by omega,by omega,by omega⟩
  · apply Nat.le_of_not_gt
    intro L
    have := Nat.mul_le_mul_right (z-p) (show k+1 ≤ i by omega)
    rw [Nat.succ_mul] at this
    omega
  · apply Nat.le_of_not_gt
    intro L
    have := Nat.mul_le_mul_right (z-p) (show q+1 ≤ k by omega)
    omega

theorem depthAll (K : k ≤ q) (L : p ≤ j) (H : j < z) :
    depth y (k*(z-p)+j) = depth w j+k*(depth w z-depth w p) := by
  rcases Nat.eq_or_lt_of_le L with rfl|e
  · exact (T.coords K (Nat.le_refl _) H (.inl rfl)).1
  · exact T.depthCopy K e (Nat.le_of_lt H) (by have := T.full K; omega)

theorem tailTree (I : i ≤ q) :
    subtree y (i*(z-p)+p) = (List.range y.length).drop (i*(z-p)+p) := by
  have all (xs : List Nat) (ok : ∀ j ∈ xs, i*(z-p)+p ≤ j ∧ j < y.length) :
      xs.takeWhile (fun j => j == i*(z-p)+p ||
        depth y (i*(z-p)+p) < depth y j) = xs := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      obtain ⟨R,J⟩ := ok j List.mem_cons_self
      have A : j = i*(z-p)+p ∨ depth y (i*(z-p)+p) < depth y j := by
        obtain ⟨k,x,L,K,H,Z,rfl⟩ := T.locate R J
        have P := T.data.2.2.1
        have D := T.deep P (Nat.le_refl _)
        rw [T.depthAll K H Z,T.depthAll I (Nat.le_refl _) P]
        have M := Nat.mul_le_mul_right (depth w z-depth w p) L
        rcases Nat.eq_or_lt_of_le H with rfl|h
        · rcases Nat.eq_or_lt_of_le L with rfl|l
          · exact .inl rfl
          · have := Nat.mul_le_mul_right (depth w z-depth w p) (show i+1 ≤ k by omega)
            rw [Nat.succ_mul] at this
            omega
        · have := T.deep h (Nat.le_of_lt Z)
          omega
      rw [List.takeWhile_cons,ite_eq_left (by simpa using A),
        ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))]
  apply all
  intro j hj
  rw [List.range_eq_range',List.drop_range'] at hj
  obtain ⟨a,L,E⟩ := List.mem_range'.mp hj
  simp at E; omega

theorem reading (I : i ≤ q) (s : Bool) :
    read y (i*(z-p)+p) true s =
    ((List.range y.length).drop (i*(z-p)+p)).map
      (entry y (i*(z-p)+p) (level w p+i*(level w z-level w p)+s.toNat)) := by
  let v := i*(z-p)+p
  obtain ⟨pre,H⟩ := interval y v
  have E := renderMap y v (level y v+s.toNat) v _ _ (Nat.le_refl _) pre H
  rw [start,decide_eq_true rfl] at E
  have A := (T.coords I (Nat.le_refl p) T.data.2.2.1 (.inl rfl)).2.1
  rw [renderRead,cells,← E,T.tailTree I,A]

def patternAt (w : Word) (p z h j : Nat) :=
  let d := depth w j+h*(depth w z-depth w p)-depth w p
  let m := level w j+h*(level w z-level w p)-level w p
  if j == p || (middle w j).contains p then [d,1,m,colour w j]
  else [d,0,level w j,colour w j]

theorem formula (h : Nat) (K : i+h ≤ q) (L : p ≤ j) (Z : j < z)
    (s : Bool) (positive : 0 < i ∨ s = true) :
    entry y (i*(z-p)+p) (level w p+i*(level w z-level w p)+s.toNat) ((i+h)*(z-p)+j) =
      patternAt w p z h j := by
  have P := T.data.2.2.1
  have M := (minBound _ _ _ T.data.1).1
  have B : level w p < level w p+i*(level w z-level w p)+s.toNat := by
    rcases positive with H|rfl
    · have := Nat.mul_pos H (show 0 < level w z-level w p by omega)
      omega
    · simp; omega
  have S : s.toNat ≤ 1 := by cases s <;> decide
  have W := T.window K (Nat.le_add_right i h) B (by omega)
  have V := T.visible K W L Z
  have I : i ≤ q := by omega
  have A := T.coords I (Nat.le_refl _) P (.inl rfl)
  unfold entry patternAt
  rw [A.1,A.2.1,T.depthAll K L Z]
  have D : depth w j+(i+h)*(depth w z-depth w p)-(depth w p+i*(depth w z-depth w p)) =
      depth w j+h*(depth w z-depth w p)-depth w p := by rw [Nat.add_mul]; omega
  rw [D]
  by_cases H : j = p ∨ p ∈ middle w j
  · have R := T.coords K L Z H
    rw [V.mpr H,R.2.1,R.2.2,ite_eq_left (by simpa using H)]
    simp only [line,Bool.false_eq_true,ite_false,List.cons.injEq]
    rw [Nat.add_mul i h (level w z-level w p)]
    simp only [true_and,and_true]
    omega
  · have C := congrArg (fun x : Column => x.2.2) (T.atCopy K L Z)
    change colour y ((i+h)*(z-p)+j) = colour w j at C
    have N := mt V.mp H
    simp only [Bool.not_eq_false] at N
    rw [N,
        T.rawLevel (i:=j) K (by omega) Z (fun e => H (.inr e)),C,ite_eq_right (by simpa using H)]
    rfl

theorem sizeRead (I : i ≤ q) (s : Bool) :
    (read y (i*(z-p)+p) true s).length = y.length-(i*(z-p)+p) := by
  rw [T.reading I s,List.length_map,List.length_drop,List.length_range]

theorem getRead (I : i ≤ q) (s : Bool) (positive : 0 < i ∨ s = true)
    (h x n : Nat) (L : p ≤ x) (Z : x < z) (K : i+h ≤ q)
    (N : i*(z-p)+p+n = (i+h)*(z-p)+x)
    (inside : n < (read y (i*(z-p)+p) true s).length) :
    (read y (i*(z-p)+p) true s)[n] = patternAt w p z h x := by
  revert inside
  rw [T.reading I s]
  intro inside
  rw [List.getElem_map,List.getElem_drop,List.getElem_range,N]
  exact T.formula h K L Z s positive

theorem prefixRead (I : i ≤ k) (K : k ≤ q) (s t : Bool)
    (hi : 0 < i ∨ s = true) (hk : 0 < k ∨ t = true) :
    read y (k*(z-p)+p) true t <+: read y (i*(z-p)+p) true s := by
  have U := Nat.le_trans I K
  have L := Nat.mul_le_mul_right (z-p) I
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem
  · rw [List.length_take,T.sizeRead K,T.sizeRead U]
    omega
  intro n h h'
  rw [List.getElem_take]
  have F := h
  rw [T.sizeRead K] at F
  obtain ⟨b,x,G,Q,A,B,E⟩ := T.locate (i:=k) (j:=k*(z-p)+p+n) (by omega) (by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le G
  have N : i*(z-p)+p+n = (i+l)*(z-p)+x := by
    rw [Nat.add_mul] at E ⊢
    omega
  rw [T.getRead K t hk l x n A B Q E,T.getRead U s hi l x n A B (by omega) N]

theorem exactGap (I : i ≤ k) (K : k ≤ q) (s t : Bool) :
    (read y (i*(z-p)+p) true s).length =
      (read y (k*(z-p)+p) true t).length + (k-i)*(z-p) := by
  have := T.full K
  have := T.data.2.2.1
  have := Nat.mul_le_mul_right (z-p) I
  rw [T.sizeRead (Nat.le_trans I K),T.sizeRead K,Nat.sub_mul]
  omega

omit T in
theorem prefixLess {x y : Key} (P : x <+: y) (L : x.length < y.length) :
    compare x y = .lt := by
  obtain ⟨a,rfl⟩ := P
  induction x with
  | nil => cases a with
    | nil => simp at L
    | cons => rfl
  | cons b x ih =>
    rw [List.cons_append,List.compare_cons_cons,Std.compare_self,Ordering.eq_then]
    exact ih (by simpa using L)

theorem pivots (I : i < k) (K : k ≤ q) :
    BM4CutWitness.guard y (k*(z-p)+p) (i*(z-p)+p) true = true := by
  have P := T.data.2.2.1
  have H := (minBound _ _ _ T.data.1).1
  have M := Nat.mul_le_mul_right (level w z-level w p) (show i+1 ≤ k by omega)
  rw [Nat.succ_mul] at M
  have U := Nat.le_of_lt I
  have D : level y (i*(z-p)+p) < level y (k*(z-p)+p) := by
    rw [(T.coords (Nat.le_trans U K) (Nat.le_refl p) P (.inl rfl)).2.1,
        (T.coords K (Nat.le_refl p) P (.inl rfl)).2.1]
    omega
  simp only [BM4CutWitness.guard,D,decide_true,beq_iff_eq]
  apply prefixLess (T.prefixRead U K true false (.inr rfl) (.inl (by omega)))
  have G := T.exactGap U K true false
  have := Nat.mul_pos (show 0 < k-i by omega) (show 0 < z-p by omega)
  omega

theorem consecutive (K : k+1 ≤ q) {s : Bool} (ok : accepted w s = true) :
    caller y ((k+1)*(z-p)+p) = some (k*(z-p)+p) ∧
    BM4CutWitness.guard y ((k+1)*(z-p)+p) (k*(z-p)+p) true = true :=
  ⟨T.preceding K ok,T.pivots (Nat.lt_succ_self k) K⟩

#print axioms prefixRead
#print axioms exactGap
#print axioms pivots
#print axioms consecutive

-- The first bottom ancestor, the strict middle parent and the
-- first weak minimum are all first hits on the same bottom path.
def first (w : Word) (j d : Nat) (f : Nat → Bool) :=
  (before (depth w) j d).find? fun i => f (level w i)

omit T in
theorem firstMin (f : Nat → Nat) (t : Bool) (m : Nat) (xs : List Nat) :
    (minima f t m xs).head? =
      xs.find? (fun j => decide (f j < m) || (t && f j == m)) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [minima,List.find?_cons]
    cases E : (decide (f j < m) || (t && f j == m)) <;> simp [ih]

theorem hit (K : k ≤ q) (J : p < j) (Z : j ≤ z)
    (P : p ∈ minima (level w) false m (before (depth w) j d))
    (f g : Nat → Bool) (low : ∀ x, x < m → f x = true)
    (shift : ∀ x, g (x+k*(level w z-level w p)) = f x) :
    ∃ i, p ≤ i ∧ i < j ∧ (i = p ∨ p ∈ middle w i) ∧
      first w j d f = some i ∧
      first y (k*(z-p)+j) (d+k*(depth w z-depth w p)) g = some (k*(z-p)+i) := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    unfold first
    rw [beforeStep,← Nat.add_assoc,beforeStep]
    rw [beforeStep] at P
    by_cases D : depth w j < d
    · rw [ite_eq_left D] at P ⊢
      have A : j = p ∨ p ∈ middle w j := by
        by_cases e : j = p
        · exact .inl e
        right
        rw [minima] at P
        split at P
        · exact (List.mem_cons.mp P).resolve_left (Ne.symm e)
        · rename_i h
          simp at h
          exact increase _ _ _ _ (by omega) P
      obtain ⟨Y,L,_⟩ := T.coords K (show p ≤ j by omega) (by omega) A
      rw [Y,ite_eq_left (by omega),List.find?_cons,List.find?_cons,L,shift]
      by_cases W : f (level w j) = true
      · exact ⟨j,by omega,by omega,A,by simp [W],by simp [W]⟩
      · have N : ¬ level w j < m := fun e => W (low _ e)
        simp [minima,N] at P
        have G := beforeLt (depth w) j (depth w j) p (minBound _ _ _ P).2
        obtain ⟨i,U,V,B,X,R⟩ := ih G (by omega) P
        exact ⟨i,U,by omega,B,by rw [Bool.not_eq_true _ |>.mp W]; exact X,by rw [Bool.not_eq_true _ |>.mp W]; exact R⟩
    · rw [ite_eq_right D] at P ⊢
      have R := beforeLt (depth w) j d p (minBound _ _ _ P).2
      have Y := T.depthCopy (i:=j) K R (by omega) (by have := T.full K; omega)
      rw [Y,ite_eq_right (by omega)]
      obtain ⟨i,U,V,B,X,S⟩ := ih R (by omega) P
      exact ⟨i,U,by omega,B,X,S⟩

theorem endpoint (K : k+1 ≤ q) :
    depth y (k*(z-p)+z) = depth w z+k*(depth w z-depth w p) ∧
    level y (k*(z-p)+z) = level w z+k*(level w z-level w p) ∧
    colour y (k*(z-p)+z) = colour w p := by
  have P := T.data.2.2.1
  have F := T.full K
  rw [Nat.succ_mul] at F
  have E := T.attachment (k:=k) (by omega) (by omega)
  simpa [col] using E

theorem scanHead (K : k+1 ≤ q) (t : Bool) :
    ∃ i, p ≤ i ∧ i < z ∧ (i = p ∨ p ∈ middle w i) ∧
      (minima (level w) t (level w z) (bottom w z)).head? = some i ∧
      (minima (level y) t (level y (k*(z-p)+z)) (bottom y (k*(z-p)+z))).head? =
        some (k*(z-p)+i) := by
  obtain ⟨M,_,P,_⟩ := T.data
  obtain ⟨D,L,_⟩ := T.endpoint K
  simp only [firstMin,bottom,D,L]
  refine T.hit (k:=k) (by omega) P (Nat.le_refl _) M
    (fun x => decide (x < level w z) || (t && x == level w z))
    (fun x => decide (x < level w z+k*(level w z-level w p)) ||
      (t && x == level w z+k*(level w z-level w p))) ?_ ?_
  · intro x l; simp [l]
  · intro x; apply Bool.eq_iff_iff.mpr; simp

theorem parentHead (K : k+1 ≤ q) :
    ∃ i, p ≤ i ∧ i < z ∧ (i = p ∨ p ∈ middle w i) ∧
      (bottom w z).head? = some i ∧
      (bottom y (k*(z-p)+z)).head? = some (k*(z-p)+i) := by
  obtain ⟨M,_,P,_⟩ := T.data
  obtain ⟨i,A,B,C,U,V⟩ := T.hit (k:=k) (by omega) P (Nat.le_refl _) M
    (fun _ => true) (fun _ => true) (by simp) (by simp)
  have D := (T.endpoint K).1
  have R (xs : List Nat) : xs.find? (fun _ => true) = xs.head? := by cases xs <;> rfl
  refine ⟨i,A,B,C,?_,?_⟩
  · simpa [first,R,bottom,before] using U
  · simpa [first,R,bottom,before,D] using V

def nearAt (w : Word) (j d : Nat) :=
  (List.range j).reverse.find? (fun i => decide (depth w i ≤ d))

omit T in
theorem nearStep (w : Word) (j d : Nat) :
    nearAt w (j+1) d = if depth w j ≤ d then some j else nearAt w j d := by
  by_cases L : depth w j ≤ d <;> simp [nearAt,List.range_succ,L]

theorem nearHit (K : k ≤ q) (J : p < j) (Z : j ≤ z)
    (P : p ∈ minima (level w) false m (before (depth w) j d)) :
    ∃ i, p ≤ i ∧ i < j ∧ depth w i ≤ d ∧
      (depth w i = d → p ∈ minima (level w) false m (bottom w i)) ∧
      nearAt w j d = some i ∧
      nearAt y (k*(z-p)+j) (d+k*(depth w z-depth w p)) = some (k*(z-p)+i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have Y := T.depthAll (j:=j) K (by omega) (by omega)
    rw [nearStep,← Nat.add_assoc,nearStep,Y]
    rw [beforeStep] at P
    by_cases D : depth w j ≤ d
    · refine ⟨j,by omega,by omega,D,?_,by rw [ite_eq_left D],by rw [ite_eq_left (by omega)]⟩
      intro E
      subst d
      rw [ite_eq_right (by omega)] at P
      exact P
    · rw [ite_eq_right (by omega)] at P
      have L := beforeLt (depth w) j d p (minBound _ _ _ P).2
      obtain ⟨i,U,V,B,X,Q,R⟩ := ih L (by omega) P
      exact ⟨i,U,by omega,B,X,by rw [ite_eq_right D]; exact Q,
        by rw [ite_eq_right (by omega)]; exact R⟩

omit T in
theorem orderHead (I : i < w.length) (J : j < w.length)
    (H : compare (read w i false false) (read w j false false) ≠ .gt) :
    level w i ≤ level w j ∧ (level w i = level w j → colour w i ≤ colour w j) := by
  obtain ⟨_,A⟩ := firstRead I
  obtain ⟨_,B⟩ := firstRead J
  constructor
  · apply Nat.le_of_not_gt
    intro e
    simp [A,B,Nat.compare_eq_gt.mpr e] at H
  · intro l
    apply Nat.le_of_not_gt
    intro e
    simp [A,B,l,Nat.compare_eq_gt.mpr e] at H

omit T in
theorem headLess (I : i < w.length) (J : j < w.length)
    (H : level w i ≤ level w j) (E : level w i = level w j → colour w i < colour w j) :
    compare (read w i false false) (read w j false false) = .lt := by
  obtain ⟨_,A⟩ := firstRead I
  obtain ⟨_,B⟩ := firstRead J
  rcases Nat.eq_or_lt_of_le H with l|l
  · simp [A,B,l,Nat.compare_eq_lt.mpr (E l)]
  · simp [A,B,Nat.compare_eq_lt.mpr l]

theorem sibling (K : k+1 ≤ q) {s : Bool} (ok : accepted w s = true) :
    ∃ i, nearAt y (k*(z-p)+z) (depth y (k*(z-p)+z)) = some i ∧
      (depth y i = depth y (k*(z-p)+z) →
        compare (read y (k*(z-p)+z) false false) (read y i false false) = .lt) := by
  obtain ⟨M,_,P,C⟩ := T.data
  have K' : k ≤ q := by omega
  obtain ⟨D,L,B⟩ := T.endpoint K
  obtain ⟨i,U,V,_,X,Q,R⟩ := T.nearHit K' P (Nat.le_refl _) M
  refine ⟨_,by rw [D]; exact R,?_⟩
  intro E
  rw [D,T.depthAll K' U V] at E
  have A : depth w i = depth w z := by omega
  have H := T.endAt
  have T0 := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
  unfold checkAt at T0
  simp only [Bool.and_eq_true] at T0
  have G := T0.1.1.2
  unfold nearAt at Q
  simp [Q,A] at G
  have O := orderHead (by omega : z < w.length) (by omega : i < w.length) G
  have I : p ∈ middle w i := increase _ _ _ _ O.1 (X A)
  obtain ⟨_,Y,N⟩ := T.coords K' U V (.inr I)
  have F := T.full K
  rw [Nat.succ_mul] at F
  apply headLess (by omega) (by omega)
  · rw [L,Y]; omega
  · rw [L,Y,B,N]
    intro e
    exact Nat.lt_of_lt_of_le C (O.2 (by omega))

theorem attachmentGuard (K : k+1 ≤ q) (s : Bool) :
    BM4CutWitness.guard y (k*(z-p)+z) (k*(z-p)+p) s = true := by
  have P := T.data.2.2.1
  have G := T.pivots (Nat.lt_succ_self k) K
  rw [Nat.succ_mul,show k*(z-p)+(z-p)+p = k*(z-p)+z by omega] at G
  have L := (T.endpoint K).2.1
  have B := (T.coords (k:=k) (by omega) (Nat.le_refl p) P (.inl rfl)).2.1
  have C := (minBound _ _ _ T.data.1).1
  have D : level y (k*(z-p)+p) < level y (k*(z-p)+z) := by omega
  cases s with
  | true => exact G
  | false =>
    simp only [BM4CutWitness.guard,D,decide_true,beq_iff_eq] at G ⊢
    have H := strictSmaller y (k*(z-p)+p) true
    rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp H with e|e
    · exact Std.TransCmp.lt_trans G e
    · rwa [Std.LawfulEqOrd.compare_eq_iff_eq.mp e] at G

theorem pivotCheck (K : k+1 ≤ q) {s : Bool} (ok : accepted w s = true) :
    checkAt y s ((k+1)*(z-p)+p) = true := by
  have P := T.data.2.2.1
  have C := T.data.2.2.2
  have H := T.endAt
  have F := T.full K
  rw [Nat.succ_mul] at F
  have K' : k ≤ q := by omega
  have Z : z < w.length := by omega
  have G := List.all_eq_true.mp ok z (List.mem_range.mpr Z)
  unfold checkAt at G
  simp only [Bool.and_eq_true] at G
  have A := of_decide_eq_true G.1.1.1.1.1
  obtain ⟨D,L,B⟩ := T.endpoint K
  have R := T.preceding K ok
  rw [Nat.succ_mul,show k*(z-p)+(z-p)+p = k*(z-p)+z by omega] at R ⊢
  unfold checkAt
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true (by omega),?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · obtain ⟨i,U,V,X,Q,N⟩ := T.parentHead K
    have J := G.1.1.1.1.2
    simp [Q] at J
    obtain ⟨Y,M,_⟩ := T.coords K' U V X
    simp [N,D,L,Y,M]; omega
  · obtain ⟨i,U,V,X,Q,N⟩ := T.scanHead K false
    have J := G.1.1.1.2
    change (middle w z).head? = some i at Q
    change (middle y (k*(z-p)+z)).head? = some (k*(z-p)+i) at N
    simp [Q] at J
    have M := (T.coords K' U V X).2.2
    simp [N,B,M]; omega
  · obtain ⟨i,N,Q⟩ := T.sibling K ok
    unfold nearAt at N
    rw [N]
    by_cases E : depth y i = depth y (k*(z-p)+z)
    · simp [Q E]
    · simp [E]
  · obtain ⟨i,U,V,X,Q,N⟩ := T.scanHead K true
    have J := G.1.2
    obtain ⟨_,M,Y⟩ := T.coords K' U V X
    rw [N]
    by_cases E : level w i = level w z
    · simp [Q,E] at J
      have O := BM4Support.Prune.firstRead Z
      have W : colour w z ≤ colour w i := by
        obtain ⟨_,g⟩ := O
        obtain ⟨_,f⟩ := firstRead (show i < w.length by omega)
        apply Nat.le_of_not_gt
        intro e
        simp [BM4CutWitness.guard,E,g,f,Nat.compare_eq_gt.mpr e] at J
      have S := headLess (show k*(z-p)+z < y.length by omega)
        (show k*(z-p)+i < y.length by omega) (by omega) (by omega)
      have I : level y (k*(z-p)+i) = level y (k*(z-p)+z) := by omega
      simp [BM4CutWitness.guard,I,S]
    · have I : level y (k*(z-p)+i) ≠ level y (k*(z-p)+z) := by omega
      simp [I]
  · unfold caller at R
    rw [R]
    simp [T.attachmentGuard K s]

#print axioms pivotCheck

-- Original positions need a separate argument, since their
-- subtrees may now extend across all the added blocks.
def atom (w : Word) (v : Nat) (norm s : Bool) (j : Nat) :=
  let stopped := fun k => decide (v < k) &&
    (decide (level w k < level w v) || (s && level w k == level w v))
  let showIt := norm && !(j :: bottom w j).any stopped
  [depth w j-depth w v, if showIt then 1 else 0,
    if showIt then level w j-level w v else level w j, colour w j]

def part (w : Word) (v j n : Nat) (norm s : Bool) :=
  ((List.range' j n).takeWhile fun x => x == v || depth w v < depth w x).map (atom w v norm s)

omit T in
theorem partRead (w : Word) (i : Nat) (a b : Bool) :
    read w i a b = part w i i (w.length-i) a b := by
  unfold BM4CutWitness.read subtree part
  rw [List.range_eq_range',List.drop_range']
  simp only [Nat.mul_one,Nat.zero_add]
  rfl

theorem oldDepth (I : i < z) : depth y i = depth w i := by
  rw [← depthEq y I,T.retained,depthEq w I]

theorem oldLevel (I : i < z) : level y i = level w i := by
  rw [← levelEq y I,T.retained,levelEq w I]

theorem oldColour (I : i < z) : colour y i = colour w i := by
  rw [← colourEq y I,T.retained,colourEq w I]

theorem oldBottom (I : i < z) : bottom y i = bottom w i := by
  rw [← bottomEq y I,T.retained,bottomEq w I]

theorem junction (Z : z < y.length) :
    depth y z = depth w z ∧ level y z = level w z ∧ colour y z < colour w z := by
  obtain ⟨_,_,P,C⟩ := T.data
  have K : 0+1 ≤ q := by
    by_cases Q : q = 0
    · subst q; rw [T.length] at Z; simp at Z; omega
    · omega
  have H := T.endpoint K
  simp at H
  exact ⟨H.1,H.2.1,by omega⟩

theorem atomEq (I : i < z) (J : j ≤ z) (Y : j < y.length) (a b : Bool) :
    (j < z → atom y i a b j = atom w i a b j) ∧
    (j = z → compare (atom y i a b j) (atom w i a b j) = .lt) := by
  have D : depth y j = depth w j := by
    rcases Nat.eq_or_lt_of_le J with rfl|h
    · exact (T.junction Y).1
    · exact T.oldDepth h
  have M (x : Nat) (L : x ≤ j) : level y x = level w x := by
    by_cases A : x = z
    · subst x; exact (T.junction (by omega)).2.1
    · exact T.oldLevel (by omega)
  have B : bottom y j = bottom w j := by
    unfold bottom
    rw [D]
    exact agree _ _ (fun x l => T.oldDepth l) _ _ _ (rangeLt J)
  have E : (j :: bottom w j).any (fun k => decide (i < k) &&
      (decide (level y k < level w i) || (b && level y k == level w i))) =
      (j :: bottom w j).any (fun k => decide (i < k) &&
      (decide (level w k < level w i) || (b && level w k == level w i))) := by
    apply anyEq
    intro x h
    have L : x ≤ j := by
      rcases List.mem_cons.mp h with rfl|h
      · omega
      exact Nat.le_of_lt (chainLt w j x h)
    rw [M x L]
  simp only [atom,B,D,T.oldDepth I,T.oldLevel I,E,M j (Nat.le_refl j)]
  constructor
  · intro l; rw [T.oldColour l]
  · intro e; subst j
    simp [List.compare_cons_cons,Nat.compare_eq_lt.mpr (T.junction Y).2.2]

theorem partBound (I : i < z) (a b : Bool) (n : Nat) (E : j+n = z) :
    compare (part y i j (y.length-j) a b) (part w i j (n+1) a b) = .lt ∨
    (part y i j (y.length-j) a b = part w i j (n+1) a b ∧
     (part w i j (n+1) a b).length ≤ n) := by
  have H := T.full (Nat.zero_le q)
  simp at H
  induction n generalizing j with
  | zero =>
    simp at E
    subst j
    by_cases Y : z < y.length
    · obtain ⟨d,_,_⟩ := T.junction Y
      rw [show y.length-z = (y.length-(z+1))+1 by omega]
      simp only [part,List.range'_succ,List.takeWhile_cons,T.oldDepth I,d]
      split
      · left
        rw [List.map_cons,List.map_cons,List.compare_cons_cons,
          (T.atomEq I (Nat.le_refl z) Y a b).2 rfl]
        rfl
      · exact .inr ⟨rfl,Nat.le_refl _⟩
    · rw [show y.length-z = 0 by omega]
      simp only [part,List.range'_succ,List.takeWhile_cons]
      split
      · exact .inl rfl
      · exact .inr ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    have J : j < z := by omega
    have L := ih (j:=j+1) (by omega)
    rw [show y.length-j = (y.length-(j+1))+1 by omega]
    unfold part at L ⊢
    rw [List.range'_succ,List.range'_succ (n:=n+1),List.takeWhile_cons,
      List.takeWhile_cons,T.oldDepth I,T.oldDepth J]
    split
    · simp only [List.map_cons,(T.atomEq I (Nat.le_of_lt J) (by omega) a b).1 J,
        List.compare_cons_cons,Std.compare_self,Ordering.eq_then,List.cons.injEq,
        true_and,List.length_cons,Nat.succ_le_succ_iff]
      rw [T.oldDepth I] at L
      exact L
    · exact .inr ⟨rfl,Nat.zero_le _⟩

omit T in
theorem weakRight (x y z : Key) (n : Nat) (h : x.length ≤ n)
    (fixed : y.take n = z.take n) (old : compare x y ≠ .gt) :
    compare x z ≠ .gt := by
  induction n generalizing x y z with
  | zero =>
    have : x = [] := by simpa using h
    subst x; cases z <;> simp
  | succ n ih =>
    cases x with
    | nil => cases z <;> simp
    | cons a x =>
      cases y with
      | nil => contradiction
      | cons b y =>
        cases z with
        | nil => contradiction
        | cons c z =>
          rw [List.take_succ_cons,List.take_succ_cons,List.cons.injEq] at fixed
          obtain ⟨rfl,F⟩ := fixed
          rw [List.compare_cons_cons] at old ⊢
          rw [List.length_cons] at h
          cases E : compare a b <;> rw [E] at old
          · exact fun e => by contradiction
          · exact ih x y z (by omega) F old
          · contradiction

theorem retainedOrder (I : i < z) (J : j < i) (a b s t : Bool)
    (L : compare (read w i a b) (read w j s t) ≠ .gt) :
    compare (read y i a b) (read y j s t) ≠ .gt ∧
    (compare (read w i a b) (read w j s t) = .lt →
      compare (read y i a b) (read y j s t) = .lt) := by
  have F : (read w j s t).take (z-j) = (read y j s t).take (z-j) := by
    have H := Nat.lt_trans J I
    rw [← readEq w H,← readEq y H,T.retained]
  have B := T.partBound I a b (z-i) (j:=i) (by omega)
  rw [← show w.length-i = z-i+1 by rw [T.endAt]; omega,← partRead,← partRead] at B
  have M : (read w i a b).length ≤ z-j := by
    unfold BM4CutWitness.read
    rw [List.length_map]
    have A := (interval w i).1.length_le
    rw [List.length_range',T.endAt] at A
    omega
  have Q := weakRight _ _ _ _ M F L
  rcases B with D|⟨D,H⟩
  · have R : compare (read y i a b) (read y j s t) = .lt := by
      have A : (compare (read w i a b) (read y j s t)).isLE := by
        cases E : compare (read w i a b) (read y j s t) <;> first | rfl | exact False.elim (Q E)
      rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp A with e|e
      · exact Std.TransCmp.lt_trans D e
      · rwa [← Std.LawfulEqOrd.compare_eq_iff_eq.mp e]
    exact ⟨by rw [R]; decide,fun _ => R⟩
  · rw [D]
    exact ⟨Q,keepRight _ _ _ _ (by omega) F⟩

theorem retainedGuard (I : i < z) (J : j < i) (s : Bool)
    (G : BM4CutWitness.guard w i j s = true) : BM4CutWitness.guard y i j s = true := by
  simp only [BM4CutWitness.guard,T.oldLevel I,T.oldLevel (Nat.lt_trans J I),beq_iff_eq] at G ⊢
  exact (T.retainedOrder I J _ _ _ _ (by rw [G]; decide)).2 G

theorem retainedCheck (I : i < z) {s : Bool} (g : accepted w s = true) :
    checkAt y s i = true := by
  have H := T.endAt
  have ok := List.all_eq_true.mp g i (List.mem_range.mpr (by omega))
  have A (t : Bool) : minima (level y) t (level y i) (bottom y i) =
      minima (level w) t (level w i) (bottom w i) := by
    rw [← scanEq y I t,T.retained,scanEq w I t]
  have M : middle y i = middle w i := A false
  have N := findEq (fun j => decide (depth y j ≤ depth y i))
    (fun j => decide (depth w j ≤ depth w i)) (List.range i).reverse
    (fun j hj => by rw [T.oldDepth I,T.oldDepth (rangeLt (Nat.le_of_lt I) j hj)])
  have C := findEq (fun j => decide (colour y j ≤ colour y i))
    (fun j => decide (colour w j ≤ colour w i))
    (minima (level w) true (level w i) (bottom w i))
    (fun j hj => by rw [T.oldColour I,T.oldColour (Nat.lt_trans (scanLt w i true j hj) I)])
  unfold checkAt at ok ⊢
  dsimp only
  rw [M,A true,N,C,T.oldBottom I,T.oldLevel I,T.oldColour I,T.oldDepth I]
  simp only [Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  refine ⟨⟨⟨⟨⟨a,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · split
    · rename_i E; rwa [E] at b
    · rename_i j E
      have l := Nat.lt_trans (chainLt w i j (List.mem_of_mem_head? E)) I
      rw [T.oldDepth l,T.oldLevel l]
      rwa [E] at b
  · split
    · rename_i E; rwa [E] at c
    · rename_i j E
      have l := Nat.lt_trans (scanLt w i false j (List.mem_of_mem_head? E)) I
      rw [T.oldColour l]
      rwa [E] at c
  · split
    · rfl
    · rename_i j E
      have l := rangeLt (Nat.le_refl i) j (List.mem_of_find?_eq_some E)
      rw [E] at d
      rw [T.oldDepth (Nat.lt_trans l I)]
      simp only [Bool.or_eq_true,bne_iff_ne] at d ⊢
      exact d.imp_right (fun L => (T.retainedOrder I l _ _ _ _ L).1)
  · split
    · rfl
    · rename_i j E
      have l := scanLt w i true j (List.mem_of_mem_head? E)
      rw [E] at e
      rw [T.oldLevel (Nat.lt_trans l I)]
      simp only [Bool.or_eq_true] at e ⊢
      exact e.imp_right (T.retainedGuard I l false)
  · split
    · rfl
    · rename_i j E
      have l := scanLt w i true j (List.mem_of_find?_eq_some E)
      rw [E] at f
      rw [T.oldColour (Nat.lt_trans l I)]
      simp only [Bool.or_eq_true] at f ⊢
      exact f.imp_right (T.retainedGuard I l s)

-- Only proper nodes in added copies can still require a check.
theorem remaining {s : Bool} (ok : accepted w s = true) :
    accepted y s = true ↔
      ∀ k j, 0 < k → k ≤ q → p < j → j < z → checkAt y s (k*(z-p)+j) = true := by
  constructor
  · intro g k j _ K _ J
    have := T.full K
    exact List.all_eq_true.mp g _ (List.mem_range.mpr (by omega))
  intro h
  apply List.all_eq_true.mpr
  intro i hi
  have I := List.mem_range.mp hi
  by_cases L : i < z
  · exact T.retainedCheck L ok
  have P := T.data.2.2.1
  obtain ⟨k,j,K,Q,U,J,rfl⟩ := T.locate (i:=1) (j:=i) (by rw [Nat.one_mul]; omega) I
  rcases Nat.eq_or_lt_of_le U with rfl|e
  · cases k with
    | zero => omega
    | succ k => exact T.pivotCheck Q ok
  · exact h k j K Q e J

#print axioms retainedCheck
#print axioms remaining
end BM4Names.Cross.Cut

namespace BM4Names.Cross.Cut
open BM4CutWitness BM4Scan BM4Support.Prune
variable {w y : Word} {p z q k j m i d : Nat}

-- In an inactive search even the original pivot stays fixed.
def returnAt (p r i : Nat) := if p < i then r+i else i

variable (T : Cut w y p z q)
include T

theorem aboveBase (J : p < j) (Y : j < y.length) : depth w p < depth y j := by
  obtain ⟨k,x,_,K,H,Z,rfl⟩ := T.locate (i:=0) (by simp; omega) Y
  rw [T.depthAll K H Z]
  rcases Nat.eq_or_lt_of_le H with rfl|e
  · have D := T.deep T.data.2.2.1 (Nat.le_refl _)
    have N : 0 < k := by cases k <;> simp_all
    have := Nat.mul_pos N (show 0 < depth w z-depth w p by omega)
    omega
  · have := T.deep e (by omega)
    omega

-- Below the original pivot's level (or at it, even with ties)
-- a clean path skips every intervening copy.
theorem lowScan (t : Bool) (M : m ≤ level w p) (J : p < j) (Y : j ≤ y.length)
    (D : depth w p < d) (C : clean y p (level w p+1) j d) :
    minima (level y) t m (before (depth y) j d) =
      minima (level w) t m (p :: bottom w p) := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    rw [beforeStep]
    by_cases E : j = p
    · subst j
      have P := T.data.2.2.1
      have H : depth y p = depth w p := by rw [← depthEq y P,T.retained,depthEq w P]
      have B : bottom y p = bottom w p := by rw [← bottomEq y P,T.retained,bottomEq w P]
      rw [ite_eq_left (by omega)]
      change minima _ _ _ (p :: bottom y p) = _
      rw [B]
      apply agree _ _ (n:=z) (fun _ l => by rw [← levelEq y l,T.retained,levelEq w l])
      intro i h
      rcases List.mem_cons.mp h with rfl|e
      · exact P
      · exact Nat.lt_trans (chainLt w p i e) P
    rw [cleanStep] at C
    by_cases L : depth y j < d
    · rw [ite_eq_left L] at C ⊢
      have H := C.1 (by omega)
      rw [minima,ite_eq_right (by simp [show ¬level y j < m by omega,show level y j ≠ m by omega])]
      exact ih (by omega) (by omega) (T.aboveBase (by omega) (by omega)) C.2
    · rw [ite_eq_right L] at C ⊢
      exact ih (by omega) (by omega) D C

theorem skipCopies (K : k ≤ q) (t : Bool) (M : m ≤ level w p) (D : depth w p < d) :
    minima (level y) t m (before (depth y) (k*(z-p)+p+1) (d+k*(depth w z-depth w p))) =
      minima (level w) t m (p :: bottom w p) := by
  have P := T.data.2.2.1
  have W := T.window K (Nat.zero_le k) (a:=level w p+1) (by omega) (by simp)
  simp only [Nat.zero_mul,Nat.zero_add] at W
  have V := (T.visible K W (Nat.le_refl p) P).mpr (.inl rfl)
  rw [List.any_cons,Bool.or_eq_false_iff] at V
  apply T.lowScan t M (by omega) (by have := T.full K; omega) (by omega)
  rw [cleanStep,ite_eq_left (by rw [T.depthAll K (Nat.le_refl _) P]; omega)]
  exact ⟨by simpa [stopAt] using V.1,V.2⟩

theorem inactivePath (K : k ≤ q) (t : Bool) (J : p < j) (Z : j ≤ z)
    (D : depth w p < d)
    (N : p ∉ minima (level w) false m (before (depth w) j d)) :
    minima (level y) t m (before (depth y) (k*(z-p)+j) (d+k*(depth w z-depth w p))) =
      (minima (level w) t m (before (depth w) j d)).map (returnAt p (k*(z-p))) ∧
    ∀ i ∈ minima (level w) t m (before (depth w) j d), p < i → p ∉ middle w i := by
  induction j generalizing d m with
  | zero => omega
  | succ j ih =>
    rw [beforeStep] at N ⊢
    rw [← Nat.add_assoc]
    by_cases E : j = p
    · subst j
      rw [ite_eq_left D] at N ⊢
      have M : m ≤ level w p := by
        by_cases H : level w p < m
        · simp [minima,H] at N
        · omega
      rw [T.skipCopies K t M D]
      have S (i) (h : i ∈ minima (level w) t m (p :: bottom w p)) : i ≤ p := by
        rcases List.mem_cons.mp ((shrink _ _ _ _).subset h) with rfl|e
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (chainLt w p i e)
      refine ⟨?_,fun i h H => False.elim (Nat.not_lt_of_ge (S i h) H)⟩
      symm
      exact List.map_congr_left (g:=id) (fun i h => by simp [returnAt, Nat.not_lt_of_ge (S i h)]) |>.trans (List.map_id _)
    have L : p < j := by omega
    have B := T.deep L (by omega)
    rw [beforeStep,T.depthAll K (Nat.le_of_lt L) (by omega)]
    by_cases H : depth w j < d
    · rw [ite_eq_left H] at N
      rw [ite_eq_left H,ite_eq_left (by omega)]
      by_cases A : level w j ≤ m
      · have U : p ∉ middle w j := by
          rcases Nat.eq_or_lt_of_le A with e|e
          · simp [minima,← e] at N; exact N
          · simp [minima,e,Ne.symm E] at N
            exact N
        have F := T.rawLevel K L (by omega) U
        obtain ⟨R,G⟩ := ih (m:=level w j) L (by omega) B U
        rw [minima,minima,F]
        split
        · rw [List.map_cons,R]
          refine ⟨by simp [returnAt,L],?_⟩
          intro i h
          rcases List.mem_cons.mp h with rfl|e
          · exact fun _ => U
          · exact G i e
        · rename_i h
          simp at h
          rw [show m = level w j by omega]
          exact ⟨R,G⟩
      · have U : p ∉ minima (level w) false m (before (depth w) j (depth w j)) := by
          simpa [minima,show ¬level w j < m by omega] using N
        have Y : m < level y (k*(z-p)+j) := by
          by_cases G : p ∈ middle w j
          · rw [(T.coords K (Nat.le_of_lt L) (by omega) (.inr G)).2.1]; omega
          · rw [T.rawLevel K L (by omega) G]; omega
        simp only [minima,show ¬level w j < m by omega,show ¬level y (k*(z-p)+j) < m by omega,
          decide_false,show (level w j == m) = false by simp; omega,
          show (level y (k*(z-p)+j) == m) = false by simp; omega,Bool.and_false,Bool.or_false,
          Bool.false_eq_true,ite_false]
        exact ih L (by omega) B U
    · rw [ite_eq_right H] at N
      rw [ite_eq_right H,ite_eq_right (by omega)]
      exact ih L (by omega) D N

omit T in
theorem activeAncestor (P : p < i) (J : i < j) (D : depth w i < d)
    (H : ∀ x, i < x → x < j → depth w i < depth w x)
    (A : p ∈ minima (level w) false m (before (depth w) j d)) :
    p ∈ middle w i := by
  induction j generalizing d m with
  | zero => omega
  | succ j ih =>
    rw [beforeStep] at A
    by_cases E : j = i
    · subst j
      rw [ite_eq_left D,minima] at A
      split at A
      · exact (List.mem_cons.mp A).resolve_left (by omega)
      · rename_i h
        simp at h
        exact increase _ _ _ _ (by omega) A
    have L : i < j := by omega
    split at A
    · rw [minima] at A
      split at A
      · exact ih L (H _ L (by omega)) (fun x u v => H x u (by omega))
          ((List.mem_cons.mp A).resolve_left (by omega))
      · exact ih L (H _ L (by omega)) (fun x u v => H x u (by omega)) A
    · exact ih L D (fun x u v => H x u (by omega)) A

theorem copyColour (K : k ≤ q) (L : p ≤ i) (I : i < z) :
    colour y (k*(z-p)+i) = colour w i := by
  change (col y _).2.2 = _
  rw [T.atCopy K L I]
  rfl

theorem inactiveCells (K : k ≤ q) (P : p < i) (I : i < z) (N : p ∉ middle w i) :
    cells y (k*(z-p)+i) = cells w i := by
  have F := T.full K
  have D := T.depthAll K (Nat.le_of_lt P) I
  have aux (n j : Nat) (E : j+n = z) (L : i ≤ j)
      (H : ∀ x, i < x → x < j → depth w i < depth w x) :
      slice y (k*(z-p)+i) (k*(z-p)+j) (y.length-(k*(z-p)+j)) (rel y (k*(z-p)+i)) =
      slice w i j (n+1) (rel w i) := by
    induction n generalizing j with
    | zero =>
      simp at E
      subst j
      have B : ¬depth w i < depth w z := fun h =>
        N (activeAncestor P I h H T.data.1)
      by_cases Y : k*(z-p)+z < y.length
      · rw [show y.length-(k*(z-p)+z) = (y.length-(k*(z-p)+z+1))+1 by omega]
        simp [slice,List.range'_succ,D,
          T.depthCopy K T.data.2.2.1 (Nat.le_refl _) Y,B,show z ≠ i by omega]
      · rw [show y.length-(k*(z-p)+z) = 0 by omega]
        simp [slice,List.range'_succ,B,show z ≠ i by omega]
    | succ n ih =>
      have J : j < z := by omega
      have G := T.depthAll (j:=j) K (by omega) J
      rw [show y.length-(k*(z-p)+j) = (y.length-(k*(z-p)+j+1))+1 by omega]
      unfold slice
      rw [List.range'_succ,List.range'_succ (n:=n+1),List.takeWhile_cons,
        List.takeWhile_cons,D,G]
      simp only [Nat.add_lt_add_iff_right]
      have B : (k*(z-p)+j == k*(z-p)+i) = (j == i) := by apply Bool.eq_iff_iff.mpr; simp
      rw [B]
      split
      · rename_i h
        simp at h
        have U : p ∉ middle w j := by
          intro A
          rcases h with rfl|e
          · exact N A
          · have Q : i < j := Nat.lt_of_le_of_ne L (fun e2 => by rw [e2] at e; omega)
            exact N (activeAncestor P Q e H A)
        have R : rel y (k*(z-p)+i) (k*(z-p)+j) = rel w i j := by
          simp [rel,G,D,T.rawLevel (i:=j) K (by omega) J U,T.copyColour (i:=j) K (by omega) J]; omega
        rw [List.map_cons,List.map_cons,R]
        simp only [Nat.add_assoc]
        congr 1
        rw [← D]
        apply ih (j+1) (by omega) (by omega)
        intro x u v
        rcases Nat.eq_or_lt_of_le (show x ≤ j by omega) with rfl|e
        · rcases h with e|e
          · omega
          · exact e
        · exact H _ u e
      · rfl
  rw [cells,cells,whole,whole,show w.length-i = z-i+1 by rw [T.endAt]; omega]
  exact aux (z-i) i (by omega) (Nat.le_refl _) (by intros; omega)

theorem inactiveRead (K : k ≤ q) (P : p < i) (I : i < z) (N : p ∉ middle w i)
    (a b : Bool) : read y (k*(z-p)+i) a b = read w i a b := by
  cases a
  · have R (u : Word) (v : Nat) : read u v false b = read u v false false := by
      simp [BM4CutWitness.read]
    rw [R,R w,flatRead,flatRead,T.inactiveCells K P I N]
  · rw [renderRead,renderRead,T.inactiveCells K P I N,T.rawLevel K P I N]

theorem inactiveScan (K : k ≤ q) (P : p < i) (I : i < z) (N : p ∉ middle w i)
    (t : Bool) :
    minima (level y) t (level y (k*(z-p)+i)) (bottom y (k*(z-p)+i)) =
      (minima (level w) t (level w i) (bottom w i)).map (returnAt p (k*(z-p))) ∧
    ∀ j ∈ minima (level w) t (level w i) (bottom w i), p < j → p ∉ middle w j := by
  unfold bottom
  rw [T.rawLevel K P I N,T.depthAll K (Nat.le_of_lt P) I]
  exact T.inactivePath (m:=level w i) K t P (by omega) (T.deep P (by omega)) N

theorem returnColour (K : k ≤ q) (J : j < z) :
    colour y (returnAt p (k*(z-p)) j) = colour w j := by
  unfold returnAt
  split
  · exact T.copyColour K (by omega) J
  · exact T.oldColour J

theorem inactiveCaller (K : k ≤ q) (P : p < i) (I : i < z) (N : p ∉ middle w i) :
    caller y (k*(z-p)+i) = (caller w i).map (returnAt p (k*(z-p))) := by
  unfold caller
  rw [(T.inactiveScan K P I N true).1,List.find?_map,T.copyColour K (Nat.le_of_lt P) I]
  congr 1
  apply findEq
  intro j hj
  simp [T.returnColour K (Nat.lt_trans (scanLt w i true j hj) I)]

theorem inactiveGuard (K : k ≤ q) (P : p < i) (I : i < z) (N : p ∉ middle w i)
    (J : j < i) (U : p < j → p ∉ middle w j) (s : Bool)
    (G : BM4CutWitness.guard w i j s = true) :
    BM4CutWitness.guard y (k*(z-p)+i) (returnAt p (k*(z-p)) j) s = true := by
  unfold BM4CutWitness.guard at G ⊢
  dsimp only
  rw [T.rawLevel K P I N,T.inactiveRead K P I N]
  unfold returnAt
  split
  · rename_i L
    rw [T.rawLevel K L (by omega) (U L),T.inactiveRead K L (by omega) (U L)]
    exact G
  · rw [T.oldLevel (Nat.lt_trans J I)]
    have R := T.inactiveRead (Nat.zero_le q) P I N
    simp only [Nat.zero_mul,Nat.zero_add] at R
    rw [← R]
    simp only [beq_iff_eq] at G ⊢
    exact (T.retainedOrder I J _ _ _ _ (by rw [G]; decide)).2 G

#print axioms inactiveCaller
#print axioms inactiveGuard

-- Both the bottom parent and the candidate sibling are
-- found within the current block.
theorem bottomHit (K : k ≤ q) (J : p < j) (Z : j ≤ z) (D : depth w p < d) :
    ∃ x, p ≤ x ∧ x < j ∧
      (before (depth w) j d).head? = some x ∧
      (before (depth y) (k*(z-p)+j) (d+k*(depth w z-depth w p))).head? =
        some (k*(z-p)+x) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [beforeStep,← Nat.add_assoc,beforeStep,T.depthAll (j:=j) K (by omega) (by omega)]
    by_cases H : depth w j < d
    · exact ⟨j,by omega,by omega,by rw [ite_eq_left H]; rfl,by rw [ite_eq_left (by omega)]; rfl⟩
    · have L : p < j := by
        by_cases e : p = j
        · rw [e] at D; omega
        · omega
      obtain ⟨x,A,B,U,V⟩ := ih L (by omega)
      exact ⟨x,A,by omega,by rw [ite_eq_right H,U],by rw [ite_eq_right (by omega),V]⟩

theorem nearCopy (K : k ≤ q) (J : p < j) (Z : j ≤ z) (D : depth w p < d) :
    ∃ x, p ≤ x ∧ x < j ∧
      nearAt w j d = some x ∧
      nearAt y (k*(z-p)+j) (d+k*(depth w z-depth w p)) = some (k*(z-p)+x) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [nearStep,← Nat.add_assoc,nearStep,T.depthAll (j:=j) K (by omega) (by omega)]
    by_cases H : depth w j ≤ d
    · exact ⟨j,by omega,by omega,by rw [ite_eq_left H],by rw [ite_eq_left (by omega)]⟩
    · have L : p < j := by
        by_cases e : p = j
        · rw [e] at D; omega
        · omega
      obtain ⟨x,A,B,U,V⟩ := ih L (by omega)
      exact ⟨x,A,by omega,by rw [ite_eq_right H,U],by rw [ite_eq_right (by omega),V]⟩

theorem raisedLevel (K : k ≤ q) (P : p ≤ i) (I : i < z) :
    level w i ≤ level y (k*(z-p)+i) := by
  change _ ≤ (col y _).2.1
  rw [T.atCopy K P I]
  simp [produce,translated]

theorem inactiveSort (K : k ≤ q) (P : p < i) (I : i < z) (N : p ∉ middle w i)
    (J : p ≤ j) (L : j < i) (E : depth w j = depth w i)
    (S : compare (read w i false false) (read w j false false) ≠ .gt) :
    compare (read y (k*(z-p)+i) false false) (read y (k*(z-p)+j) false false) ≠ .gt := by
  have H := T.endAt
  have F := T.full K
  have B := T.deep P (by omega)
  have U : p < j := Nat.lt_of_le_of_ne J (fun e => by rw [← e] at E; omega)
  by_cases A : p ∈ middle w j
  · cases k with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add]
      exact (T.retainedOrder I L _ _ _ _ S).1
    | succ k =>
      have M := (minBound _ _ _ T.data.1).1
      have W := (orderHead (by omega) (by omega) S).1
      have R := (T.coords K J (by omega) (.inr A)).2.1
      have G := T.rawLevel K P I N
      have := Nat.mul_pos (show 0 < k+1 by omega) (show 0 < level w z-level w p by omega)
      rw [headLess (by omega) (by omega) (by omega) (by intro; omega)]
      decide
  · rw [T.inactiveRead K P I N,T.inactiveRead K U (by omega) A]
    exact S

theorem inactiveCheck (K : k ≤ q) (P : p < i) (I : i < z) (N : p ∉ middle w i)
    {s : Bool} (g : accepted w s = true) : checkAt y s (k*(z-p)+i) = true := by
  have H := T.endAt
  have ok := List.all_eq_true.mp g i (List.mem_range.mpr (by omega))
  have D := T.depthAll K (Nat.le_of_lt P) I
  have M := T.rawLevel K P I N
  have C := T.copyColour K (Nat.le_of_lt P) I
  have B := T.deep P (Nat.le_of_lt I)
  obtain ⟨x,U,V,A,R⟩ := T.bottomHit K P (Nat.le_of_lt I) B
  change (bottom w i).head? = some x at A
  rw [← D] at R
  change (bottom y (k*(z-p)+i)).head? = some (k*(z-p)+x) at R
  obtain ⟨j,J,L,X,Y⟩ := T.nearCopy K P (Nat.le_of_lt I) B
  rw [← D] at Y
  unfold nearAt at X Y
  have E : middle y (k*(z-p)+i) = (middle w i).map (returnAt p (k*(z-p))) :=
    (T.inactiveScan K P I N false).1
  have S := T.inactiveScan K P I N true
  have F := T.inactiveCaller K P I N
  unfold caller at F
  unfold checkAt at ok ⊢
  dsimp only
  simp only [Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  refine ⟨⟨⟨⟨⟨by rwa [M,C],?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [A] at b
    simp only [R,D,M,T.depthAll K U (Nat.lt_trans V I)]
    have := T.raisedLevel K U (by omega)
    simp at b ⊢
    omega
  · rw [E,List.head?_map,M,C]
    cases G : (middle w i).head? with
    | none => rw [G] at c; exact c
    | some l =>
      have Z := scanLt w i false l (List.mem_of_mem_head? G)
      rw [G] at c
      simpa only [Option.map_some,T.returnColour K (Nat.lt_trans Z I)] using c
  · rw [X] at d
    rw [Y]
    simp only [D,T.depthAll K J (Nat.lt_trans L I)]
    simp only [Bool.or_eq_true,bne_iff_ne] at d ⊢
    by_cases Q : depth w j = depth w i
    · exact .inr (T.inactiveSort K P I N J L Q (d.resolve_left (by simp [Q])))
    · exact .inl (by omega)
  · rw [S.1,List.head?_map,M]
    cases G : (minima (level w) true (level w i) (bottom w i)).head? with
    | none => rfl
    | some l =>
      have h := List.mem_of_mem_head? G
      have Z := scanLt w i true l h
      have W : level y (returnAt p (k*(z-p)) l) = level w l := by
        unfold returnAt
        split
        · rename_i u
          exact T.rawLevel K u (by omega) (S.2 l h u)
        · exact T.oldLevel (by omega)
      rw [G] at e
      simp only [Option.map_some,W,Bool.or_eq_true] at e ⊢
      exact e.imp_right (T.inactiveGuard K P I N Z (S.2 l h) false)
  · rw [F,C]
    cases G : (minima (level w) true (level w i) (bottom w i)).find?
        (fun j => decide (colour w j ≤ colour w i)) with
    | none => rfl
    | some l =>
      have h := List.mem_of_find?_eq_some G
      have Z := scanLt w i true l h
      rw [G] at f
      simp only [Option.map_some,T.returnColour K (Nat.lt_trans Z I),Bool.or_eq_true] at f ⊢
      exact f.imp_right (T.inactiveGuard K P I N Z (S.2 l h) s)

-- Only proper active positions in new blocks remain.
theorem activeRemaining {s : Bool} (ok : accepted w s = true) :
    accepted y s = true ↔
      ∀ k j, 0 < k → k ≤ q → j < z → p ∈ middle w j →
        checkAt y s (k*(z-p)+j) = true := by
  rw [T.remaining ok]
  constructor
  · exact fun h k j l K J A => h k j l K (earlier A) J
  · intro h k j l K P J
    by_cases A : p ∈ middle w j
    · exact h k j l K J A
    · exact T.inactiveCheck K P J A ok

theorem noActive {s : Bool} (ok : accepted w s = true)
    (noneActive : ∀ j, p < j → j < z → p ∉ middle w j) : accepted y s = true :=
  (T.activeRemaining ok).mpr fun _ j _ _ J A => False.elim (noneActive j (earlier A) J A)

#print axioms inactiveRead
#print axioms inactiveCheck
#print axioms activeRemaining
#print axioms noActive
end BM4Names.Cross.Cut

namespace BM4Names.Cross.Example
open BM4CutWitness BM4Scan

def lowSource : Word := [(0,0,0),(1,1,1),(2,0,0),(1,1,1)]
def lowOutput : Word := [(0,0,0),(1,1,1),(2,0,0),
  (1,1,0),(2,2,1),(3,0,0),(2,2,0),(3,3,1),(4,0,0)]

theorem originalPivot :
    accepted lowSource true = true ∧ accepted lowSource false = true ∧
    expandTop lowSource 2 = some lowOutput ∧
    bottom lowOutput 8 = [7,6,3,0] ∧ caller lowOutput 8 = some 0 ∧
    accepted lowOutput true = true ∧ accepted lowOutput false = true := by
  decide +kernel

#print axioms originalPivot
end BM4Names.Cross.Example

namespace BM4Names.Cross.Cut
open BM4CutWitness BM4Scan BM4Support.Prune
variable {w y : Word} {p z q k j i b c a d m n δ : Nat}

-- One common mask tracks entries below a first inactive node.
-- Each reading has its own mask for ordinary or strict exits.
def covers (g h : Mask) := ∀ d, h d = true → g d = true

def raised (b δ : Nat) (h : Mask) (d m : Nat) :=
  if decide (m ≤ b) || h d then m else m+δ

theorem raisedCompare (b δ : Nat) (h : Mask) (d m n : Nat) :
    compare (raised b δ h d m) (raised b δ h d n) = compare m n := by
  by_cases H : h d = true
  · simp [raised,H]
  simp [raised,H]
  split <;> split <;> first | rfl |
    (apply Nat.compare_eq_iff_eq.mpr; omega) |
    (rcases Nat.lt_trichotomy m n with l|l|l
     · rw [Nat.compare_eq_lt.mpr l,Nat.compare_eq_lt.mpr (by omega)]
     · subst n; simp_all
     · rw [Nat.compare_eq_gt.mpr l,Nat.compare_eq_gt.mpr (by omega)])

theorem lineSign (b δ : Nat) (h : Mask) (a c d e m n t u : Nat) (l r : Bool)
    (L : l = false → raised b δ h d m = m+δ)
    (R : r = false → raised b δ h e n = n+δ) :
    compare (line (a+δ) d (raised b δ h d m) t l) (line (c+δ) e (raised b δ h e n) u r) =
    compare (line a d m t l) (line c e n u r) := by
  by_cases E : d = e
  · subst e
    cases l <;> cases r <;>
      simp [line,List.compare_cons_cons,L,R,raisedCompare,Nat.add_sub_add_right] <;> rfl
  · have ne : compare d e ≠ .eq := fun H => E (Std.LawfulEqOrd.compare_eq_iff_eq.mp H)
    cases Z : compare d e <;> first | contradiction |
      (cases l <;> cases r <;> simp [line,List.compare_cons_cons,Z])

def highRoot (b : Nat) (root : Bool) (xs : Word) :=
  ∀ d m t ys, xs = (d,m,t)::ys → root = true → b < m

theorem stepMask {g h : Mask} (H : covers g h) (B : b < a)
    (r : Bool) (P : r = true → b < m) (d δ : Nat) :
    let l := !r && decide (m < a)
    let l' := !r && decide (raised b δ h d m < a+δ)
    (l' || g d) = (l || g d) ∧
    ((l || g d) = false → raised b δ h d m = m+δ) ∧
    covers (push g d l) (push h d (decide (m ≤ b))) := by
  dsimp only
  have E : (decide (m ≤ b) || h d) = true →
      ((!r && decide (m < a)) || g d) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    rintro (e|e)
    · left
      have R : r = false := by cases r <;> simp_all <;> omega
      simp [R]; omega
    · exact .inr (H d e)
  refine ⟨?_,?_,?_⟩
  · by_cases G : g d = true
    · simp [G]
    have K : h d = false := by cases A : h d with
      | false => rfl
      | true => exact False.elim (G (H d A))
    by_cases M : m ≤ b
    · simp [raised,M,show m < a by omega,show m < a+δ by omega]
    · simp [raised,M,K]
  · intro l
    unfold raised
    split
    · rename_i e; rw [E e] at l; contradiction
    · rfl
  · intro x
    unfold push
    split
    · exact E
    · exact H _

theorem hiddenStop {g h : Mask} {l i : Bool}
    (H : covers (push g d l) (push h d i)) (B : (l || g d) = false) :
    (i || h d) = false := by
  have E := H (d+1)
  simp only [push,Nat.lt_succ_self,ite_true,B,Bool.false_eq_true] at E
  simpa using E

theorem sharedMask {h g f : Mask} (H : covers g h) (G : covers f h)
    {r : Bool} (A : b < a) (C : b < c) (u v δ : Nat)
    {xs ys : Word} (X : highRoot b r xs) (Y : highRoot b r ys) :
    compare (render (u+δ) (a+δ) g r (liftAt b δ h xs))
      (render (v+δ) (c+δ) f r (liftAt b δ h ys)) =
    compare (render u a g r xs) (render v c f r ys) := by
  induction xs generalizing ys r h g f with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases y; rfl
  | cons x xs ih =>
    obtain ⟨d,m,t⟩ := x
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨e,n,s⟩ := y
      obtain ⟨L,Q,U⟩ := stepMask H A r (X _ _ _ _ rfl) d δ
      obtain ⟨R,W,V⟩ := stepMask G C r (Y _ _ _ _ rfl) e δ
      let l := !r && decide (m < a)
      let o := !r && decide (n < c)
      let l' := !r && decide (raised b δ h d m < a+δ)
      let o' := !r && decide (raised b δ h e n < c+δ)
      let i := decide (m ≤ b)
      let j := decide (n ≤ b)
      change (l' || g d) = (l || g d) at L
      change (o' || f e) = (o || f e) at R
      simp only [liftAt,render,List.compare_cons_cons]
      change (compare (line (u+δ) d (raised b δ h d m) t (l' || g d))
          (line (v+δ) e (raised b δ h e n) s (o' || f e))).then
        (compare (render (u+δ) (a+δ) (push g d l') false (liftAt b δ (push h d i) xs))
          (render (v+δ) (c+δ) (push f e o') false (liftAt b δ (push h e j) ys))) =
        (compare (line u d m t (l || g d)) (line v e n s (o || f e))).then
        (compare (render u a (push g d l) false xs) (render v c (push f e o) false ys))
      rw [L,R,samePush L,samePush R,lineSign b δ h _ _ _ _ _ _ _ _ _ _ Q W]
      cases E : compare (line u d m t (l || g d)) (line v e n s (o || f e)) with
      | lt | gt => rfl
      | eq =>
        have Z := Std.LawfulEqOrd.compare_eq_iff_eq.mp E
        obtain ⟨de,tag⟩ := sameTag Z
        subst e
        have K : push h d i = push h d j := by
          apply samePush
          cases B : (l || g d) with
          | true =>
            rw [B] at tag Z
            rw [← tag] at Z
            have mn : m = n := by simp [line] at Z; exact Z.1
            simp [i,j,mn]
          | false =>
            rw [B] at tag
            exact (hiddenStop U B).trans (hiddenStop V tag.symm).symm
        rw [← K] at V ⊢
        exact ih U V (by simp [highRoot]) (by simp [highRoot])

def initialMask (norm : Bool) : Mask := fun _ => !norm
def view (a : Nat) (norm s : Bool) (xs : Word) :=
  render a (a+s.toNat) (initialMask norm) true xs

theorem rawRender (u v : Nat) (r : Bool) (xs : Word) :
    render u v (initialMask false) r xs = flat xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d,m,t⟩ := x
    have H (l : Bool) : push (initialMask false) d l = initialMask false := by
      funext i; simp [initialMask,push]
    simp [render,H,ih,flat,line,show initialMask false d = true by rfl]

theorem viewRead (w : Word) (i : Nat) (a s : Bool) :
    read w i a s = view (level w i) a s (cells w i) := by
  cases a
  · rw [view,rawRender,← flatRead]; simp [BM4CutWitness.read]
  · exact renderRead w i s

def virtual (w : Word) (p i off δ : Nat) (a s : Bool) :=
  view (level w i+δ) a s ((subtree w i).map (localCol w p i off δ))

theorem liftedCells (P : p ∈ middle w i) (off δ : Nat) :
    (subtree w i).map (localCol w p i off δ) =
      liftAt (level w p) δ clear (cells w i) := by
  obtain ⟨pre,_⟩ := interval w i
  have E := lifted P off δ i _ _ (Nat.le_refl _) pre (by intros; omega)
    (fun j hj => by
      unfold subtree at hj
      have L := List.all_eq_true.mp List.all_takeWhile j hj
      simpa using L)
  rw [start] at E
  exact E

theorem rootHigh (P : p ∈ middle w i) : highRoot (level w p) true (cells w i) := by
  intro d m t ys E _
  unfold cells subtree at E
  rw [List.range_eq_range',List.drop_range'] at E
  simp only [Nat.mul_one,Nat.zero_add] at E
  cases G : w.length-i with
  | zero => simp [G] at E
  | succ n =>
    simp [G,List.range'_succ,rel] at E
    have := (minBound _ _ _ P).1
    omega

theorem internalSign (P : p ∈ middle w i) (Q : p ∈ middle w j)
    (off δ : Nat) (l r s t : Bool) :
    compare (virtual w p i off δ l s) (virtual w p j off δ r t) =
      compare (read w i l s) (read w j r t) := by
  have A := (minBound _ _ _ P).1
  have B := (minBound _ _ _ Q).1
  rw [viewRead,viewRead,virtual,virtual,liftedCells P,liftedCells Q]
  unfold view
  rw [Nat.add_right_comm (level w i) δ s.toNat,Nat.add_right_comm (level w j) δ t.toNat]
  exact sharedMask (by simp [covers,clear]) (by simp [covers,clear])
    (by omega) (by omega) _ _ _ (rootHigh P) (rootHigh Q)

#print axioms internalSign

-- The actual reading agrees up to the boundary. If the
-- restored leaf was visible in the list, the change is strict.
structure Boundary (n : Nat) (x y : Key) : Prop where
  fixed : x.take n = y.take n
  len : y.length ≤ n+1
  changed : compare x y = .lt ∨ (x = y ∧ y.length ≤ n)

theorem prepend {x y : Key} (B : Boundary n x y) (a : List Nat) :
    Boundary (n+1) (a::x) (a::y) := by
  obtain ⟨F,L,C⟩ := B
  exact ⟨by simp [F],by simpa using L,by simpa [List.compare_cons_cons] using C⟩

theorem finalLine (b a d m t u : Nat) (r : Bool) (h : Mask) (xs : Word) (H : t < u) :
    Boundary 0 (render b a h r ((d,m,t)::xs)) (render b a h r [(d,m,u)]) := by
  refine ⟨rfl,by simp [render],.inl ?_⟩
  rw [render,render,List.compare_cons_cons]
  unfold line; split <;> simp [List.compare_cons_cons,Nat.compare_eq_lt.mpr H]

variable (T : Cut w y p z q)
include T

theorem blockBoundary (K : k ≤ q) (P : p ∈ middle w i) (I : i < z)
    (l s : Bool) :
    Boundary (z-i) (read y (k*(z-p)+i) l s)
      (virtual w p i (k*(depth w z-depth w p)) (k*(level w z-level w p)) l s) := by
  let r := k*(z-p)
  let off := k*(depth w z-depth w p)
  let δ := k*(level w z-level w p)
  let F := localCol w p i off δ
  have B := earlier P
  have A := T.atCopy K (Nat.le_of_lt B) I
  obtain ⟨D,M,_⟩ := T.coords K (Nat.le_of_lt B) I (.inr P)
  have Y := T.full K
  have aux (n j : Nat) (J : i ≤ j) (E : j+n=z) (b a : Nat) (h : Mask) (root : Bool) :
      Boundary n
        (render b a h root (slice y (r+i) (r+j) (y.length-(r+j)) (rel y (r+i))))
        (render b a h root (slice w i j (n+1) F)) := by
    induction n generalizing j h root with
    | zero =>
      simp at E
      subst j
      by_cases W : r+z < y.length
      · have R := T.attachment K W
        obtain ⟨Z,U,_,C⟩ := T.data
        have G : rel y (r+i) (r+z) =
            (depth w z+off-(depth w i+off),level w z+δ,colour w p) := by
          unfold rel
          simp only [col,Prod.mk.injEq] at R
          unfold r off δ
          rw [R.1,R.2.1,R.2.2,D]
        have V : F z = (depth w z+off-(depth w i+off),level w z+δ,colour w z) := by
          have R : p ∈ bottom w i := (minBound _ _ _ P).2
          simp [F,localCol,translated,R,U,Z]
        have U' : depth y (r+z) = depth w z+off := T.depthCopy K T.data.2.2.1 (Nat.le_refl _) W
        rw [show y.length-(r+z) = (y.length-(r+z+1))+1 by omega]
        have test : (r+z == r+i || depth y (r+i) < depth y (r+z)) =
            (z == i || depth w i < depth w z) := by
          rw [U']; unfold r off; rw [D]; apply Bool.eq_iff_iff.mpr; simp
        simp only [slice,List.range'_succ,List.takeWhile_cons,test]
        split
        · rw [List.map_cons,G,List.map_cons,V]
          exact finalLine _ _ _ _ _ _ _ _ _ C
        · exact ⟨rfl,by simp [render],.inr ⟨rfl,by simp [render]⟩⟩
      · rw [show y.length-(r+z) = 0 by omega]
        simp only [slice,List.range'_succ,List.takeWhile_cons]
        split
        · exact ⟨rfl,by simp [render],.inl rfl⟩
        · exact ⟨rfl,by simp [render],.inr ⟨rfl,by simp [render]⟩⟩
    | succ n ih =>
      have Z : j < z := by omega
      have X : rel y (r+i) (r+j) = F j := by
        change ((col y _).1-(col y _).1,(col y _).2) = _
        unfold r
        rw [A,T.atCopy K (by omega) Z]
        rfl
      have test : (r+j == r+i || depth y (r+i) < depth y (r+j)) =
          (j == i || depth w i < depth w j) := by
        unfold r
        rw [T.depthAll K (by omega) Z,D]
        apply Bool.eq_iff_iff.mpr; simp
      have W : r+j < y.length := by unfold r; omega
      rw [show y.length-(r+j) = (y.length-(r+j+1))+1 by omega]
      unfold slice at ih ⊢
      rw [List.range'_succ,List.range'_succ (s:=j),List.takeWhile_cons,List.takeWhile_cons,test]
      split
      · rw [List.map_cons,List.map_cons,X,Nat.add_assoc r j 1]
        obtain ⟨d,m,t⟩ := F j
        rw [render,render]
        exact prepend (ih (j+1) (by omega) (by omega) _ _) _
      · exact ⟨rfl,by simp [render],.inr ⟨rfl,by simp [render]⟩⟩
  rw [viewRead,virtual,view,view,M,cells,whole,whole,show w.length-i=z-i+1 by rw [T.endAt]; omega]
  exact aux (z-i) i (Nat.le_refl _) (by omega) _ _ _ _

omit T in
theorem preserve {x x' y y' : Key} (X : Boundary n x' x) (Y : Boundary m y' y)
    (L : n < m) (W : compare x y ≠ .gt) :
    compare x' y' ≠ .gt ∧ (compare x y = .lt → compare x' y' = .lt) := by
  have B := X.len
  have Q := weakRight _ _ _ _ (by omega) Y.fixed.symm W
  rcases X.changed with D|⟨rfl,S⟩
  · have R : compare x' y' = .lt := by
      cases E : compare x y' with
      | gt => contradiction
      | lt => exact Std.TransCmp.lt_trans D E
      | eq => rwa [← Std.LawfulEqOrd.compare_eq_iff_eq.mp E]
    exact ⟨by rw [R]; decide,fun _ => R⟩
  · exact ⟨Q,keepRight _ _ _ _ (by omega) Y.fixed.symm⟩

theorem internalOrder (K : k ≤ q) (P : p ∈ middle w i) (Q : p ∈ middle w j)
    (I : i < z) (J : j < i) (l r s t : Bool)
    (W : compare (read w i l s) (read w j r t) ≠ .gt) :
    compare (read y (k*(z-p)+i) l s) (read y (k*(z-p)+j) r t) ≠ .gt ∧
    (compare (read w i l s) (read w j r t) = .lt →
      compare (read y (k*(z-p)+i) l s) (read y (k*(z-p)+j) r t) = .lt) := by
  have A := T.blockBoundary K P I l s
  have B := T.blockBoundary K Q (Nat.lt_trans J I) r t
  have R := preserve A B (by omega) (by rwa [internalSign P Q])
  rwa [internalSign P Q] at R

theorem internalGuard (K : k ≤ q) (P : p ∈ middle w i) (Q : p ∈ middle w j)
    (I : i < z) (J : j < i) (s : Bool)
    (G : BM4CutWitness.guard w i j s = true) :
    BM4CutWitness.guard y (k*(z-p)+i) (k*(z-p)+j) s = true := by
  have A := T.coords K (Nat.le_of_lt (earlier P)) I (.inr P)
  have B := T.coords K (Nat.le_of_lt (earlier Q)) (Nat.lt_trans J I) (.inr Q)
  simp only [BM4CutWitness.guard,A.2.1,B.2.1,Nat.add_lt_add_iff_right,beq_iff_eq] at G ⊢
  exact (T.internalOrder K P Q I J _ _ _ _ (by rw [G]; decide)).2 G

#print axioms internalOrder
#print axioms internalGuard

omit T in
theorem markTail (a : Nat) (h : Mask) (xs : Word) :
    render a a h false xs = mark a h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d,m,t⟩ := x
    simp [render,mark,ih,line]

omit T in
theorem standardView (P : p ∈ middle w i) (off δ : Nat) :
    virtual w p i off δ true false = restored w p i off δ := by
  rw [virtual,restored,view]
  cases H : subtree w i with
  | nil => rfl
  | cons x xs =>
    have E := (interval w i).1
    rw [H] at E
    cases Z : w.length-i with
    | zero => simp [Z] at E
    | succ n =>
      rw [Z,List.range'_succ,List.cons_prefix_cons] at E
      obtain ⟨rfl,_⟩ := E
      have A : (localCol w p x off δ x).2.1 = level w x+δ := by
        simp [localCol,translated,P]
      obtain ⟨d,m,t,R⟩ : ∃ d m t, localCol w p x off δ x = (d,m,t) :=
        ⟨_,_,_,rfl⟩
      rw [R] at A
      change m = _ at A
      rw [List.map_cons,R,A,render,mark]
      simp only [Bool.toNat_false,Nat.add_zero,markTail]
      simp [line,initialMask,clear]; rfl

theorem pivotPrefix (K : k ≤ q) :
    (read y (k*(z-p)+p) true true).take (z-p) = (read w p true true).take (z-p) := by
  have P := T.data.2.2.1
  have F := T.full K
  have H := T.prefixRead (Nat.zero_le k) K true true (.inr rfl) (.inr rfl)
  rw [List.prefix_iff_eq_take] at H
  have L := congrArg (List.take (z-p)) H
  rw [List.take_take,T.sizeRead K,Nat.min_eq_left (by omega)] at L
  simp only [Nat.zero_mul,Nat.zero_add] at L
  rw [L,← readEq y P,T.retained,readEq w P]

theorem pivotGuard (K : k ≤ q) (P : p ∈ middle w i) (I : i < z)
    (G : BM4CutWitness.guard w i p true = true) :
    BM4CutWitness.guard y (k*(z-p)+i) (k*(z-p)+p) true = true := by
  have J := earlier P
  have D := (minBound _ _ _ P).1
  have M := (T.coords K (Nat.le_of_lt J) I (.inr P)).2.1
  have B := (T.coords K (Nat.le_refl p) T.data.2.2.1 (.inl rfl)).2.1
  simp only [BM4CutWitness.guard,M,B,Nat.add_lt_add_iff_right,D,decide_true,beq_iff_eq] at G ⊢
  let off := k*(depth w z-depth w p)
  let δ := k*(level w z-level w p)
  have S : compare (virtual w p i off δ true false) (read w p true true) = .lt := by
    rwa [standardView P,restoredSign w p i p off δ true P (Nat.le_refl _)]
  have X := T.blockBoundary K P I true false
  have F := (T.pivotPrefix K).symm
  have L := X.len
  rcases X.changed with A|⟨E,U⟩
  · have R := weakRight (virtual w p i off δ true false) _ _ _ (by have : (virtual w p i off δ true false).length ≤ z-i+1 := L; omega)
      F (by rw [S]; decide)
    cases Z : compare (virtual w p i off δ true false) (read y (k*(z-p)+p) true true) with
    | gt => exact False.elim (R Z)
    | lt => exact Std.TransCmp.lt_trans A Z
    | eq => rw [← Std.LawfulEqOrd.compare_eq_iff_eq.mp Z]; exact A
  · rw [E]
    exact keepRight _ _ _ _ (Nat.lt_of_le_of_lt U (by omega)) F S

theorem activeHead (K : k ≤ q) (P : p ∈ middle w i) (I : i < z) (t : Bool) :
    ∃ j, p ≤ j ∧ j < i ∧ (j = p ∨ p ∈ middle w j) ∧
      (minima (level w) t (level w i) (bottom w i)).head? = some j ∧
      (minima (level y) t (level y (k*(z-p)+i)) (bottom y (k*(z-p)+i))).head? =
        some (k*(z-p)+j) := by
  obtain ⟨D,L,_⟩ := T.coords K (Nat.le_of_lt (earlier P)) I (.inr P)
  simp only [firstMin,bottom,D,L]
  refine T.hit K (earlier P) (Nat.le_of_lt I) P
    (fun x => decide (x < level w i) || (t && x == level w i))
    (fun x => decide (x < level w i+k*(level w z-level w p)) ||
      (t && x == level w i+k*(level w z-level w p))) ?_ ?_
  · intro x l; simp [l]
  · intro x; apply Bool.eq_iff_iff.mpr; simp

theorem activeParent (K : k ≤ q) (P : p ∈ middle w i) (I : i < z) :
    ∃ j, p ≤ j ∧ j < i ∧ (j = p ∨ p ∈ middle w j) ∧
      (bottom w i).head? = some j ∧
      (bottom y (k*(z-p)+i)).head? = some (k*(z-p)+j) := by
  obtain ⟨j,A,B,C,U,V⟩ := T.hit K (earlier P) (Nat.le_of_lt I) P
    (fun _ => true) (fun _ => true) (by simp) (by simp)
  have D := T.depthAll K (Nat.le_of_lt (earlier P)) I
  have R (xs : List Nat) : xs.find? (fun _ => true) = xs.head? := by cases xs <;> rfl
  refine ⟨j,A,B,C,?_,?_⟩
  · simpa [first,R,bottom,before] using U
  · simpa [first,R,bottom,before,D] using V

omit T in
theorem activeAbove (P : p ∈ middle w i) (B : j ∈ bottom w i) (L : p < j) :
    p ∈ middle w j := by
  have D := (minBound _ _ _ B).1
  have J := beforeLt (depth w) i (depth w i) j B
  exact activeAncestor L J D
    (fun _ a l => (minBound _ _ _ (between B a (Nat.le_of_lt l))).1) P

theorem activeCallerGuard (K : k ≤ q) (P : p ∈ middle w i) (I : i < z)
    (ok : accepted w true = true) (E : caller w i = some j)
    (C : colour w j = colour w i) :
    BM4CutWitness.guard y (k*(z-p)+i) (move p (k*(z-p)) j) true = true := by
  have Z := T.endAt
  have G := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  unfold checkAt at G
  simp only [Bool.and_eq_true] at G
  have V := G.2
  have B : j ∈ bottom w i := (shrink _ _ _ _).subset (List.mem_of_find?_eq_some E)
  have J := chainLt w i j B
  unfold move
  split
  · rename_i h; exact outsideCaller T K ok I P h E C
  · rename_i h
    unfold caller at E
    simp [E,C] at V
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with e|e
    · subst j; exact T.pivotGuard K P I V
    · exact T.internalGuard K P (activeAbove P B e) I J true V

theorem activeCheck (K : k ≤ q) (P : p ∈ middle w i) (I : i < z)
    (ok : accepted w true = true) : checkAt y true (k*(z-p)+i) = true := by
  have H := T.endAt
  have G := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  have L := earlier P
  obtain ⟨D,M,C⟩ := T.coords K (Nat.le_of_lt L) I (.inr P)
  obtain ⟨x,U,V,A,X,Y⟩ := T.activeParent K P I
  obtain ⟨j,J,R,_,W,Q,S⟩ := T.nearHit K L (Nat.le_of_lt I) P
  rw [← D] at S
  unfold nearAt at Q S
  have F := T.selected K ok I P
  unfold caller at F
  unfold checkAt at G ⊢
  dsimp only
  simp only [Bool.and_eq_true] at G ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,_⟩ := G
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [C,M]; simp at a ⊢; omega
  · obtain ⟨D',M',_⟩ := T.coords K U (Nat.lt_trans V I) A
    rw [X] at b
    simp [Y,D,M,D',M'] at b ⊢
    omega
  · obtain ⟨u,_,l,_,E,B⟩ := T.activeHead K P I false
    change (middle w i).head? = some u at E
    change (middle y (k*(z-p)+i)).head? = some (k*(z-p)+u) at B
    rw [E] at c
    simpa only [B,C,T.copyColour K (by assumption) (Nat.lt_trans l I)] using c
  · rw [Q] at d
    rw [S]
    simp only [D,T.depthAll K J (Nat.lt_trans R I),Bool.or_eq_true,bne_iff_ne] at d ⊢
    by_cases E : depth w j = depth w i
    · have O := d.resolve_left (by simp [E])
      have L' := (orderHead (by omega) (by omega) O).1
      have B : p ∈ middle w j := increase _ _ _ _ L' (W E)
      exact .inr (T.internalOrder K P B I R _ _ _ _ O).1
    · exact .inl (by omega)
  · obtain ⟨u,l,r,B,Z,Y'⟩ := T.activeHead K P I true
    have M' := (T.coords K l (Nat.lt_trans r I) B).2.1
    rw [Z] at e
    rw [Y']
    simp only [M,M',Bool.or_eq_true,bne_iff_ne] at e ⊢
    by_cases E : level w u = level w i
    · have A' : p ∈ middle w u := by
        rcases B with rfl|a'
        · have := (minBound _ _ _ P).1; omega
        · exact a'
      exact .inr (T.internalGuard K P A' I r false (e.resolve_left (by simp [E])))
    · exact .inl (by omega)
  · rw [F]
    cases E : (minima (level w) true (level w i) (bottom w i)).find?
        (fun j => decide (colour w j ≤ colour w i)) with
    | none => rfl
    | some u =>
      have Z := scanLt w i true u (List.mem_of_find?_eq_some E)
      have V' : colour y (move p (k*(z-p)) u) = colour w u := by
        unfold move
        split
        · exact T.oldColour (by omega)
        · exact T.copyColour K (by omega) (by omega)
      simp only [Option.map_some,C,V',Bool.or_eq_true,bne_iff_ne]
      by_cases W' : colour w u = colour w i
      · exact .inr (T.activeCallerGuard K P I ok E W')
      · exact .inl W'

theorem topClosure (ok : accepted w true = true) : accepted y true = true :=
  (T.activeRemaining ok).mpr fun _ _ _ K I P => T.activeCheck K P I ok

#print axioms pivotGuard
#print axioms activeCheck
#print axioms topClosure
end BM4Names.Cross.Cut

namespace BM4Names.Cross
open BM4CutWitness BM4Support.Prune

/-- Strict three-row top expansion, with no auxiliary cut data. -/
theorem expandTopStrict {w y : Word} {q : Nat}
    (ok : accepted w true = true) (out : expandTop w q = some y) :
    accepted y true = true ∧ result w y := by
  have H : 0 < w.length := by
    cases w with
    | nil => contradiction
    | cons => simp
  cases E : (top w (w.length-1)).head? with
  | none => unfold expandTop at out; dsimp only at out; rw [E] at out; contradiction
  | some p =>
    have T : Cut w y p (w.length-1) q := ⟨by omega,E,out⟩
    refine ⟨T.topClosure ok,?_⟩
    rw [T.word]
    exact topResult T.endAt q E

#print axioms expandTopStrict
end BM4Names.Cross

namespace BM4Names.Cross.Lower
open BM4CutWitness BM4Support.Prune BM4Scan Cut
variable {w y : Word} {p z q k j i d h : Nat}

-- A common description of the two lower moves. The offset
-- per block is zero at a bottom cut and positive at a middle cut.
def emit (w : Word) (h k i : Nat) : Column :=
  (depth w i+k*h,level w i,colour w i)

structure Repeat (w y : Word) (p z q h : Nat) : Prop where
  last : w.length = z+1
  path : p ∈ bottom w z
  drop : depth w p+h < depth w z ∨
    (depth w p+h = depth w z ∧ level w p < level w z)
  word : y = copies w p z q (emit w h)

namespace Repeat
variable (T : Repeat w y p z q h)
include T

theorem lt : p < z := chainLt w z p T.path

theorem deep (P : p < i) (Z : i ≤ z) : depth w p < depth w i :=
  (minBound _ _ _ (between T.path P Z)).1

theorem length : y.length = p+(q+1)*(z-p) := by
  have E := T.lt
  rw [T.word]
  change (w.take p ++ (List.range (q+1)).flatMap (block p z (emit w h))).length = _
  rw [List.length_append,List.length_take,blocksLen,T.last,Nat.min_eq_left (by omega)]

theorem full (K : k ≤ q) : k*(z-p)+z ≤ y.length := by
  have P := T.lt
  have L := Nat.mul_le_mul_right (z-p) (Nat.succ_le_succ K)
  simp only [Nat.succ_mul] at L
  rw [T.length,Nat.succ_mul]
  omega

theorem coords (K : k ≤ q) (L : p ≤ i) (H : i < z) :
    depth y (k*(z-p)+i) = depth w i+k*h ∧
    level y (k*(z-p)+i) = level w i ∧ colour y (k*(z-p)+i) = colour w i := by
  have F := T.full K
  have D := T.last
  suffices col y (k*(z-p)+i) = emit w h k i by simpa [col,emit] using this
  rw [T.word,atCol (by rw [← T.word]; omega)]
  unfold BM4Support.Prune.copies
  rw [List.getElem_append_right (by rw [List.length_take]; omega)]
  simp only [List.length_take,Nat.min_eq_left (show p ≤ w.length by omega)]
  exact blocksAt _ (by omega) L H _

theorem retained : y.take z = w.take z := by
  have l := T.lt
  have E : block p z (emit w h) 0 = (List.range (z-p)).map (fun j => col w (p+j)) := by
    simp [block,emit,col]
  have W : y = w.take p ++ (List.range (q+1)).flatMap (block p z (emit w h)) := T.word
  rw [W,List.range_succ_eq_map,List.flatMap_cons,← List.append_assoc,E,
    firstBlock (by omega) (by rw [T.last]; omega)]
  have L : (w.take z).length = z := by rw [List.length_take,T.last]; omega
  rw [List.take_append_of_le_length (by omega),List.take_take,Nat.min_self]

theorem original (I : i < z) :
    depth y i = depth w i ∧ level y i = level w i ∧ colour y i = colour w i := by
  rw [← depthEq y I,← levelEq y I,← colourEq y I,T.retained,depthEq w I,levelEq w I,colourEq w I]
  simp

theorem locate (R : p ≤ i) (I : i < y.length) :
    ∃ k j, k ≤ q ∧ p ≤ j ∧ j < z ∧ i = k*(z-p)+j := by
  let k := (i-p)/(z-p)
  have P := T.lt
  have E := Nat.div_add_mod (i-p) (z-p)
  rw [Nat.mul_comm] at E
  have M := Nat.mod_lt (i-p) (show 0 < z-p by omega)
  change k*(z-p)+(i-p)%(z-p) = i-p at E
  rw [T.length] at I
  refine ⟨k,p+(i-p)%(z-p),?_,by omega,by omega,by omega⟩
  apply Nat.le_of_not_gt
  intro L
  have := Nat.mul_le_mul_right (z-p) (show q+1 ≤ k by omega)
  omega

theorem across (K : k ≤ q) (Y : k*(z-p)+z < y.length) :
    depth y (k*(z-p)+z) = depth w p+h+k*h ∧ level y (k*(z-p)+z) = level w p := by
  have P := T.lt
  have N : k+1 ≤ q := by
    by_cases E : k = q
    · subst k; rw [T.length,Nat.succ_mul] at Y; omega
    · omega
  obtain ⟨D,M,_⟩ := T.coords N (Nat.le_refl p) P
  rw [Nat.succ_mul,Nat.succ_mul,show k*(z-p)+(z-p)+p=k*(z-p)+z by omega] at D
  rw [Nat.succ_mul,show k*(z-p)+(z-p)+p=k*(z-p)+z by omega] at M
  exact ⟨by omega,M⟩

omit T in
theorem lowerLast {a b d e m n : Nat} (B : b ≤ a) (g : Mask) (t u : Nat) (xs : Word)
    (H : d < e ∨ (d = e ∧ m < n)) :
    Boundary 0 (render b a g false ((d,m,t)::xs)) (render b a g false [(e,n,u)]) := by
  refine ⟨rfl,by simp [render],.inl ?_⟩
  rw [render,render,List.compare_cons_cons]
  rcases H with L|⟨rfl,L⟩
  · unfold line
    split <;> split <;> simp [List.compare_cons_cons,Nat.compare_eq_lt.mpr L]
  · by_cases G : g d = true
    · simp [G,line,List.compare_cons_cons,Nat.compare_eq_lt.mpr L]
    by_cases M : m < a
    · by_cases N : n < a
      · simp [G,M,N,line,List.compare_cons_cons,Nat.compare_eq_lt.mpr L]
      · simp [G,M,N,line,List.compare_cons_cons]; rfl
    · have N : ¬ n < a := by omega
      simp [G,M,N,line,List.compare_cons_cons,Nat.compare_eq_lt.mpr (show m-b < n-b by omega)]

-- Either a translated block or the whole retained interval
-- in block zero. The terminal drop can change the display tag.
theorem boundary (K : k ≤ q) (P : p ≤ i ∨ k = 0) (I : i < z) (l s : Bool) :
    Boundary (z-i) (read y (k*(z-p)+i) l s) (read w i l s) := by
  let r := k*(z-p)
  have A (x : Nat) (L : i ≤ x) (Z : x < z) :
      depth y (r+x) = depth w x+k*h ∧ level y (r+x) = level w x ∧ colour y (r+x) = colour w x := by
    rcases P with E|rfl
    · exact T.coords K (by omega) Z
    · simpa [r] using T.original Z
  obtain ⟨D,M,_⟩ := A i (Nat.le_refl _) I
  have Y : r+z ≤ y.length := T.full K
  have aux (n j : Nat) (J : i ≤ j) (E : j+n=z) (b a : Nat) (B : b ≤ a)
      (g : Mask) (root : Bool) (R : root = true → j=i) :
      Boundary n
        (render b a g root (slice y (r+i) (r+j) (y.length-(r+j)) (rel y (r+i))))
        (render b a g root (slice w i j (n+1) (rel w i))) := by
    induction n generalizing j g root with
    | zero =>
      simp at E; subst j
      have U : root = false := by cases root <;> simp_all only [true_implies] <;> omega
      subst root
      by_cases W : r+z < y.length
      · have d : depth y (r+z) = depth w p+h+k*h := (T.across K W).1
        have m : level y (r+z) = level w p := (T.across K W).2
        have H := T.drop
        rw [show y.length-(r+z) = (y.length-(r+z+1))+1 by omega]
        simp only [slice,List.range'_succ,List.takeWhile_cons,D,d,
          show (r+z == r+i) = false by simp; omega,show (z == i) = false by simp; omega,
          Bool.false_or,decide_eq_true_eq]
        split
        · rename_i h1
          rw [ite_eq_left (by omega),List.map_cons,List.map_cons]
          unfold rel
          apply lowerLast B
          rw [D,d,m]
          omega
        · split
          · exact ⟨rfl,by simp [render,rel],.inl rfl⟩
          · exact ⟨rfl,by simp [render],.inr ⟨rfl,by simp [render]⟩⟩
      · rw [show y.length-(r+z) = 0 by omega]
        simp only [slice,List.range'_succ,List.takeWhile_cons]
        split
        · exact ⟨rfl,by simp [render,rel],.inl rfl⟩
        · exact ⟨rfl,by simp [render],.inr ⟨rfl,by simp [render]⟩⟩
    | succ n ih =>
      have Z : j < z := by omega
      obtain ⟨F,L,C⟩ := A j J Z
      have X : rel y (r+i) (r+j) = rel w i j := by simp [rel,D,F,L,C]; omega
      have test : (r+j == r+i || depth y (r+i) < depth y (r+j)) =
          (j == i || depth w i < depth w j) := by
        rw [D,F]
        apply Bool.eq_iff_iff.mpr; simp
      rw [show y.length-(r+j) = (y.length-(r+j+1))+1 by omega]
      unfold slice at ih ⊢
      rw [List.range'_succ,List.range'_succ (s:=j),List.takeWhile_cons,List.takeWhile_cons,test]
      split
      · rw [List.map_cons,List.map_cons,X,Nat.add_assoc r j 1]
        obtain ⟨d,m,t⟩ := rel w i j
        rw [render,render]
        exact prepend (ih (j+1) (by omega) (by omega) _ false (by simp)) _
      · exact ⟨rfl,by simp [render],.inr ⟨rfl,by simp [render]⟩⟩
  change Boundary _ (read y (r+i) l s) _
  rw [viewRead,viewRead,view,view,M,cells,cells,whole,whole,show w.length-i=z-i+1 by rw [T.last]; omega]
  exact aux (z-i) i (Nat.le_refl _) (by omega) _ _ (by omega) _ true (by simp)

theorem moved (K : k ≤ q) (I : i < z) :
    level y (move p (k*(z-p)) i) = level w i ∧
    colour y (move p (k*(z-p)) i) = colour w i := by
  unfold move
  split
  · exact (T.original I).2
  · exact (T.coords K (by omega) I).2

theorem movedBound (K : k ≤ q) (I : i < z) (l s : Bool) :
    Boundary (z-i) (read y (move p (k*(z-p)) i) l s) (read w i l s) := by
  unfold move
  split
  · simpa using T.boundary (Nat.zero_le q) (.inr rfl) I l s
  · exact T.boundary K (.inl (by omega)) I l s

theorem guardMove (K : k ≤ q) (I : i < z) (J : j < i) (s : Bool)
    (G : BM4CutWitness.guard w i j s = true) :
    BM4CutWitness.guard y (move p (k*(z-p)) i) (move p (k*(z-p)) j) s = true := by
  simp only [BM4CutWitness.guard,(T.moved K I).1,(T.moved K (Nat.lt_trans J I)).1,
    beq_iff_eq] at G ⊢
  exact (preserve (T.movedBound K I _ _) (T.movedBound K (Nat.lt_trans J I) _ _)
    (by omega) (by rw [G]; decide)).2 G

-- Repetitions at the same depth are transparent to the strict
-- bottom search. A weak depth search stops at the preceding root.
theorem skip (J : p ≤ j) (Z : j ≤ y.length) :
    before (depth y) j (depth w p) = bottom w p := by
  induction j with
  | zero =>
    have : p = 0 := by omega
    subst p; rfl
  | succ j ih =>
    by_cases E : j+1 = p
    · rw [E,← (T.original T.lt).1]
      change bottom y p = bottom w p
      rw [← bottomEq y T.lt,T.retained,bottomEq w T.lt]
    have L : p ≤ j := by omega
    obtain ⟨k,x,K,U,V,R⟩ := T.locate L (by omega)
    have D : depth w p ≤ depth y j := by
      rw [R,(T.coords K U V).1]
      rcases Nat.eq_or_lt_of_le U with rfl|e
      · omega
      · have := T.deep e (by omega); omega
    rw [beforeStep,ite_eq_right (by omega)]
    exact ih L (by omega)

omit T in
theorem bottomPath (T0 : Repeat w y p z q 0) (K : k ≤ q)
    (P : p ≤ j) (J : j ≤ z) (D : depth w p ≤ d) (E : j = p → d = depth w p) :
    before (depth y) (k*(z-p)+j) d =
      (before (depth w) j d).map (move p (k*(z-p))) := by
  induction j generalizing d with
  | zero =>
    have F : p = 0 := by omega
    subst p; rw [E rfl,T0.skip (by omega) (by have := T0.full K; omega)]
    rfl
  | succ j ih =>
    by_cases U : j+1 = p
    · rw [E U,U,T0.skip (by omega) (by have := T0.full K; omega)]
      symm
      exact (List.map_congr_left (g:=id) (fun i l => by
        simp [move,chainLt w p i l])).trans (List.map_id _)
    have L : p ≤ j := by omega
    have B := (T0.coords (i:=j) K L (by omega)).1
    simp only [Nat.mul_zero,Nat.add_zero] at B
    have X : depth w p ≤ depth w j := by
      rcases Nat.eq_or_lt_of_le L with rfl|l
      · omega
      · exact Nat.le_of_lt (T0.deep l (by omega))
    rw [← Nat.add_assoc,beforeStep,beforeStep,B]
    split
    · rw [List.map_cons,ih L (by omega) X (by intro e; rw [e])]
      simp [move,show ¬j < p by omega]
    · rename_i r
      exact ih L (by omega) D (fun e => by rw [e] at r; omega)

theorem nearBlock (K : k ≤ q) (L : p < j) (Z : j ≤ z) (D : depth w p ≤ d) :
    ∃ x, p ≤ x ∧ x < j ∧ nearAt w j d = some x ∧
      nearAt y (k*(z-p)+j) (d+k*h) = some (k*(z-p)+x) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [nearStep,← Nat.add_assoc,nearStep,(T.coords (i:=j) K (by omega) (by omega)).1]
    by_cases H : depth w j ≤ d
    · exact ⟨j,by omega,by omega,by rw [ite_eq_left H],by rw [ite_eq_left (by omega)]⟩
    · have R : p < j := by
        by_cases e : p = j
        · rw [e] at D; omega
        · omega
      obtain ⟨x,A,B,U,V⟩ := ih R (by omega)
      exact ⟨x,A,by omega,by rw [ite_eq_right H,U],by rw [ite_eq_right (by omega),V]⟩

omit T in
theorem nearestPivot (T0 : Repeat w y p z q 0) (K : k+1 ≤ q) :
    nearAt y ((k+1)*(z-p)+p) (depth w p) = some (k*(z-p)+p) := by
  obtain ⟨x,U,V,W,E⟩ := T0.nearBlock (k:=k) (by omega) T0.lt (Nat.le_refl _) (Nat.le_refl _)
  unfold nearAt at W
  have D : depth w x ≤ depth w p := by simpa using List.find?_some W
  have H : x = p := by
    rcases Nat.eq_or_lt_of_le U with e|e
    · omega
    · have := T0.deep e (by omega); omega
  subst x
  rw [Nat.succ_mul,show k*(z-p)+(z-p)+p=k*(z-p)+z by have := T0.lt; omega]
  simpa using E

omit T in
theorem pivotRaw (T0 : Repeat w y p z q 0) (K : k ≤ q) :
    read y (k*(z-p)+p) false false = (read w p false false).take (z-p) := by
  have E := (T0.boundary K (.inl (Nat.le_refl _)) T0.lt false false).fixed
  rw [← E]
  symm
  apply List.take_of_length_le
  unfold BM4CutWitness.read
  rw [List.length_map]
  have F := T0.full K
  by_cases Z : k*(z-p)+z < y.length
  · have A := (T0.across K Z).1
    have B := (T0.coords K (Nat.le_refl p) T0.lt).1
    obtain ⟨pre,H⟩ := interval y (k*(z-p)+p)
    apply Nat.le_of_not_gt
    intro L
    have M : k*(z-p)+z ∈ subtree y (k*(z-p)+p) := by
      have R := List.prefix_iff_eq_take.mp pre
      apply List.mem_iff_getElem.mpr
      refine ⟨z-p,L,?_⟩
      rw [pre.getElem L,List.getElem_range']
      have := T0.lt
      simp; omega
    unfold subtree at M
    have C := List.all_eq_true.mp List.all_takeWhile _ M
    simp at A B C
    have := T0.lt
    omega
  · have E := (interval y (k*(z-p)+p)).1.length_le
    rw [List.length_range'] at E
    omega

omit T in
theorem mapMin (w y : Word) (f : Nat → Nat) (t : Bool) (n : Nat) (xs : List Nat)
    (H : ∀ i ∈ xs, level y (f i) = level w i) :
    minima (level y) t n (xs.map f) = (minima (level w) t n xs).map f := by
  induction xs generalizing n with
  | nil => rfl
  | cons i xs ih =>
    have E := ih (H:=fun j h => H j (List.mem_cons_of_mem _ h))
    rw [List.map_cons,minima,minima,H _ List.mem_cons_self]
    split <;> simp [E]

def sorted (y : Word) (i : Nat) :=
  match nearAt y i (depth y i) with
  | none => true
  | some j => depth y j != depth y i ||
      compare (read y i false false) (read y j false false) != Ordering.gt

theorem properSorted (K : k ≤ q) (L : p < i) (I : i < z) (S : sorted w i = true) :
    sorted y (k*(z-p)+i) = true := by
  obtain ⟨x,U,V,W,E⟩ := T.nearBlock K L (Nat.le_of_lt I) (Nat.le_of_lt (T.deep L (by omega)))
  have D := (T.coords K (Nat.le_of_lt L) I).1
  unfold sorted at S ⊢
  rw [W] at S
  rw [D,E]
  simp only [Bool.or_eq_true,bne_iff_ne,(T.coords K U (Nat.lt_trans V I)).1] at S ⊢
  exact S.imp (fun _ => by omega) (fun h => (preserve (T.boundary K (.inl (Nat.le_of_lt L)) I _ _)
    (T.boundary K (.inl U) (Nat.lt_trans V I) _ _) (by omega) h).1)

theorem earlySorted (I : i < z) (S : sorted w i = true) : sorted y i = true := by
  have E : nearAt y i (depth y i) = nearAt w i (depth w i) :=
    findEq _ _ _ (fun j hj => by
      rw [(T.original I).1,(T.original (rangeLt (Nat.le_of_lt I) j hj)).1])
  unfold sorted at S ⊢
  rw [E]
  cases R : nearAt w i (depth w i) with
  | none => rfl
  | some j =>
    have J := rangeLt (Nat.le_refl i) j (List.mem_of_find?_eq_some R)
    have U := Nat.lt_trans J I
    rw [R] at S
    simp only [Bool.or_eq_true,bne_iff_ne,(T.original I).1,(T.original U).1] at S ⊢
    apply S.imp_right
    intro W
    have H := preserve (T.boundary (Nat.zero_le q) (.inr rfl) I false false)
      (T.boundary (Nat.zero_le q) (.inr rfl) U false false) (by omega) W
    simpa using H.1

end Repeat

namespace Bottom
variable (T : Repeat w y p z q 0)
include T

theorem data (K : k ≤ q) (I : i < z) :
    depth y (move p (k*(z-p)) i) = depth w i ∧
    bottom y (move p (k*(z-p)) i) = (bottom w i).map (move p (k*(z-p))) := by
  by_cases L : i < p
  · rw [show move p (k*(z-p)) i = i by simp [move,L]]
    refine ⟨(T.original I).1,?_⟩
    rw [← bottomEq y I,T.retained,bottomEq w I]
    symm
    exact (List.map_congr_left (g:=id) (fun j e => by
      simp [move,Nat.lt_trans (chainLt w i j e) L])).trans (List.map_id _)
  have D := (T.coords K (Nat.le_of_not_gt L) I).1
  simp at D
  rw [show move p (k*(z-p)) i = k*(z-p)+i by simp [move,L]]
  refine ⟨D,?_⟩
  unfold bottom
  rw [D]
  apply T.bottomPath K (by omega) (by omega)
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt L) with rfl|e
    · omega
    · exact Nat.le_of_lt (T.deep e (by omega))
  · intro e; rw [e]

theorem sortedMove (K : k ≤ q) (I : i < z) (S : Repeat.sorted w i = true) :
    Repeat.sorted y (move p (k*(z-p)) i) = true := by
  rcases Nat.lt_trichotomy i p with l|rfl|l
  · simpa [move,l] using T.earlySorted I S
  · cases k with
    | zero => simpa [move] using T.earlySorted I S
    | succ k =>
      have D := (T.coords K (Nat.le_refl _) I).1
      have A : k ≤ q := by omega
      have B := (T.coords A (Nat.le_refl _) I).1
      simp at D B
      simp only [Repeat.sorted,move,Nat.lt_irrefl,ite_false,D,T.nearestPivot K,B,
        T.pivotRaw K,T.pivotRaw A,Std.compare_self]
      simp
  · simpa [move,Nat.not_lt_of_ge (Nat.le_of_lt l)] using T.properSorted K l I S

end Bottom

namespace Repeat
variable (T : Repeat w y p z q h)
include T

theorem unshifted (K : k ≤ q) (I : i < z) {s : Bool} (ok : accepted w s = true)
    (D : ∀ j, j ≤ i → depth y (move p (k*(z-p)) j) = depth w j)
    (B : bottom y (move p (k*(z-p)) i) = (bottom w i).map (move p (k*(z-p))))
    (S : sorted w i = true → sorted y (move p (k*(z-p)) i) = true) :
    checkAt y s (move p (k*(z-p)) i) = true := by
  have E := T.last
  have G := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  let f := move p (k*(z-p))
  have A (t : Bool) : minima (level y) t (level y (f i)) (bottom y (f i)) =
      (minima (level w) t (level w i) (bottom w i)).map f := by
    unfold f
    rw [B,(T.moved K I).1]
    exact mapMin w y _ _ _ _ (fun j l => (T.moved K (Nat.lt_trans (chainLt w i j l) I)).1)
  have M : middle y (f i) = (middle w i).map f := A false
  have C : caller y (f i) = (caller w i).map f := by
    unfold caller
    rw [A,List.find?_map]
    congr 1
    apply findEq
    intro j l
    simp [f,(T.moved K (Nat.lt_trans (scanLt w i true j l) I)).2,(T.moved K I).2]
  unfold caller at C
  change checkAt y s (f i) = true
  unfold checkAt at G ⊢
  dsimp only
  simp only [Bool.and_eq_true] at G ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩ := G
  have U : level y (f i) = level w i := (T.moved K I).1
  have V : colour y (f i) = colour w i := (T.moved K I).2
  refine ⟨⟨⟨⟨⟨by rwa [U,V],?_⟩,?_⟩,S d⟩,?_⟩,?_⟩
  · have F : bottom y (f i) = (bottom w i).map f := B
    have X : depth y (f i) = depth w i := D _ (Nat.le_refl _)
    rw [F,List.head?_map,X,U]
    cases R : (bottom w i).head? with
    | none => rw [R] at b; exact b
    | some j =>
      have J := chainLt w i j (List.mem_of_mem_head? R)
      rw [R] at b
      simpa only [Option.map_some,f,D j (Nat.le_of_lt J),(T.moved K (Nat.lt_trans J I)).1] using b
  · rw [M,List.head?_map,U,V]
    cases R : (middle w i).head? with
    | none => rw [R] at c; exact c
    | some j =>
      have J := scanLt w i false j (List.mem_of_mem_head? R)
      rw [R] at c
      simpa only [Option.map_some,f,(T.moved K (Nat.lt_trans J I)).2] using c
  · rw [A,List.head?_map,U]
    cases R : (minima (level w) true (level w i) (bottom w i)).head? with
    | none => rfl
    | some j =>
      have J := scanLt w i true j (List.mem_of_mem_head? R)
      rw [R] at e
      simp only [Option.map_some,f,(T.moved K (Nat.lt_trans J I)).1,Bool.or_eq_true] at e ⊢
      exact e.imp_right (T.guardMove K I J false)
  · rw [C,V]
    cases R : (minima (level w) true (level w i) (bottom w i)).find?
        (fun j => decide (colour w j ≤ colour w i)) with
    | none => rfl
    | some j =>
      have J := scanLt w i true j (List.mem_of_find?_eq_some R)
      rw [R] at g
      simp only [Option.map_some,f,(T.moved K (Nat.lt_trans J I)).2,Bool.or_eq_true] at g ⊢
      exact g.imp_right (T.guardMove K I J s)

theorem checkZero {s : Bool} (ok : accepted w s = true) (I : i < z) :
    checkAt y s i = true := by
  have E (j : Nat) : move p (0*(z-p)) j = j := by simp [move]
  have F : move p (0*(z-p)) = id := funext E
  have H := T.unshifted (Nat.zero_le q) I ok
  rw [F] at H
  apply H
  · exact fun j l => (T.original (Nat.lt_of_le_of_lt l I)).1
  · simp only [id_eq,List.map_id]
    rw [← bottomEq y I,T.retained,bottomEq w I]
  · exact T.earlySorted I

theorem allBlocks {s : Bool} (ok : accepted w s = true)
    (blocks : ∀ k i, 0 < k → k ≤ q → p ≤ i → i < z → checkAt y s (k*(z-p)+i) = true) :
    accepted y s = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have J := List.mem_range.mp hj
  by_cases L : j < z
  · exact T.checkZero ok L
  have := T.lt
  obtain ⟨k,i,K,P,I,rfl⟩ := T.locate (by omega) J
  exact blocks k i (by cases k <;> simp_all) K P I

end Repeat

theorem bottomClosure (T : Repeat w y p z q 0) {s : Bool} (ok : accepted w s = true) :
    accepted y s = true := by
  apply T.allBlocks ok
  intro k i _ K P I
  have R := T.unshifted K I ok (fun j l => (Bottom.data T K (by omega : j < z)).1)
    (Bottom.data T K I).2 (Bottom.sortedMove T K I)
  simpa [move,Nat.not_lt_of_ge P] using R

#print axioms bottomClosure

namespace Middle

-- All three level searches have the same transition. Accept
-- every colour for the first hit, or test a caller's threshold.
def query (w : Word) (j d m : Nat) (t : Bool) (f : Nat → Bool) :=
  (minima (level w) t m (before (depth w) j d)).find? (fun x => f (colour w x))

def takeLevel (t : Bool) (m n : Nat) := decide (n < m) || (t && n == m)

theorem queryStep (w : Word) (j d m : Nat) (t : Bool) (f : Nat → Bool) :
    query w (j+1) d m t f =
      if depth w j < d then
        if takeLevel t m (level w j) then
          if f (colour w j) then some j else query w j (depth w j) (level w j) t f
        else query w j (depth w j) m t f
      else query w j d m t f := by
  unfold query takeLevel
  rw [beforeStep]
  split
  · rw [minima]
    split <;> cases E : f (colour w j) <;> simp [E]
  · rfl

theorem queryHead (w : Word) (i : Nat) (t : Bool) :
    query w i (depth w i) (level w i) t (fun _ => true) =
      (minima (level w) t (level w i) (bottom w i)).head? := by
  unfold query before bottom
  cases minima (level w) t (level w i) _ <;> rfl

variable {m : Nat} (T : Repeat w y p z q (depth w z-depth w p))
  (Mid : (middle w z).head? = some p)
include T

theorem pivotDepth (K : k ≤ q) :
    depth y (k*(z-p)+p) = depth w p+k*(depth w z-depth w p) :=
  (T.coords K (Nat.le_refl p) T.lt).1

-- The interval of ancestors between two pivots has levels
-- strictly above the pivot level. It is invisible at a low bound.
theorem bridge (K : k ≤ q) (L : p < j) (J : j ≤ z) (D : depth w p < d)
    (A : first w j d (fun x => decide (x < level w z)) = some p)
    (M : level w p < level w z) (B : m ≤ level w p) (t : Bool) (f : Nat → Bool) :
    query y (k*(z-p)+j) (d+k*(depth w z-depth w p)) m t f =
    query y (k*(z-p)+p+1) (d+k*(depth w z-depth w p)) m t f := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    by_cases E : j = p
    · subst j; rw [Nat.add_assoc]
    have R : p < j := by omega
    obtain ⟨X,Y,_⟩ := T.coords (i:=j) K (by omega) (by omega)
    unfold first at A
    rw [beforeStep] at A
    rw [← Nat.add_assoc,queryStep,X]
    by_cases H : depth w j < d
    · rw [ite_eq_left H,List.find?_cons] at A
      have N : ¬ level w j < level w z := by
        intro e
        simp [e,E] at A
      simp [N] at A
      rw [ite_eq_left (by omega),Y,ite_eq_right (by simp [takeLevel,show ¬level w j < m by omega,
        show level w j ≠ m by omega])]
      have G := T.deep R (by omega)
      rw [ih R (by omega) G A,queryStep,queryStep y (k*(z-p)+p) (d+k*(depth w z-depth w p)),
        pivotDepth T K]
      simp only [Nat.add_lt_add_iff_right,G,D,ite_true]
    · rw [ite_eq_right H] at A
      rw [ite_eq_right (by omega)]
      exact ih R (by omega) D A

include Mid

theorem pivotQuery (K : k+1 ≤ q) (B : m ≤ level w p) (t : Bool) (f : Nat → Bool) :
    query y ((k+1)*(z-p)+p) (depth y ((k+1)*(z-p)+p)) m t f =
      if takeLevel t m (level w p) && f (colour w p) then some (k*(z-p)+p)
      else query y (k*(z-p)+p) (depth y (k*(z-p)+p)) m t f := by
  have P := T.lt
  have D := T.deep P (Nat.le_refl _)
  have L := (minBound _ _ _ (show p ∈ middle w z from List.mem_of_mem_head? Mid)).1
  have A : first w z (depth w z) (fun x => decide (x < level w z)) = some p := by
    have H := Mid
    unfold middle at H
    rw [firstMin] at H
    simpa [first,bottom,before] using H
  have U : k ≤ q := by omega
  obtain ⟨_,M,C⟩ := T.coords U (Nat.le_refl p) P
  rw [pivotDepth T K,Nat.succ_mul,Nat.succ_mul,
    show k*(z-p)+(z-p)+p=k*(z-p)+z by omega,
    show depth w p+(k*(depth w z-depth w p)+(depth w z-depth w p)) =
      depth w z+k*(depth w z-depth w p) by omega,
    bridge T U P (Nat.le_refl _) D A L B,queryStep,pivotDepth T U,M,C,ite_eq_left (by omega)]
  by_cases H : takeLevel t m (level w p) = true
  · have E : m = level w p := by simp [takeLevel] at H; omega
    rw [E] at H ⊢
    simp [H]
  · simp [H]

theorem resumeLow (K : k ≤ q) (B : m ≤ level w p) {t : Bool} {f : Nat → Bool}
    (N : ¬ (takeLevel t m (level w p) && f (colour w p)) = true) :
    query y (k*(z-p)+p) (depth y (k*(z-p)+p)) m t f =
      query w p (depth w p) m t f := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    have L := T.lt
    have E : bottom y p = bottom w p := by rw [← bottomEq y L,T.retained,bottomEq w L]
    change (minima (level y) t m (bottom y p)).find? _ =
      (minima (level w) t m (bottom w p)).find? _
    rw [E,agree (level y) (level w) (n:=p) (fun i l => (T.original (by omega)).2.1)
      t m _ (chainLt w p)]
    apply findEq
    intro i hi
    have := chainLt w p i ((shrink _ _ _ _).subset hi)
    rw [(T.original (by omega : i < z)).2.2]
  | succ k ih => rw [pivotQuery T Mid K B,ite_eq_right N,ih (by omega)]

theorem activeQuery (K : k ≤ q) (L : p < j) (J : j ≤ z) (D : depth w p < d)
    (m : Nat) (t : Bool) (f : Nat → Bool) :
    query y (k*(z-p)+j) (d+k*(depth w z-depth w p)) m t f =
      (query w j d m t f).map (move p (k*(z-p))) := by
  induction j generalizing d m with
  | zero => omega
  | succ j ih =>
    obtain ⟨X,Y,C⟩ := T.coords (i:=j) K (by omega) (by omega)
    rw [← Nat.add_assoc,queryStep,queryStep w,X,Y,C]
    simp only [Nat.add_lt_add_iff_right]
    by_cases E : j = p
    · subst j
      rw [ite_eq_left D,← pivotDepth T K]
      have F (b : Nat) : (query w p (depth w p) b t f).map (move p (k*(z-p))) =
          query w p (depth w p) b t f := by
        cases R : query w p (depth w p) b t f with
        | none => rfl
        | some x =>
          have A := chainLt w p x ((shrink _ _ _ _).subset (List.mem_of_find?_eq_some R))
          simp [move,A]
      split
      · split
        · simp [move]
        · rename_i e
          rw [F,resumeLow T Mid K (Nat.le_refl _) (by simp [e])]
      · rename_i e
        have B : m ≤ level w p := by simp [takeLevel] at e; omega
        rw [F,resumeLow T Mid K B (by simp [e])]
    have R : p < j := by omega
    have G := T.deep R (by omega)
    split
    · split
      · split
        · simp [move,Nat.not_lt_of_ge (Nat.le_of_lt R)]
        · exact ih R (by omega) G _
      · exact ih R (by omega) G _
    · exact ih R (by omega) D _

omit Mid

theorem bottomHit (K : k ≤ q) (J : p < j) (Z : j ≤ z) (D : depth w p < d) :
    ∃ x, p ≤ x ∧ x < j ∧
      (before (depth w) j d).head? = some x ∧
      (before (depth y) (k*(z-p)+j) (d+k*(depth w z-depth w p))).head? =
        some (k*(z-p)+x) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [beforeStep,← Nat.add_assoc,beforeStep,(T.coords (i:=j) K (by omega) (by omega)).1]
    by_cases H : depth w j < d
    · exact ⟨j,by omega,by omega,by rw [ite_eq_left H]; rfl,by rw [ite_eq_left (by omega)]; rfl⟩
    · have L : p < j := by
        by_cases e : p = j
        · rw [e] at D; omega
        · omega
      obtain ⟨x,A,B,U,V⟩ := ih L (by omega)
      exact ⟨x,A,by omega,by rw [ite_eq_right H,U],by rw [ite_eq_right (by omega),V]⟩

theorem tailTree (I : i ≤ q) :
    subtree y (i*(z-p)+p) = (List.range y.length).drop (i*(z-p)+p) := by
  have all (xs : List Nat) (ok : ∀ j ∈ xs, i*(z-p)+p ≤ j ∧ j < y.length) :
      xs.takeWhile (fun j => j == i*(z-p)+p ||
        depth y (i*(z-p)+p) < depth y j) = xs := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      obtain ⟨R,J⟩ := ok j List.mem_cons_self
      have A : j = i*(z-p)+p ∨ depth y (i*(z-p)+p) < depth y j := by
        obtain ⟨k,x,K,H,Z,rfl⟩ := T.locate (by omega) J
        have L : i ≤ k := by
          apply Nat.le_of_not_gt
          intro e
          have := Nat.mul_le_mul_right (z-p) (show k+1 ≤ i by omega)
          rw [Nat.succ_mul] at this
          omega
        have P := T.lt
        have D := T.deep P (Nat.le_refl _)
        rw [(T.coords K H Z).1,(T.coords I (Nat.le_refl _) P).1]
        have M := Nat.mul_le_mul_right (depth w z-depth w p) L
        rcases Nat.eq_or_lt_of_le H with rfl|h
        · rcases Nat.eq_or_lt_of_le L with rfl|l
          · exact .inl rfl
          · have := Nat.mul_le_mul_right (depth w z-depth w p) (show i+1 ≤ k by omega)
            rw [Nat.succ_mul] at this
            omega
        · have := T.deep h (Nat.le_of_lt Z)
          omega
      rw [List.takeWhile_cons,ite_eq_left (by simpa using A),
        ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))]
  apply all
  intro j hj
  rw [List.range_eq_range',List.drop_range'] at hj
  obtain ⟨a,L,E⟩ := List.mem_range'.mp hj
  simp at E; omega

theorem rawSize (K : k ≤ q) (s : Bool) :
    (read y (k*(z-p)+p) false s).length = y.length-(k*(z-p)+p) := by
  rw [BM4CutWitness.read,tailTree T K,List.length_map,List.length_drop,List.length_range]

theorem period (K : k ≤ q) (n : Nat) (s : Bool)
    (I : n < (read y (k*(z-p)+p) false s).length) :
    (read y (k*(z-p)+p) false s)[n] =
      [depth y (k*(z-p)+p+n)-depth y (k*(z-p)+p),0,
        level y (k*(z-p)+p+n),colour y (k*(z-p)+p+n)] := by
  revert I
  rw [BM4CutWitness.read,tailTree T K]
  intro I
  rw [List.getElem_map,List.getElem_drop,List.getElem_range]
  rfl

theorem pivotGuard (K : k+1 ≤ q) (s : Bool) :
    BM4CutWitness.guard y ((k+1)*(z-p)+p) (k*(z-p)+p) s = true := by
  have P := T.lt
  have A : k ≤ q := by omega
  have F := T.full K
  have M := (T.coords K (Nat.le_refl p) P).2.1
  have N := (T.coords A (Nat.le_refl p) P).2.1
  simp only [BM4CutWitness.guard,M,N,Nat.lt_irrefl,decide_false,beq_iff_eq]
  have L : (read y ((k+1)*(z-p)+p) false false).length <
      (read y (k*(z-p)+p) false s).length := by
    rw [rawSize T K,rawSize T A,Nat.succ_mul]
    rw [Nat.succ_mul] at F
    omega
  refine prefixLess ?_ L
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem
  · rw [List.length_take]; omega
  intro n l r
  rw [List.getElem_take,period T K,period T A]
  rw [rawSize T K,Nat.succ_mul] at l
  obtain ⟨u,x,U,H,Z,E⟩ := T.locate (i:=k*(z-p)+p+n) (by omega) (by omega)
  have V : u+1 ≤ q := by
    rw [T.length,Nat.succ_mul] at l
    by_cases e : u = q
    · subst u; omega
    · omega
  have R : (k+1)*(z-p)+p+n = (u+1)*(z-p)+x := by rw [Nat.succ_mul,Nat.succ_mul]; omega
  obtain ⟨D,B,C⟩ := T.coords U H Z
  obtain ⟨D',B',C'⟩ := T.coords V H Z
  rw [R,E,D,D',B,B',C,C',pivotDepth T K,pivotDepth T A,Nat.succ_mul,Nat.succ_mul]
  simp; omega

include Mid

theorem properCheck (K : k ≤ q) (L : p < i) (I : i < z)
    {s : Bool} (ok : accepted w s = true) : checkAt y s (k*(z-p)+i) = true := by
  have E := T.last
  have G := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  obtain ⟨D,M,C⟩ := T.coords K (Nat.le_of_lt L) I
  have H := T.deep L (Nat.le_of_lt I)
  obtain ⟨x,X,Z,B,B'⟩ := bottomHit T K L (Nat.le_of_lt I) H
  rw [← D] at B'
  change (bottom w i).head? = some x at B
  change (bottom y (k*(z-p)+i)).head? = some (k*(z-p)+x) at B'
  let r := k*(z-p)
  have A (t : Bool) :
      (minima (level y) t (level y (r+i)) (bottom y (r+i))).head? =
      (minima (level w) t (level w i) (bottom w i)).head?.map (move p r) := by
    rw [← queryHead,← queryHead]
    unfold r
    rw [D,M,activeQuery T Mid K L (Nat.le_of_lt I) H]
  have F : caller y (r+i) = (caller w i).map (move p r) := by
    change query y (r+i) (depth y (r+i)) (level y (r+i)) true
      (fun x => decide (x ≤ colour y (r+i))) = _
    unfold r
    rw [D,M,C,activeQuery T Mid K L (Nat.le_of_lt I) H]
    rfl
  have Q : (middle y (r+i)).head? = (middle w i).head?.map (move p r) := A false
  have R (j) (J : j < i) (t : Bool) (g : BM4CutWitness.guard w i j t = true) :
      BM4CutWitness.guard y (r+i) (move p r j) t = true := by
    have V := T.guardMove K I J t g
    rw [show move p (k*(z-p)) i = r+i by simp [move,r,Nat.not_lt_of_ge (Nat.le_of_lt L)]] at V
    exact V
  unfold caller at F
  unfold checkAt at G ⊢
  dsimp only
  simp only [Bool.and_eq_true] at G ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩ := G
  refine ⟨⟨⟨⟨⟨by rwa [M,C],?_⟩,?_⟩,T.properSorted K L I d⟩,?_⟩,?_⟩
  · rw [B] at b
    obtain ⟨dx,mx,_⟩ := T.coords K X (Nat.lt_trans Z I)
    simp [B',D,M,dx,mx] at b ⊢
    omega
  · rw [Q,M,C]
    cases J : (middle w i).head? with
    | none => rw [J] at c; exact c
    | some j =>
      have U := scanLt w i false j (List.mem_of_mem_head? J)
      rw [J] at c
      simpa only [Option.map_some,r,(T.moved K (Nat.lt_trans U I)).2] using c
  · rw [A,M]
    cases J : (minima (level w) true (level w i) (bottom w i)).head? with
    | none => rfl
    | some j =>
      have U := scanLt w i true j (List.mem_of_mem_head? J)
      rw [J] at e
      simp only [Option.map_some,r,(T.moved K (Nat.lt_trans U I)).1,Bool.or_eq_true] at e ⊢
      exact e.imp_right (R j U false)
  · rw [F,C]
    cases J : (minima (level w) true (level w i) (bottom w i)).find?
        (fun j => decide (colour w j ≤ colour w i)) with
    | none => rfl
    | some j =>
      have U := scanLt w i true j (List.mem_of_find?_eq_some J)
      rw [J] at g
      simp only [Option.map_some,r,(T.moved K (Nat.lt_trans U I)).2,Bool.or_eq_true] at g ⊢
      exact g.imp_right (R j U s)

theorem pivotCheck (K : k+1 ≤ q) {s : Bool} (ok : accepted w s = true) :
    checkAt y s ((k+1)*(z-p)+p) = true := by
  have P := T.lt
  have H := T.last
  have D := T.deep P (Nat.le_refl _)
  have L := (minBound _ _ _ (show p ∈ middle w z from List.mem_of_mem_head? Mid)).1
  have A : k ≤ q := by omega
  have Z := List.all_eq_true.mp ok z (List.mem_range.mpr (by omega))
  have G := List.all_eq_true.mp ok p (List.mem_range.mpr (by omega))
  let r := k*(z-p)
  let v := (k+1)*(z-p)+p
  have E : v = r+z := by unfold v r; rw [Nat.succ_mul]; omega
  have Y : depth y v = depth w z+k*(depth w z-depth w p) := by
    unfold v
    rw [pivotDepth T K,Nat.succ_mul]; omega
  have M : level y v = level w p := (T.coords K (Nat.le_refl p) P).2.1
  have C : colour y v = colour w p := (T.coords K (Nat.le_refl p) P).2.2
  have W := (T.coords A (Nat.le_refl p) P).2
  have S : (middle y v).head? = (middle w p).head? := by
    unfold middle
    rw [← queryHead,← queryHead,M]
    exact resumeLow T Mid K (Nat.le_refl _) (by simp [takeLevel])
  have U : (minima (level y) true (level y v) (bottom y v)).head? = some (r+p) := by
    rw [← queryHead,M,pivotQuery T Mid K (Nat.le_refl _)]
    simp [takeLevel,r]
  have F : caller y v = some (r+p) := by
    change query y v (depth y v) (level y v) true (fun x => decide (x ≤ colour y v)) = _
    rw [M,C,pivotQuery T Mid K (Nat.le_refl _)]
    simp [takeLevel,r]
  obtain ⟨x,X,R,B,B'⟩ := bottomHit T A P (Nat.le_refl _) D
  rw [← E,← Y] at B'
  change (bottom w z).head? = some x at B
  change (bottom y v).head? = some (r+x) at B'
  obtain ⟨j,J,Q,N,N'⟩ := T.nearBlock A P (Nat.le_refl _) (Nat.le_of_lt D)
  rw [← E,← Y] at N'
  unfold nearAt at N N'
  unfold caller at F
  change checkAt y s v = true
  unfold checkAt at Z G ⊢
  dsimp only
  simp only [Bool.and_eq_true] at Z G ⊢
  refine ⟨⟨⟨⟨⟨by rw [M,C]; exact G.1.1.1.1.1,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · have V := Z.1.1.1.1.2
    rw [B] at V
    obtain ⟨dx,mx,_⟩ := T.coords A X R
    simp [B',Y,M,r,dx,mx] at V ⊢
    omega
  · have V := G.1.1.1.2
    rw [S,C,M]
    split
    · rename_i e; rwa [e] at V
    · rename_i u e
      have l := scanLt w p false u (List.mem_of_mem_head? e)
      rw [(T.original (Nat.lt_trans l P)).2.2]
      rwa [e] at V
  · have V := Z.1.1.2
    rw [N] at V
    rw [N']
    obtain ⟨dj,mj,_⟩ := T.coords A J Q
    simp only [Bool.or_eq_true,bne_iff_ne,dj,Y] at V ⊢
    by_cases e : depth w j = depth w z
    · have O := (orderHead (by omega) (by omega) (V.resolve_left (by simp [e]))).1
      have B0 := T.full A
      have B1 := T.full K
      rw [Nat.succ_mul] at B1
      right
      rw [headLess (by unfold v; rw [Nat.succ_mul]; omega) (by omega)
        (by rw [M,mj]; omega) (by rw [M,mj]; intro; omega)]
      decide
    · exact .inl (by omega)
  · rw [U]
    simp only [Bool.or_eq_true]; exact .inr (pivotGuard T K false)
  · rw [F]
    simp only [Bool.or_eq_true]; exact .inr (pivotGuard T K s)

theorem closure {s : Bool} (ok : accepted w s = true) : accepted y s = true := by
  apply T.allBlocks ok
  intro k i L K P I
  rcases Nat.eq_or_lt_of_le P with rfl|e
  · cases k with
    | zero => omega
    | succ k => exact pivotCheck T Mid K ok
  · exact properCheck T Mid K e I ok

#print axioms closure
end Middle

theorem lowerAccepted {s : Bool} (ok : accepted w s = true) (H : w.length = z+1)
    (E : (middle w z).head?.or ((bottom w z).head?) = some p) (q : Nat) :
    accepted (BM4Support.Prune.copies w p z q (fun k i =>
      (depth w i + if (middle w z).head?.isSome && (i == p || (bottom w i).contains p)
        then k*(depth w z-depth w p) else 0,level w i,colour w i))) s = true := by
  cases G : (middle w z).head? with
  | none =>
    rw [G] at E
    have B : p ∈ bottom w z := List.mem_of_mem_head? E
    apply bottomClosure (p:=p) (z:=z) (q:=q) _ ok
    refine ⟨H,B,.inl (minBound _ _ _ B).1,?_⟩
    congr 1
  | some x =>
    rw [G] at E
    have e : x = p := Option.some.inj E
    subst x
    have M : p ∈ middle w z := List.mem_of_mem_head? G
    have B : p ∈ bottom w z := (minBound _ _ _ M).2
    have D := (minBound _ _ _ B).1
    apply Middle.closure (q:=q) _ G ok
    refine ⟨H,B,.inr ⟨by omega,(minBound _ _ _ M).1⟩,?_⟩
    unfold BM4Support.Prune.copies
    congr 1
    congr 1; funext k
    apply List.map_congr_left
    intro j l
    have J := List.mem_range.mp l
    by_cases U : j = 0
    · simp [emit,U]
    · have R := between (i:=p+j) B (by omega) (by omega)
      simp [emit,R]

end BM4Names.Cross.Lower

namespace BM4Support.Prune
open BM4CutWitness
variable {w : Word}

theorem stepAccepted (ok : accepted w true = true) (q : Nat) :
    accepted (step w q) true = true := by
  by_cases L : w = []
  · subst w; simp [step,expandTop,top,middle,bottom,minima,accepted]
  have H : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr L; omega
  unfold step
  dsimp only
  split
  · exact prefixAccepted ok _
  cases E : expandTop w q with
  | some y => exact (BM4Names.Cross.expandTopStrict ok E).1
  | none =>
    cases G : (middle w (w.length-1)).head?.or ((bottom w (w.length-1)).head?) with
    | none => exact prefixAccepted ok _
    | some p => exact BM4Names.Cross.Lower.lowerAccepted ok H G q

theorem stepClosure (ok : accepted w true = true) (H : 0 < w.length) (q : Nat) :
    accepted (step w q) true = true ∧ result w (step w q) :=
  ⟨stepAccepted ok q,expansion H q⟩

#print axioms stepClosure
end BM4Support.Prune

namespace BM4Support.Prune
open BM4CutWitness

theorem belowAccepted {w u : Word} (ok : accepted w true = true) (e : Below u w) :
    accepted u true = true := by
  induction e with
  | first _ q _ => exact stepAccepted ok q
  | next q _ _ ih => exact stepAccepted (ih ok) q

theorem generatedBound {u : Word} {r : Nat} (e : Below u (diagonal (r+1))) :
    accepted u true = true ∧ bounded r u := by
  refine ⟨belowAccepted (diagonalAccepted _ true) e,colourDrop e r ?_⟩
  intro i hi
  simp [diagonal] at hi
  rw [(coords (r:=r+1) (i:=i) (by omega)).2.2]
  omega

#print axioms generatedBound
end BM4Support.Prune
