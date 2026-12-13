/-
Theorem 5.3, generator support at one caller. Lean 4.36.
Uses the word, parent search and guard of BM4CutWitness.
Run in src with its .olean on LEAN_PATH.
-/
import BM4CutWitness

namespace BM4Scan
open BM4CutWitness (minima)

-- Node numbers distinguish occurrences. No injectivity of name is used.
inductive Forest where
  | nil
  | node (v : Nat) (children siblings : Forest)

-- Projection of the record syntax to the current generator.
-- Both an opaque call and a current call retain the actual arguments.
inductive Record (A : Type) where
  | empty
  | pair (left right : Record A)
  | apply (symbol : Option A) (args : Record A)
  | higher (body args : Record A)

variable {A : Type}
def uses : Record A → List A
  | .empty => []
  | .pair x y => uses x ++ uses y
  | .apply s args => s.toList ++ uses args
  | .higher body args => uses body ++ uses args

variable (m t : Nat → Nat) (i : Nat) (name : Nat → A)

-- The window k selects the levels to be read. At a node of
-- level b the first exits below b supply the argument list.
-- A call of colour > i exposes the body above those exits.
def compile (k : Nat → Bool) : Forest → Record A
  | .nil => .empty
  | .node v cs rs =>
    let args := compile (fun l => k l && decide (l < m v)) cs
    let here := if k (m v) then
        if i < t v then
          Record.higher (compile (fun l => decide (m v ≤ l)) cs) args
        else Record.apply (if t v = i then some (name v) else none) args
      else args
    .pair here (compile k rs)

-- Independent bottom-up description. A pending occurrence
-- carries the least level encountered on its path.
abbrev Ticket := Nat × Nat

def pass (v : Nat) (p : Ticket) : Option Ticket :=
  if p.2 < m v then some p
  else if i < t v then some (p.1, m v) else none

def pending : Forest → List Ticket
  | .nil => []
  | .node v cs rs =>
    (if t v = i then [(v, m v)] else []) ++
    (pending cs).filterMap (pass m t i v) ++ pending rs

def visible (k : Nat → Bool) (x : A) (ps : List Ticket) :=
  ∃ p ∈ ps, k p.2 = true ∧ name p.1 = x

theorem split (v : Nat) (k : Nat → Bool) (x : A) (ps : List Ticket) :
    visible name k x (ps.filterMap (pass m t i v)) ↔
    (k (m v) = true ∧ i < t v ∧
       visible name (fun l => decide (m v ≤ l)) x ps) ∨
    visible name (fun l => k l && decide (l < m v)) x ps := by
  simp only [visible, List.mem_filterMap, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨p,hp,e⟩, hk, hx⟩
    unfold pass at e
    split at e
    · rename_i h
      cases e
      exact .inr ⟨q,hp,⟨hk,h⟩,hx⟩
    · rename_i h
      split at e
      · rename_i ht
        cases e
        exact .inl ⟨hk,ht,p,hp,Nat.le_of_not_gt h,hx⟩
      · contradiction
  · rintro (⟨hk,ht,p,hp,h,hx⟩|⟨p,hp,⟨hk,h⟩,hx⟩)
    · exact ⟨(p.1,m v),⟨p,hp,by simp [pass,Nat.not_lt.mpr h,ht]⟩,hk,hx⟩
    · exact ⟨p,⟨p,hp,by simp [pass,h]⟩,hk,hx⟩

theorem appVis (k : Nat → Bool) (x : A) (ps qs : List Ticket) :
    visible name k x (ps ++ qs) ↔
    visible name k x ps ∨ visible name k x qs := by
  simp only [visible,List.mem_append]
  grind

theorem projection (f : Forest) (k : Nat → Bool) (x : A) :
    x ∈ uses (compile m t i name k f) ↔
    visible name k x (pending m t i f) := by
  induction f generalizing k with
  | nil => simp [compile,uses,visible,pending]
  | node v cs rs hc hr =>
    simp only [compile,uses,List.mem_append,pending,appVis,split,hr]
    by_cases h : k (m v) = true <;> by_cases ht : i < t v <;>
      by_cases he : t v = i <;>
      simp [h,ht,he,uses,hc,visible] <;> grind

-- Ancestors inside the supplied forest, nearest first.
abbrev Path := Nat × List Nat
def paths : Forest → List Path
  | .nil => []
  | .node v cs rs =>
    (v,[]) :: ((paths cs).map fun p => (p.1,p.2 ++ [v])) ++ paths rs

def walk (p : Ticket) : List Nat → Option Ticket
  | [] => some p
  | v :: vs => (pass m t i v p).bind (fun q => walk q vs)

def start (p : Path) : Option Ticket :=
  if t p.1 = i then walk m t i (p.1,m p.1) p.2 else none

theorem snoc (p : Ticket) (vs : List Nat) (u : Nat) :
    walk m t i p (vs ++ [u]) =
      (walk m t i p vs).bind (pass m t i u) := by
  induction vs generalizing p with
  | nil => simp [walk]
  | cons v vs ih =>
    simp only [List.cons_append,walk]
    cases pass m t i v p <;> simp [ih]

theorem pathFormula (f : Forest) :
    pending m t i f = (paths f).filterMap (start m t i) := by
  induction f with
  | nil => rfl
  | node v cs rs hc hr =>
    have e : (start m t i ∘ fun p : Path => (p.1,p.2 ++ [v])) =
        fun p => (start m t i p).bind (pass m t i v) := by
      funext p
      simp only [Function.comp_apply,start,snoc]
      split <;> rfl
    simp only [pending,hc,hr,paths,List.filterMap_cons,List.filterMap_append,
      List.filterMap_map,List.filterMap_filterMap,e]
    by_cases h : t v = i <;> simp [start,h,walk]

-- Same two list operations as BM4CutWitness.checkAt.
def select (b : Nat) (xs : List Nat) :=
  (minima m true b xs).find? fun j => decide (t j ≤ i)

theorem sub (b : Nat) (xs : List Nat) (u : Nat)
    (e : select m t i b xs = some u) : u ∈ xs := by
  have a := List.mem_of_find?_eq_some e
  clear e
  induction xs generalizing b with
  | nil => simp [minima] at a
  | cons v vs ih =>
    rw [minima] at a
    split at a
    · rcases List.mem_cons.mp a with h|h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons.mpr (.inr (ih _ h))
    · exact List.mem_cons.mpr (.inr (ih _ a))

theorem step (b v : Nat) (xs : List Nat) :
    select m t i b (v::xs) =
    if b < m v then select m t i b xs
    else if i < t v then select m t i (m v) xs else some v := by
  have h : (decide (m v < b) || (true && (m v == b))) = true ↔ ¬ b < m v := by
    simp; omega
  unfold select
  rw [minima]
  simp only [h]
  split <;> simp_all [List.find?_cons] <;> split <;> simp_all <;> omega

theorem reach (p : Ticket) (vs : List Nat) (u : Nat) (outer : List Nat)
    (hu : t u = i) (hn : u ∉ vs) (ho : u ∉ outer) :
    select m t i p.2 (vs ++ u::outer) = some u ↔
    ∃ b, walk m t i p vs = some (p.1,b) ∧ m u ≤ b := by
  induction vs generalizing p with
  | nil =>
    simp only [List.nil_append,step,walk]
    have ne : select m t i p.2 outer ≠ some u :=
      fun h => ho (sub m t i _ _ _ h)
    obtain ⟨v,b⟩ := p
    simp only [Option.some.injEq,Prod.mk.injEq,true_and] at *
    split <;> simp_all <;> omega
  | cons v vs ih =>
    simp only [List.mem_cons,not_or] at hn
    rw [List.cons_append,step,walk,pass]
    by_cases h : p.2 < m v
    · simp [h,ih p hn.2]
    by_cases g : i < t v
    · simp only [ite_eq_right h, ite_eq_left g, Option.bind_some]
      exact ih (p.1,m v) hn.2
    · simp [h,g,Ne.symm hn.1]

theorem origin (p q : Ticket) (vs : List Nat)
    (e : walk m t i p vs = some q) : p.1 = q.1 := by
  induction vs generalizing p with
  | nil => simp [walk] at e; rw [e]
  | cons v vs ih =>
    rw [walk,pass] at e
    split at e
    · exact ih p e
    · split at e
      · exact ih (p.1,m v) e
      · contradiction

def support (u : Nat) (f : Forest) :=
  uses (compile m t (t u) name (fun l => decide (m u ≤ l)) f)

-- u is the caller, f its child forest. outer contains the
-- remaining ancestors of u. It can be empty.
theorem exactSupport (u : Nat) (f : Forest) (outer : List Nat)
    (hu : ∀ p ∈ paths f, u ∉ p.2) (ho : u ∉ outer) (x : A) :
    x ∈ support m t name u f ↔
    ∃ p ∈ paths f, t p.1 = t u ∧
      select m t (t p.1) (m p.1) (p.2 ++ u::outer) = some u ∧
      name p.1 = x := by
  rw [support,projection,pathFormula]
  simp only [visible,List.mem_filterMap,decide_eq_true_eq]
  constructor
  · rintro ⟨q,⟨p,hp,e⟩,le,hx⟩
    unfold start at e
    split at e
    · rename_i h
      have a : p.1 = q.1 := origin m t (t u) (p.1,m p.1) q p.2 e
      refine ⟨p,hp,h,?_,a ▸ ?_⟩
      · rw [h]
        apply (reach m t (t u) (p.1,m p.1) p.2 u outer rfl (hu p hp) ho).mpr
        exact ⟨q.2,by simpa only [a] using e,le⟩
      · exact hx
    · contradiction
  · rintro ⟨p,hp,h,sel,hx⟩
    rw [h] at sel
    obtain ⟨b,hb,le⟩ := (reach m t (t u) (p.1,m p.1) p.2 u outer
      rfl (hu p hp) ho).mp sel
    exact ⟨(p.1,b),⟨p,hp,by simp [start,h,hb]⟩,le,hx⟩

#print axioms exactSupport

-- Match the flat word's actual bottom scan. "numbered" states
-- only consecutive preorder positions and the displayed depths.
def size : Forest → Nat
  | .nil => 0
  | .node _ cs rs => 1 + size cs + size rs

variable (d : Nat → Nat)
def numbered (n h : Nat) : Forest → Prop
  | .nil => True
  | .node v cs rs => v = n ∧ d v = h ∧
        numbered (n+1) (h+1) cs ∧ numbered (n+1+size cs) h rs

def before (n h : Nat) :=
  minima d false h (List.range n).reverse

theorem beforeStep (n h : Nat) :
    before d (n+1) h =
    if d n < h then n :: before d n (d n) else before d n h := by
  simp [before,List.range_succ,minima]

theorem skipBlock (f : Forest) (n h b : Nat)
    (ok : numbered d n h f) (le : b ≤ h) :
    before d (n + size f) b = before d n b := by
  induction f generalizing n h with
  | nil => rfl
  | node v cs rs hc hr =>
    obtain ⟨rfl,hv,oc,orr⟩ := ok
    rw [size,← Nat.add_assoc,← Nat.add_assoc,hr _ _ orr le,
        hc _ _ oc (by omega),beforeStep]
    simp [hv,Nat.not_lt.mpr le]

theorem ancestorPath (f : Forest) (n h : Nat)
    (ok : numbered d n h f) (p : Path) (hp : p ∈ paths f) :
    n ≤ p.1 ∧ p.1 < n + size f ∧ (∀ j ∈ p.2, n ≤ j) ∧
    before d p.1 (d p.1) = p.2 ++ before d n h := by
  induction f generalizing n h p with
  | nil => simp [paths] at hp
  | node v cs rs hc hr =>
    obtain ⟨rfl,hv,oc,orr⟩ := ok
    rw [size]
    simp only [paths,List.mem_append,List.mem_cons,List.mem_map] at hp
    rcases hp with (rfl|⟨q,hq,rfl⟩)|hs
    · simp [hv]; omega
    · obtain ⟨a,b,c,e⟩ := hc _ _ oc q hq
      rw [beforeStep,hv,ite_eq_left (by omega)] at e
      simp only [List.append_assoc,List.singleton_append]
      refine ⟨by omega,by omega,?_,e⟩
      intro j hj
      rcases List.mem_append.mp hj with k|k
      · exact Nat.le_trans (by omega) (c j k)
      · simp_all
    · obtain ⟨a,b,c,e⟩ := hr _ _ orr p hs
      rw [skipBlock d cs _ _ h oc (by omega),beforeStep,hv,
          ite_eq_right (by omega)] at e
      exact ⟨by omega,by omega,fun j k => Nat.le_trans (by omega) (c j k),e⟩

theorem beforeLt (n h : Nat) (j : Nat) (hj : j ∈ before d n h) : j < n := by
  induction n generalizing h with
  | zero => simp [before,minima] at hj
  | succ n ih =>
    rw [beforeStep] at hj
    split at hj
    · rcases List.mem_cons.mp hj with rfl|e
      · omega
      · exact Nat.lt_succ_of_lt (ih _ e)
    · exact Nat.lt_succ_of_lt (ih _ hj)

open BM4CutWitness (Word depth level colour bottom)

def caller (w : Word) (v : Nat) :=
  (minima (level w) true (level w v) (bottom w v)).find?
    (fun j => decide (colour w j ≤ colour w v))

theorem wordSupport (w : Word) (u : Nat) (f : Forest)
    (ok : numbered (depth w) (u+1) (depth w u+1) f)
    (len : u + 1 + size f ≤ w.length) (x : A) :
    x ∈ support (level w) (colour w) name u f ↔
    ∃ p ∈ paths f, p.1 < w.length ∧ colour w p.1 = colour w u ∧
      caller w p.1 = some u ∧ name p.1 = x := by
  have shape := ancestorPath (depth w) f _ _ ok
  have fresh : ∀ p ∈ paths f, u ∉ p.2 :=
    fun p h e => (Nat.lt_irrefl u) ((shape p h).2.2.1 u e)
  have old : u ∉ before (depth w) u (depth w u) :=
    fun e => (Nat.lt_irrefl u) (beforeLt _ _ _ _ e)
  rw [exactSupport _ _ _ _ _ _ fresh old]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  obtain ⟨_,lt,_,a⟩ := shape p hp
  rw [beforeStep,ite_eq_left (by omega)] at a
  change bottom w p.1 = _ at a
  simp only [caller,a,select,and_iff_right (Nat.lt_of_lt_of_le lt len)]

#print axioms wordSupport

theorem occurs (f : Forest) (n h : Nat) (ok : numbered d n h f)
    (v : Nat) (lo : n ≤ v) (hi : v < n + size f) :
    ∃ p ∈ paths f, p.1 = v := by
  induction f generalizing n h with
  | nil => simp [size] at hi; omega
  | node j cs rs hc hr =>
    obtain ⟨rfl,_,a,b⟩ := ok
    rw [size] at hi
    by_cases e : v = j
    · exact ⟨(j,[]),by simp [paths],e.symm⟩
    by_cases k : v < j + 1 + size cs
    · obtain ⟨p,hp,rfl⟩ := hc _ _ a (by omega) k
      exact ⟨(p.1,p.2 ++ [j]),by simp [paths]; grind,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := hr _ _ b (by omega) (by omega)
      exact ⟨p,by simp [paths,hp],rfl⟩

def reports (w : Word) (u : Nat) (f : Forest) (v : Nat) :=
  u < v ∧ v < u+1+size f ∧ colour w v = colour w u ∧ caller w v = some u

theorem intervalSupport (w : Word) (u : Nat) (f : Forest)
    (ok : numbered (depth w) (u+1) (depth w u+1) f)
    (len : u + 1 + size f ≤ w.length) (x : A) :
    x ∈ support (level w) (colour w) name u f ↔
    ∃ v, reports w u f v ∧ name v = x := by
  rw [wordSupport name w u f ok len]
  constructor
  · rintro ⟨p,hp,_,c,s,hx⟩
    obtain ⟨lo,hi,_⟩ := ancestorPath _ _ _ _ ok p hp
    exact ⟨p.1,⟨lo,hi,c,s⟩,hx⟩
  · rintro ⟨v,⟨lo,hi,c,s⟩,hx⟩
    obtain ⟨p,hp,rfl⟩ := occurs _ _ _ _ ok v lo hi
    exact ⟨p,hp,Nat.lt_of_lt_of_le hi len,c,s,hx⟩

open BM4CutWitness (accepted checkAt guard)

theorem checked (w : Word) (u : Nat) (f : Forest)
    (ok : numbered (depth w) (u+1) (depth w u+1) f)
    (len : u + 1 + size f ≤ w.length) (strict : Bool)
    (good : accepted w strict = true) (x : A)
    (used : x ∈ support (level w) (colour w) name u f) :
    ∃ v, reports w u f v ∧ name v = x ∧ guard w v u strict = true := by
  obtain ⟨v,hv,hx⟩ := (intervalSupport name w u f ok len x).mp used
  refine ⟨v,hv,hx,?_⟩
  obtain ⟨_,hi,c,s⟩ := hv
  have a := List.all_eq_true.mp good v
    (List.mem_range.mpr (Nat.lt_of_lt_of_le hi len))
  unfold checkAt at a
  unfold caller at s
  simp only [Bool.and_eq_true] at a
  have z := a.2
  rw [s] at z
  simpa [c] using z

variable {B : Type}

def rename (g : B → A) : Record B → Record A
  | .empty => .empty
  | .pair a b => .pair (rename g a) (rename g b)
  | .apply s a => .apply (s.map g) (rename g a)
  | .higher a b => .higher (rename g a) (rename g b)

theorem image (g : B → A) (r : Record A) :
    (∃ q, rename g q = r) ↔ ∀ x ∈ uses r, ∃ y, g y = x := by
  constructor
  · rintro ⟨q,rfl⟩
    induction q with
    | empty => simp [rename,uses]
    | pair a b ha hb | higher a b ha hb =>
      simp only [rename,uses,List.mem_append]
      grind
    | apply s a ha =>
      cases s <;> simp [rename,uses] <;> grind
  · induction r with
    | empty => exact fun _ => ⟨.empty,rfl⟩
    | pair a b ha hb =>
      intro h
      obtain ⟨p,hp⟩ := ha (fun x hx => h x (List.mem_append_left _ hx))
      obtain ⟨q,hq⟩ := hb (fun x hx => h x (List.mem_append_right _ hx))
      exact ⟨.pair p q,by simp [rename,hp,hq]⟩
    | higher a b ha hb =>
      intro h
      obtain ⟨p,hp⟩ := ha (fun x hx => h x (List.mem_append_left _ hx))
      obtain ⟨q,hq⟩ := hb (fun x hx => h x (List.mem_append_right _ hx))
      exact ⟨.higher p q,by simp [rename,hp,hq]⟩
    | apply s a ha =>
      intro h
      obtain ⟨p,hp⟩ := ha (fun x hx => h x (List.mem_append_right _ hx))
      cases s with
      | none => exact ⟨.apply none p,by simp [rename,hp]⟩
      | some x =>
        obtain ⟨y,hy⟩ := h x (by simp [uses])
        exact ⟨.apply (some y) p,by simp [rename,hp,hy]⟩

theorem liftIff (g : B → A) (w : Word) (u : Nat) (f : Forest)
    (ok : numbered (depth w) (u+1) (depth w u+1) f)
    (len : u + 1 + size f ≤ w.length) :
    (∃ q, rename g q =
      compile (level w) (colour w) (colour w u) name
        (fun l => decide (level w u ≤ l)) f) ↔
    (∀ v, reports w u f v → ∃ y, g y = name v) := by
  rw [image]
  change (∀ x ∈ support (level w) (colour w) name u f, _) ↔ _
  simp only [intervalSupport name w u f ok len]
  constructor
  · exact fun h v hv => h (name v) ⟨v,hv,rfl⟩
  · rintro h x ⟨v,hv,rfl⟩
    exact h v hv

#print axioms intervalSupport
#print axioms checked
#print axioms liftIff
end BM4Scan

namespace BM4Scan
variable {A : Type} (m t : Nat → Nat) (i : Nat) (name : Nat → A)

-- The paper's separate treatment of first returns.
abbrev Branch := Nat × Forest

def returns (b : Nat) : Forest → List Branch
  | .nil => []
  | .node v cs rs =>
    (if m v < b then [] else if m v = b then [(v,cs)]
      else returns b cs) ++ returns b rs

def immediate (b : Nat) : Forest → List Branch
  | .nil => []
  | .node v cs rs =>
    (if m v < b then [] else if m v = b then [(v,cs)]
      else (v,cs) :: returns m b cs) ++ immediate b rs

def contribution (q : Branch) : List A :=
  if i < t q.1 then
    uses (compile m t i name (fun l => decide (m q.1 ≤ l)) q.2)
  else if t q.1 = i then [name q.1] else []

theorem atNode (v : Nat) (cs rs : Forest) (k : Nat → Bool) (x : A) :
    x ∈ uses (compile m t i name k (.node v cs rs)) ↔
    ((k (m v) = true ∧ x ∈ contribution m t i name (v,cs)) ∨
      x ∈ uses (compile m t i name (fun l => k l && decide (l < m v)) cs)) ∨
      x ∈ uses (compile m t i name k rs) := by
  by_cases a : k (m v) = true <;> by_cases b : i < t v <;>
    by_cases c : t v = i <;> simp [compile,uses,a,b,c,contribution,or_assoc]

theorem emptyWindow (k : Nat → Bool) (h : ∀ l, k l = false)
    (f : Forest) (x : A) : x ∉ uses (compile m t i name k f) := by
  rw [projection]
  simp [visible,h]

theorem oneLevel (b : Nat) (f : Forest) (x : A) :
    x ∈ uses (compile m t i name (fun l => decide (l = b)) f) ↔
    x ∈ (returns m b f).flatMap (contribution m t i name) := by
  induction f with
  | nil => simp [compile,uses,returns]
  | node v cs rs hc hr =>
    rw [atNode,returns,List.flatMap_append,List.mem_append,hr]
    by_cases h : m v ≤ b
    · have a := emptyWindow m t i name
        (fun l => decide (l = b) && decide (l < m v))
        (by intro l; simp; omega) cs x
      by_cases e : m v = b
      · simp [e] at a ⊢
        grind
      · simp [a,e,show m v < b by omega]
    · have a : (fun l => decide (l = b) && decide (l < m v)) =
          (fun l => decide (l = b)) := by
        funext l; by_cases e : l = b <;> simp [e] <;> omega
      simp only [a,hc]
      simp [show ¬m v < b by omega,show m v ≠ b by omega]

-- Only the immediate child edge bound is needed.
def unitEdges (b : Nat) : Forest → Prop
  | .nil => True
  | .node v _ rs => m v ≤ b+1 ∧ unitEdges b rs

theorem childFormula (b : Nat) (f : Forest) (x : A) (ok : unitEdges m b f) :
    x ∈ uses (compile m t i name (fun l => decide (b ≤ l)) f) ↔
    x ∈ (immediate m b f).flatMap (contribution m t i name) := by
  induction f with
  | nil => simp [compile,uses,immediate]
  | node v cs rs _ hr =>
    obtain ⟨le,tail⟩ := ok
    rw [atNode,immediate,List.flatMap_append,List.mem_append,hr tail]
    by_cases h : m v ≤ b
    · have a := emptyWindow m t i name
        (fun l => decide (b ≤ l) && decide (l < m v))
        (by intro l; simp; omega) cs x
      by_cases e : m v = b
      · simp [e] at a ⊢
        grind
      · simp [a,show m v < b by omega,show ¬b ≤ m v by omega]
    · have a : (fun l => decide (b ≤ l) && decide (l < m v)) =
          (fun l => decide (l = b)) := by
        funext l; by_cases e : l = b <;> by_cases q : b ≤ l <;> by_cases r : l < m v <;> simp [e,q,r] <;> omega
      simp only [a,oneLevel]
      simp [show ¬m v < b by omega,show m v ≠ b by omega,show b ≤ m v by omega]

#print axioms childFormula
end BM4Scan

namespace BM4Scan
open BM4CutWitness (Word level colour depth accepted)

-- A lower-colour call hides its body. Its argument still
-- reports to the caller at column one.
def testWord : Word := [(0,0,0),(1,1,1),(2,2,0),(3,1,1)]
def testChildren := Forest.node 2 (.node 3 .nil .nil) .nil

theorem returnArgument :
    accepted testWord true = true ∧
    numbered (depth testWord) 2 2 testChildren ∧
    support (level testWord) (colour testWord) id 1 testChildren = [3] ∧
    caller testWord 3 = some 1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  simp [numbered, testChildren, depth, testWord]

#print axioms returnArgument
end BM4Scan
