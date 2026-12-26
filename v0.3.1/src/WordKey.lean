import LowerPlan

/- Finite equality of old tables and dependent word keys.
   Recover nullary diagrams from the matrix as in LowerTables.
   At higher levels compare a dependent function on a list
   covering its argument type. Enumerate functions for the
   next level by updating all coordinates of a default value.
   Delaying the list avoids enumerating the output space just
   to compare two elements.

   The test inspects the full typed data, including padding.
   It compares body codes literally, so a prior normalization
   is needed to use it modulo a syntactic equivalence.
   There is no equality oracle for arbitrary functions.
   The finite argument sets can still be extremely large. -/
namespace BM4Lower
open BM4Kinds

mutual
  def kindEq : DecidableEq Kind
    | .mk i x, .mk j y =>
      letI : Decidable (x = y) := kindsEq x y
      decidable_of_iff _ (iff_of_eq (Kind.mk.injEq i x j y).symm)
  def kindsEq : DecidableEq (List Kind)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun e => nomatch e)
    | _ :: _, [] => isFalse (fun e => nomatch e)
    | x :: xs, y :: ys =>
      letI : Decidable (x = y) := kindEq x y
      letI : Decidable (xs = ys) := kindsEq xs ys
      decidable_of_iff _ (iff_of_eq (List.cons.injEq x xs y ys).symm)
end
instance : DecidableEq Kind := kindEq
#print axioms kindEq

namespace Probes
structure Cover (X : Type) where
  eq : DecidableEq X
  listing : Unit → List X
  mem : ∀ x, x ∈ listing ()

def Cover.all {X : Type} (a : Cover X) := a.listing ()

variable {X Y : Type}

def through (e : Iso X Y) (a : Cover Y) : Cover X where
  eq x y := @decidable_of_iff _ _ (e.exact x y) (a.eq _ _)
  listing _ := a.all.map e.up
  mem x := List.mem_map.mpr ⟨_,a.mem (e.down x),e.back x⟩

def prod (x : Cover X) (y : Cover Y) : Cover (X × Y) where
  eq := by letI := x.eq; letI := y.eq; infer_instance
  listing _ := x.all.flatMap (fun i => y.all.map (Prod.mk i))
  mem z := List.mem_flatMap.mpr ⟨_,x.mem z.1,List.mem_map.mpr ⟨_,y.mem z.2,rfl⟩⟩

def sum (x : Cover X) (y : Cover Y) : Cover (X ⊕ Y) where
  eq := by letI := x.eq; letI := y.eq; infer_instance
  listing _ := x.all.map Sum.inl ++ y.all.map Sum.inr
  mem
    | .inl i => List.mem_append_left _ (List.mem_map_of_mem (x.mem i))
    | .inr j => List.mem_append_right _ (List.mem_map_of_mem (y.mem j))

def sub (x : Cover X) (p : X → Prop) [DecidablePred p] : Cover (Subtype p) where
  eq := by letI := x.eq; infer_instance
  listing _ := x.all.filterMap (fun i => if h : p i then some ⟨i,h⟩ else none)
  mem i := List.mem_filterMap.mpr ⟨_,x.mem i.val,by simp [i.property]⟩

def fin (n : Nat) : Cover (Fin n) where
  eq := inferInstance
  listing _ := List.finRange n
  mem i := List.mem_finRange i

def bit : Cover Bool := ⟨inferInstance,fun _ => [false,true],by intro i; cases i <;> decide⟩
def ord : Cover Ordering := ⟨inferInstance,fun _ => [.lt,.eq,.gt],by intro i; cases i <;> decide⟩

variable {B : X → Type}

def put [DecidableEq X] (i : X) (b : B i) (f : ∀ j, B j) : ∀ j, B j :=
  fun j => if e : i = j then e ▸ b else f j

def fill [DecidableEq X] (y : ∀ i, Cover (B i)) (d : ∀ i, B i) :
    List X → List (∀ i, B i)
  | [] => [d]
  | i :: is => (y i).all.flatMap (fun b => (fill y d is).map (put i b))

theorem fillCovers [DecidableEq X] (y : ∀ i, Cover (B i)) (d f : ∀ i, B i)
    (is : List X) : ∃ g ∈ fill y d is, ∀ i ∈ is, g i = f i := by
  induction is with
  | nil => exact ⟨d,List.mem_cons_self,fun _ h => nomatch h⟩
  | cons i is ih =>
    obtain ⟨g,m,e⟩ := ih
    refine ⟨put i (f i) g,List.mem_flatMap.mpr
      ⟨_,(y i).mem (f i),List.mem_map.mpr ⟨_,m,rfl⟩⟩,?_⟩
    intro j a
    by_cases u : i = j
    · subst j; simp [put]
    · rw [put,dite_eq_right u]
      exact e j ((List.mem_cons.mp a).resolve_left (Ne.symm u))

def dep (x : Cover X) (y : ∀ i, Cover (B i)) (d : ∀ i, B i) : Cover (∀ i, B i) :=
  letI := x.eq
  { eq := fun f g =>
      letI : DecidablePred (fun i => f i = g i) := fun i => (y i).eq _ _
      decidable_of_iff (∀ i ∈ x.all, f i = g i)
        ⟨fun h => funext fun i => h i (x.mem i),fun h i _ => congrFun h i⟩
    listing := fun _ => fill y d x.all
    mem := fun f => by
      obtain ⟨g,m,e⟩ := fillCovers y d f x.all
      have h : g = f := funext (fun i => e i (x.mem i))
      exact h ▸ m }

def bottom (k : Kind) : Cover (Bottom k) :=
  sub (fin k.slots.length) (fun i => (child k i).level = 1)

def high (k : Kind) : Cover (High k) :=
  sub (fin k.slots.length) (fun i => 1 < (child k i).level)

def null (x : Cover X) : Cover (Nulls X) :=
  through (base X) (dep x (fun _ => dep x (fun _ => ord) (fun _ => .eq))
    (fun _ _ => .eq))

abbrev Full (F : Family) := ∀ {X I : Type}, Cover X → Cover I → (a : I → Kind) →
  Cover (F X I a)

def layer {F : Family} (h : Full F) : Full (Layer Nulls F) :=
  fun {_ I} x i a =>
    let one (k : Kind) : Cover (One F k) := h (bottom k) (high k) (profile k)
    let both (k l : Kind) : Cover (Both F k l) :=
      h (sum (bottom k) (bottom l)) (sum (high k) (high l))
        (Sum.elim (profile k) (profile l))
    let same : Cover (I → I → Bool) :=
      dep i (fun _ => dep i (fun _ => bit) (fun _ => false)) (fun _ _ => false)
    let chk : Cover (∀ j, One F (a j) → Bool) :=
      dep i (fun j => dep (one (a j)) (fun _ => bit) (fun _ => false)) (fun _ _ => false)
    let cmp : Cover (∀ j k, Both F (a j) (a k) → Ordering) :=
      dep i (fun j => dep i (fun k =>
        dep (both (a j) (a k)) (fun _ => ord) (fun _ => .eq)) (fun _ _ => .eq))
        (fun _ _ _ => .eq)
    through
      ⟨fun d => (d.bottom,d.same,d.chk,d.cmp),
       fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩
      (prod (null x) (prod same (prod chk cmp)))

def old : (n : Nat) → Full (Old n)
  | 0 => fun x _ _ => null x
  | n+1 => layer (old n)

def one (n : Nat) (k : Kind) : Cover (One (Old n) k) :=
  old n (bottom k) (high k) (profile k)

#print axioms one
end Probes

def exactTest {n : Nat} {k : Kind} (f : One (Old n) k) : Test n k :=
  letI := (Probes.one n k).eq
  testOf f (fun g => decide (g = f)) (fun _ => decide_eq_true_iff)

structure WordKey (n : Nat) (Code : Kind → Type) where
  k : Kind
  fixed : One (Old n) k
  code : Code k

instance {n : Nat} {Code : Kind → Type} [∀ k, DecidableEq (Code k)] : DecidableEq (WordKey n Code) := by
  rintro ⟨k,f,b⟩ ⟨l,g,c⟩
  by_cases e : k = l
  · subst l
    letI := (Probes.one n k).eq
    exact decidable_of_iff (f = g ∧ b = c) ⟨fun h => by rw [h.1,h.2],fun h => by
      cases h; exact ⟨rfl,rfl⟩⟩
  · exact isFalse (fun h => e (congrArg WordKey.k h))

def keyEq {n : Nat} {Code : Kind → Type} [∀ k, DecidableEq (Code k)] (x y : WordKey n Code) : Bool :=
  decide (x = y)

theorem keyEq_iff {n : Nat} {Code : Kind → Type} [∀ k, DecidableEq (Code k)] (x y : WordKey n Code) :
    keyEq x y = true ↔ x = y := decide_eq_true_iff

-- A comparison cell with one higher place. The two keys
-- have the same kind, body and checks, but different signs.
private def sample (s : Ordering) : WordKey 1 (fun _ => Nat) :=
  ⟨.mk 3 [.mk 2 []],
    ⟨nulls (fun _ _ => .eq),fun _ _ => true,fun _ _ => true,fun _ _ _ => s⟩,0⟩

#guard keyEq (sample .lt) (sample .lt)
#guard !(keyEq (sample .lt) (sample .gt))
#guard !(keyEq (sample .lt) {sample .lt with code := 1})

#print axioms exactTest
#print axioms keyEq
#print axioms keyEq_iff
end BM4Lower
