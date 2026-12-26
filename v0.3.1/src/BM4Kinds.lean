import Std

/- Support calculation for all finite types in the word
   tower. A kind remembers the level and recursive arity,
   not the identity of a name or its comparison tables.
   We record every intermediate support, not just the
   visible support after the last collapse. -/
namespace BM4Kinds

inductive Kind where
  | mk (level : Nat) (slots : List Kind)
deriving Repr

def Kind.level : Kind → Nat | .mk j _ => j
def Kind.slots : Kind → List Kind | .mk _ v => v
def star (k : Kind) := k :: k.slots
def Proper (k : Kind) := ∀ q ∈ k.slots, q.level < k.level

def Covers (v : List Kind) :=
  ∀ k ∈ v, ∃ c ∈ v, star c ⊆ v ∧ k ∈ star c

structure Valid (n : Nat) (v : List Kind) : Prop where
  level : ∀ k ∈ v, k.level ≤ n
  proper : ∀ k ∈ v, Proper k
  cover : Covers v

structure Branch where
  name : Kind
  retained : List Kind
  history : List Kind

def Branch.body (b : Branch) := b.name.slots ++ b.retained

-- At this stage 'old' is the support already visible
-- in the head, excluding the bracket names themselves.
def head (old : List Kind) (bs : List Branch) := old ++ bs.map Branch.name
def result (old : List Kind) (bs : List Branch) := old ++ bs.flatMap Branch.retained

-- 'single' is the support of one actual application.
-- Constants use 'empty'. Words use finite unions.
-- 'relist' permits sharing, permutation and any
-- renumbering that preserves the set of kinds.
-- A bracket must use all its declared slots. Its
-- retained names can already occur elsewhere.
inductive Trace : Nat → List Kind → List Kind → Prop where
  | empty {n} : Trace n [] []
  | single {n k} (bound : Kind.level k ≤ n) (proper : ∀ q ∈ star k, Proper q) :
      Trace n (star k) (star k)
  | merge {n v w h g} (a : Trace n v h) (b : Trace n w g) :
      Trace n (v ++ w) (h ++ g)
  | relist {n v w h} (a : Trace n v h) (same : ∀ q, q ∈ v ↔ q ∈ w) : Trace n w h
  | collapse {n old bs h} (upper : Trace (n+1) (head old bs) h)
      (low : ∀ k ∈ old, k.level ≤ n)
      (high : ∀ b ∈ bs, b.name.level = n+1)
      (bodies : ∀ b ∈ bs, Trace n b.body b.history) :
      Trace n (result old bs) (h ++ bs.flatMap Branch.history)

variable {n : Nat} {v w h old : List Kind} {bs : List Branch}
    {k : Kind} {b : Branch}

theorem Valid.top (a : Valid n v) (m : k ∈ v) (l : k.level = n) : star k ⊆ v := by
  obtain ⟨c,p,t,e⟩ := a.cover k m
  rcases List.mem_cons.mp e with rfl | r
  · exact t
  · exact False.elim ((Nat.not_lt_of_ge (l.symm ▸ a.level c p)) (a.proper c p k r))

theorem lower (high : ∀ b ∈ bs, b.name.level = n+1)
    (p : k ∈ head old bs) (l : k.level ≤ n) : k ∈ old := by
  rcases List.mem_append.mp p with e|e
  · exact e
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp e
  rw [high b m] at l
  exact False.elim (Nat.not_succ_le_self n l)

theorem kept (m : b ∈ bs) : b.retained ⊆ result old bs :=
  fun _ e => List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,m,e⟩)

theorem retainedBody (a : Valid (n+1) (head old bs))
    (high : ∀ b ∈ bs, b.name.level = n+1) (m : b ∈ bs) :
    b.body ⊆ result old bs := by
  intro k p
  rcases List.mem_append.mp p with e|e
  · have t : b.name ∈ head old bs := List.mem_append_right _ (List.mem_map_of_mem m)
    have l := a.proper _ t k e
    rw [high b m] at l
    exact List.mem_append_left _ (lower high (a.top t (high b m) (.tail _ e))
      (Nat.le_of_lt_succ l))
  · exact kept m e

theorem liftCover (C : Covers v) (s : v ⊆ w) (m : k ∈ v) :
    ∃ c ∈ w, star c ⊆ w ∧ k ∈ star c := by
  obtain ⟨c,j,p,q⟩ := C k m
  exact ⟨c,s j,fun _ r => s (p r),q⟩

theorem collapseValid (a : Valid (n+1) (head old bs))
    (low : ∀ k ∈ old, k.level ≤ n)
    (high : ∀ b ∈ bs, b.name.level = n+1)
    (body : ∀ b ∈ bs, Valid n b.body) : Valid n (result old bs) := by
  have incl : old ⊆ result old bs := fun _ m => List.mem_append_left _ m
  have fromBody (b) (j : b ∈ bs) := retainedBody a high j
  constructor
  · intro k m
    rcases List.mem_append.mp m with p|p
    · exact low k p
    obtain ⟨b,j,e⟩ := List.mem_flatMap.mp p
    exact (body b j).level k (List.mem_append_right _ e)
  · intro k m
    rcases List.mem_append.mp m with p|p
    · exact a.proper k (List.mem_append_left _ p)
    obtain ⟨b,j,e⟩ := List.mem_flatMap.mp p
    exact (body b j).proper k (List.mem_append_right _ e)
  · intro k m
    rcases List.mem_append.mp m with p|p
    · obtain ⟨c,j,t,e⟩ := a.cover k (List.mem_append_left _ p)
      rcases List.mem_append.mp j with r|r
      · refine ⟨c,incl r,?_,e⟩
        intro q f
        rcases List.mem_cons.mp f with rfl|g
        · exact incl r
        · exact incl (lower high (t (.tail _ g))
            (Nat.le_trans (Nat.le_of_lt (a.proper c j q g)) (low c r)))
      obtain ⟨b,u,rfl⟩ := List.mem_map.mp r
      rcases List.mem_cons.mp e with rfl|g
      · have z := low _ p
        rw [high b u] at z
        exact False.elim (Nat.not_succ_le_self n z)
      · exact liftCover (body b u).cover (fromBody b u) (List.mem_append_left _ g)
    obtain ⟨b,j,e⟩ := List.mem_flatMap.mp p
    exact liftCover (body b j).cover (fromBody b j) (List.mem_append_right _ e)

theorem valid (d : Trace n v h) : Valid n v := by
  induction d with
  | empty => exact ⟨by simp,by simp,by simp [Covers]⟩
  | @single n k l p =>
    refine ⟨?_,p,fun _ m => ⟨k,List.mem_cons_self,List.Subset.refl _,m⟩⟩
    intro q m
    rcases List.mem_cons.mp m with rfl|e
    · exact l
    · exact Nat.le_trans (Nat.le_of_lt (p k List.mem_cons_self q e)) l
  | merge _ _ a b =>
    constructor
    · intro k m; exact (List.mem_append.mp m).elim (a.level k) (b.level k)
    · intro k m; exact (List.mem_append.mp m).elim (a.proper k) (b.proper k)
    · intro k m
      exact (List.mem_append.mp m).elim
        (liftCover a.cover (fun _ e => List.mem_append_left _ e))
        (liftCover b.cover (fun _ e => List.mem_append_right _ e))
  | relist _ e a =>
    exact ⟨fun k m => a.level k ((e k).mpr m),fun k m => a.proper k ((e k).mpr m),
      fun k m => liftCover a.cover (fun q => (e q).mp) ((e k).mpr m)⟩
  | collapse _ l t _ a b => exact collapseValid a l t b

#print axioms collapseValid
#print axioms valid
end BM4Kinds
