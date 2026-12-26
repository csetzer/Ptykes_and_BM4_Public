import BM4KindsProjection

/- A typed name carries its recursive arity. Forget the
   ordering and the guard, but keep individual occurrences,
   sharing, and which local names are bound. Name numbers
   are local to the support currently being considered.
   At binding the fresh list is in slot order, which need
   not be the order of occurrences in the body. -/
namespace BM4Kinds
structure Atom where
  number : Nat
  kind : Kind

def kinds (xs : List Atom) := xs.map Atom.kind

structure Binding where
  tag : Atom
  fresh : List Atom
  body : List Atom
  history : List Kind
  arity : kinds fresh = tag.kind.slots
  used : fresh ⊆ body

-- Numbering within this support must be unambiguous.
-- Use an explicit test so that the theorem works with
-- local renumberings, even of recursively typed names.
def Binding.old (b : Binding) :=
  b.body.filter fun x => !(b.fresh.any fun y => decide (x.number = y.number))

def Binding.Scoped (b : Binding) :=
  ∀ x ∈ b.body, ∀ y ∈ b.body, x.number = y.number → x = y

def Binding.branch (b : Binding) : Branch :=
  ⟨b.tag.kind,kinds b.old,b.history⟩

theorem Binding.split (b : Binding) (s : b.Scoped) (x : Atom) :
    x ∈ b.body ↔ x ∈ b.fresh ++ b.old := by
  rw [List.mem_append]
  constructor
  · intro m
    cases h : b.fresh.any (fun y => decide (x.number = y.number)) with
    | false => exact .inr (List.mem_filter.mpr ⟨m,by rw [h]; rfl⟩)
    | true =>
      obtain ⟨y,p,q⟩ := List.any_eq_true.mp h
      exact .inl ((s x m y (b.used p) (of_decide_eq_true q)).symm ▸ p)
  · exact fun p => p.elim (fun m => b.used m) (fun m => (List.mem_filter.mp m).1)

theorem Binding.recover (b : Binding) (s : b.Scoped) (q : Kind) :
    q ∈ kinds b.body ↔ q ∈ b.branch.body := by
  change _ ↔ q ∈ b.tag.kind.slots ++ kinds b.old
  rw [← b.arity]
  unfold kinds
  rw [← List.map_append,List.mem_map,List.mem_map]
  exact exists_congr fun x => and_congr_left' (b.split s x)

-- A support derivation keeps no information about whether
-- the order tests succeeded. Each word is built out of
-- applications and constants. There is no limit on the
-- number or relative placement of occurrences.
inductive Named : Nat → List Atom → List Kind → Prop where
  | empty {n} : Named n [] []
  | app {n} (f : Atom) (args : List Atom)
      (bound : f.kind.level ≤ n) (arity : kinds args = f.kind.slots)
      (ok : ∀ x ∈ f :: args, Proper x.kind) :
      Named n (f :: args) (kinds (f :: args))
  | join {n x y h g} (a : Named n x h) (b : Named n y g) :
      Named n (x ++ y) (h ++ g)
  | number {n x y h} (a : Named n x h) (same : ∀ i, i ∈ x ↔ i ∈ y) :
      Named n y h
  | rename {n x h} (a : Named n x h) (f : Atom → Atom)
      (preserve : ∀ i ∈ x, (f i).kind = i.kind) : Named n (x.map f) h
  | bind {n old h} (bs : List Binding)
      (upper : Named (n+1) (old ++ bs.map Binding.tag) h)
      (low : ∀ i ∈ old, i.kind.level ≤ n)
      (high : ∀ b ∈ bs, b.tag.kind.level = n+1)
      (scopeOk : ∀ b ∈ bs, b.Scoped)
      (bodies : ∀ b ∈ bs, Named n b.body b.history) :
      Named n (old ++ bs.flatMap Binding.old) (h ++ bs.flatMap Binding.history)

variable {n : Nat} {x : List Atom} {h : List Kind}

theorem forgetNames (a : Named n x h) : Trace n (kinds x) h := by
  induction a with
  | empty => exact .empty
  | app f args bound arity ok =>
    have e : kinds (f :: args) = star f.kind := congrArg (List.cons _) arity
    rw [e]
    apply Trace.single bound
    intro q m
    rw [← e] at m
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
    exact ok x p
  | join _ _ ih jh =>
    unfold kinds
    rw [List.map_append]
    exact .merge ih jh
  | number _ same ih =>
    apply Trace.relist ih
    intro q
    rw [kinds,kinds,List.mem_map,List.mem_map]
    exact exists_congr fun i => and_congr_left' (same i)
  | rename _ f p ih =>
    unfold kinds
    rw [List.map_map,List.map_congr_left (f := Atom.kind ∘ f) (g := Atom.kind) p]
    exact ih
  | @bind n old h bs _ low high scopeOk _ ih bh =>
    have hu : Trace (n+1) (head (kinds old) (bs.map Binding.branch)) h := by
      simp only [kinds,List.map_append,List.map_map] at ih
      unfold head
      rw [List.map_map]
      exact ih
    have t : Trace n (result (kinds old) (bs.map Binding.branch))
        (h ++ (bs.map Binding.branch).flatMap Branch.history) := by
      apply Trace.collapse hu
      · intro q m
        obtain ⟨i,p,rfl⟩ := List.mem_map.mp m
        exact low i p
      · intro v m
        obtain ⟨b,p,rfl⟩ := List.mem_map.mp m
        exact high b p
      · intro v m
        obtain ⟨b,p,rfl⟩ := List.mem_map.mp m
        exact .relist (bh b p) (b.recover (scopeOk b p))
    simp only [result,List.flatMap_map] at t
    rw [kinds,List.map_append,List.map_flatMap]
    exact t

theorem namedProjection (a : Named n x h) (q : Kind) :
    (∃ i ∈ x, i.kind = q) ↔ q ∈ h ∧ q.level ≤ n :=
  List.mem_map.symm.trans (projection (forgetNames a) q)

theorem namedClosed (a : Named 0 [] h) : ∀ q ∈ h, PointFree q :=
  closed (forgetNames a)

#print axioms Binding.split
#print axioms Binding.recover
#print axioms forgetNames
#print axioms namedProjection
#print axioms namedClosed
end BM4Kinds
