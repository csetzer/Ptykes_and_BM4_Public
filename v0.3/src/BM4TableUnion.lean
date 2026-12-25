import BM4TableLocal

/- The new slot needs just the finite joint table.
   Agreement on the requested cross entries suffices;
   the value returned outside the fragment is arbitrary.
   Names are indexed by bodies, so a repeated occurrence
   never creates a second name. -/
namespace BM4Table
open BM4Tower
variable {A I : Type}
variable (d : Nat) (ra : A → A → Ordering) (ci : I → I → Ordering)
    (i : Nat) (T : Tables A I)

theorem onEntries (x y : Node A I) (f : Node A I → Node A I → Ordering)
    (h : ∀ u v, Uses d x i u → Uses d y i v → f u v = cmp d ra ci i T u v) :
    cmp d ra ci (i+1) (put T i f) x y = cmp d ra ci i T x y := by
  refine Eq.trans ?_ (step d ra ci i T x y)
  apply cmpLocal
  intro j u v a b
  by_cases l : j = i
  · subst j
    simpa [put] using h u v (Front.lastSlot.mp a) (Front.lastSlot.mp b)
  · simp only [put,ite_eq_right l]

variable [DecidableEq (Node A I)]

def fill (bs : List (Node A I)) (f : Node A I → Node A I → Ordering)
    (x y : Node A I) : Ordering :=
  if x ∈ bs ∧ y ∈ bs then f x y else .eq

theorem fillOn {bs : List (Node A I)} {f : Node A I → Node A I → Ordering}
    {x y : Node A I} (u : x ∈ bs) (v : y ∈ bs) : fill bs f x y = f x y := by
  rw [fill,ite_eq_left ⟨u,v⟩]

theorem onFragment (x y : Node A I) (V : List (Node A I))
    (l : ∀ u, Uses d x i u → u ∈ V) (r : ∀ v, Uses d y i v → v ∈ V) :
    cmp d ra ci (i+1) (put T i (fill V (cmp d ra ci i T))) x y =
      cmp d ra ci i T x y :=
  onEntries d ra ci i T x y _ (fun u v a b => fillOn (l u a) (r v b))

def joint (x y : Node A I) : Ordering :=
  cmp d ra ci (i+1)
    (put T i (fill (listing d i x ++ listing d i y) (cmp d ra ci i T))) x y

theorem jointEq (x y : Node A I) :
    joint d ra ci i T x y = cmp d ra ci i T x y :=
  onFragment d ra ci i T x y (listing d i x ++ listing d i y)
    (fun u a => List.mem_append.mpr (.inl ((listed d i x u).mpr a)))
    (fun v b => List.mem_append.mpr (.inr ((listed d i y v).mpr b)))

#print axioms onEntries
#print axioms fillOn
#print axioms onFragment
#print axioms jointEq
end BM4Table
