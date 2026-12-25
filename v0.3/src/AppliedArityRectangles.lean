import AppliedArityLocalLaws

/- Codex and Anton Setzer. OpenAI grant-supported work.
   Enumerate the cells on which a normalized comparison
   table can be read. -/
namespace BM4Applied.ArityLocalLaws
open OrderedPlaces (Order)
open NormalizedCross (Cross increasing)
open PtyxTwo (Realized Rect)

abbrev IncreasingMap (a n : Nat) := {u : Fin a → Fin n // increasing (points n).sign u}

def makeRect {a b n : Nat} (u : IncreasingMap a n) (v : IncreasingMap b n) :
    Rect a b :=
  ⟨fun i j => (points n).sign (u.val i) (v.val j),
    Fin n,points n,u.val,v.val,u.property,v.property,rfl⟩

def maps (a n : Nat) : List (IncreasingMap a n) :=
  (PointWindows.maps a n).filterMap fun u =>
    letI : Decidable (increasing (points n).sign u) := by
      unfold increasing
      infer_instance
    if h : increasing (points n).sign u then some ⟨u,h⟩ else none

theorem mapsExhaustive {a n : Nat} (u : IncreasingMap a n) : u ∈ maps a n := by
  apply List.mem_filterMap.mpr
  exact ⟨u.val,PointWindows.mapsComplete _,dite_eq_left u.property⟩

def rectangles (a b : Nat) : List (Rect a b) :=
  (maps a (a+b)).flatMap fun u => (maps b (a+b)).map (makeRect u)

theorem rectanglesExhaustive {a b : Nat} (q : Rect a b) : q ∈ rectangles a b := by
  obtain ⟨r,X,o,u,v,hu,hv,rfl⟩ := q
  let s := List.ofFn u ++ List.ofFn v
  have bound : s.length ≤ a+b := by simp [s]
  have inU (i : Fin a) : u i ∈ s := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have inV (i : Fin b) : v i ∈ s := List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let u' : IncreasingMap a (a+b) :=
    ⟨fun i => rank o s bound ⟨u i,inU i⟩,fun i j h =>
      (keepsRank o s bound ⟨u i,inU i⟩ ⟨u j,inU j⟩).trans (hu i j h)⟩
  let v' : IncreasingMap b (a+b) :=
    ⟨fun i => rank o s bound ⟨v i,inV i⟩,fun i j h =>
      (keepsRank o s bound ⟨v i,inV i⟩ ⟨v j,inV j⟩).trans (hv i j h)⟩
  refine List.mem_flatMap.mpr ⟨u',mapsExhaustive u',List.mem_map.mpr ⟨v',mapsExhaustive v',?_⟩⟩
  apply Subtype.ext
  funext i j
  exact keepsRank o s bound ⟨u i,inU i⟩ ⟨v j,inV j⟩

def isRealized {a b : Nat} (r : Cross a b) : Bool :=
  (rectangles a b).any fun q => decide (∀ i j, q.val i j = r i j)

theorem isRealizedIff {a b : Nat} (r : Cross a b) :
    isRealized r = true ↔ Realized r := by
  simp only [isRealized,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨q,_,h⟩
    rw [← funext (fun i => funext (h i))]
    exact q.property
  · intro h
    exact ⟨⟨r,h⟩,rectanglesExhaustive ⟨r,h⟩,fun _ _ => rfl⟩

#print axioms rectanglesExhaustive
#print axioms isRealizedIff
end BM4Applied.ArityLocalLaws
