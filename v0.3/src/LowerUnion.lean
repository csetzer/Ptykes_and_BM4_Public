import LowerBracket

/- Two placements may overlap. Selection on their joint
   list is followed by appending on the right. This is
   equivalent to selecting directly from the ambient sum.
   The proof is on the whole input to the body comparison,
   including comparisons not used by either body alone. -/
namespace BM4Lower
open BM4Kinds BM4Four.LowerSum
variable {X Y Z W I J K M : Type} {a : I → Kind} {b : J → Kind}
    {c : K → Kind} {m : M → Kind} {n : Nat}

def Positions.comp (p : Positions X a Y b) (q : Positions Y b Z c) :
    Positions X a Z c :=
  ⟨p.pts ∘ q.pts,p.names ∘ q.names,
    funext fun i => (congrFun p.profile (q.names i)).trans (congrFun q.profile i)⟩

def Positions.keep (X : Type) {I : Type} (a : I → Kind) (p : Positions Y b Z c) :
    Positions (X ⊕ Y) (Sum.elim a b) (X ⊕ Z) (Sum.elim a c) where
  pts := Sum.map id p.pts
  names := Sum.map id p.names
  profile := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact congrFun p.profile j

theorem readTwice (p : Positions X a Y b) (q : Positions Y b Z c) (e : Old n X I a) :
    q.read pickNulls (p.read pickNulls e) = (p.comp q).read pickNulls e := by
  rcases p with ⟨f,g,rfl⟩
  rcases q with ⟨h,k,rfl⟩
  cases n <;> rfl

private theorem mixed (r : X → X → Ordering) (s : Y → Y → Ordering) (f : Z → Y) :
    pickMatrix (sumSign r s) (Sum.map id f) = sumSign r (pickMatrix s f) := by
  funext i j
  cases i <;> cases j <;> rfl

theorem lowZero (p : Positions X a Y b) (e : Old 0 X I a) :
    p.read pickNulls e = pickNulls e p.pts := by
  rcases p with ⟨_,_,rfl⟩; rfl

theorem fields (p : Positions X a Y b) (e : Old (n+1) X I a) :
    (p.read pickNulls e).bottom = pickNulls e.bottom p.pts ∧
    (∀ i j, (p.read pickNulls e).same i j = e.same (p.names i) (p.names j)) ∧
    (∀ i, HEq ((p.read pickNulls e).chk i) (e.chk (p.names i))) ∧
    (∀ i j, HEq ((p.read pickNulls e).cmp i j) (e.cmp (p.names i) (p.names j))) := by
  rcases p with ⟨_,_,rfl⟩
  exact ⟨rfl,fun _ _ => rfl,fun _ => HEq.rfl,fun _ _ => HEq.rfl⟩

theorem agree {u v : Old (n+1) X I a} (h : u.bottom = v.bottom)
    (s : ∀ i j, u.same i j = v.same i j)
    (f : ∀ i, HEq (u.chk i) (v.chk i)) (g : ∀ i j, HEq (u.cmp i j) (v.cmp i j)) :
    u = v := by
  have hs : u.same = v.same := funext fun i => funext (s i)
  have hf : u.chk = v.chk := funext fun i => eq_of_heq (f i)
  have hg : u.cmp = v.cmp := funext fun i => funext fun j => eq_of_heq (g i j)
  change Layer Nulls (Old n) X I a at u v
  cases u; cases v
  cases h; cases hs; cases hf; cases hg; rfl

theorem selectRight (p : Positions Y b Z c) (e : Old n X I a) (h : Old n Y J b) :
    (p.keep X a).read pickNulls (extend addNulls n e h) =
      extend addNulls n e (p.read pickNulls h) := by
  cases n with
  | zero =>
    rw [lowZero,lowZero]
    exact congrArg nulls (mixed (signs e.val) (signs h.val) p.pts)
  | succ n =>
    have l := fields (p.keep X a) (extend addNulls (n+1) e h)
    have r := fields p h
    apply agree
    · rw [l.1]
      change _ = addNulls e.bottom (p.read pickNulls h).bottom
      rw [r.1]
      exact congrArg nulls (mixed (signs e.bottom.val) (signs h.bottom.val) p.pts)
    · intro i j
      rw [l.2.1]
      cases i <;> cases j <;> first | rfl | exact (r.2.1 _ _).symm
    · intro i
      apply HEq.trans (l.2.2.1 i)
      cases i <;> first | rfl | exact (r.2.2.1 _).symm
    · intro i j
      apply HEq.trans (l.2.2.2 i j)
      rcases p with ⟨_,_,rfl⟩
      cases i <;> cases j <;> rfl

theorem through (p : Positions Y b Z c)
    (q : Positions (X ⊕ Z) (Sum.elim a c) W m)
    (e : Old n X I a) (h : Old n Y J b) :
    q.read pickNulls (extend addNulls n e (p.read pickNulls h)) =
      ((p.keep X a).comp q).read pickNulls (extend addNulls n e h) := by
  rw [← selectRight,readTwice]

#print axioms readTwice
#print axioms selectRight
#print axioms through
end BM4Lower
