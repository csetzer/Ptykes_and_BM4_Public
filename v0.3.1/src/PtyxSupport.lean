import PtyxGenerators

/- A finite family shares a single support. In particular
   a transitivity check can use the same names in all
   three comparisons. -/
namespace PtyxTwo
open OrderedPlaces (Order)
open StructuredPlaces (Listing)
variable {I S C E X : Type} {Q : Rules S C} {o : Order X} {D : Fragment E C}

def finite (n : Nat) : Listing (Fin n) :=
  ⟨List.finRange n,fun _ => List.mem_finRange _⟩

def smallOrder (o : Order X) {n : Nat} (v : Fin n → X) (h : Function.Injective v) :
    Order (Fin n) :=
  ⟨fun i j => o.sign (v i) (v j), fun _ _ => (o.eq _ _).trans h.eq_iff,
    fun _ _ => o.rev _ _,fun _ _ _ => o.trans _ _ _⟩

/-- Every numbered place is used. No assumption that
    different applications have disjoint supports. -/
structure Support (z : I → App Q o D) where
  n : Nat
  m : Nat
  small : Order (Fin n)
  f : Embedding small o
  v : Fin m → E
  inj : Function.Injective v
  localApp : I → App Q small (restrict D v)
  recover : ∀ i, move f ⟨v,inj,rfl⟩ (localApp i) = z i
  usesPoint : ∀ k, ∃ i j, (z i).u j = f.map k
  usesName : ∀ k, ∃ i j, (z i).v j = v k

variable [DecidableEq E]

def support (l : Listing I) (z : I → App Q o D) : Support z := by
  letI := pointEq o
  let x := OrderedPlaces.normalize o
    (StructuredPlaces.rows l (fun i => finite (z i).sym.points.size))
    (fun a => (z a.1).u a.2)
  let d := StructuredPlaces.normalize
    (StructuredPlaces.rows l (fun i => finite (z i).sym.names.size))
    (fun a => (z a.1).v a.2)
  let u := fun i j => x.shape.slot ⟨i,j⟩
  let v := fun i j => d.shape.slot ⟨i,j⟩
  have ux (i) : x.point ∘ u i = (z i).u := by
    funext j
    exact congrFun (OrderedPlaces.read_normalize o
      (StructuredPlaces.rows l (fun k => finite (z k).sym.points.size))
      (fun a => (z a.1).u a.2)) ⟨i,j⟩
  have vd (i) : d.name ∘ v i = (z i).v := by
    funext j
    exact congrFun (StructuredPlaces.read_normalize
      (StructuredPlaces.rows l (fun k => finite (z k).sym.names.size))
      (fun a => (z a.1).v a.2)) ⟨i,j⟩
  let p := smallOrder o x.point (OrderedPlaces.pointInj x)
  have inc (i) : NormalizedCross.increasing p.sign (u i) := by
    change NormalizedCross.increasing o.sign (x.point ∘ u i)
    rw [ux]; exact (z i).inc
  have inj (i) : Function.Injective (v i) := by
    intro j k e
    apply (z i).inj
    rw [← vd]
    exact congrArg d.name e
  have fits (i) : restrict (restrict D d.name) (v i) = (z i).sym.phi := by
    change restrict D (d.name ∘ v i) = _
    rw [vd]; exact (z i).fits
  refine ⟨_,_,p,⟨x.point,fun _ _ => rfl⟩,d.name,d.inj,
    fun i => ⟨(z i).sym,u i,v i,inc i,inj i,fits i⟩,?_,?_,?_⟩
  · intro i
    change App.mk (z i).sym (x.point ∘ u i) (d.name ∘ v i) _ _ _ = _
    simp only [ux,vd]
  · intro k
    obtain ⟨⟨i,j⟩,e⟩ := x.shape.onto k
    exact ⟨i,j,(congrFun (ux i) j).symm.trans (congrArg x.point e)⟩
  · intro k
    obtain ⟨⟨i,j⟩,e⟩ := StructuredPlaces.coversSlot d.shape k
    exact ⟨i,j,(congrFun (vd i) j).symm.trans (congrArg d.name e)⟩

variable {z : I → App Q o D}

theorem Support.signs (s : Support z) (i j : I) :
    sign (s.localApp i) (s.localApp j) = sign (z i) (z j) := by
  have h := moveSign s.f ⟨s.v,s.inj,rfl⟩ (s.localApp i) (s.localApp j)
  rw [s.recover,s.recover] at h
  exact h.symm

omit [DecidableEq E] in
theorem Support.reflect (s : Support z) (i j : I) :
    s.localApp i = s.localApp j → z i = z j := by
  intro e
  exact (s.recover i).symm.trans ((congrArg (move s.f ⟨s.v,s.inj,rfl⟩) e).trans
    (s.recover j))

/-- For a fixed ambient input, require the laws only on
    finite restrictions. No well-ordering assertion. -/
def FiniteLaws (Q : Rules S C) (o : Order X) (D : Fragment E C) :=
  ∀ (n m : Nat) (p : Order (Fin n)) (_ : Embedding p o)
    (v : Fin m → E), Function.Injective v →
      Linear (sign (Q:=Q) (o:=p) (D:=restrict D v))

def triple {A : Type} (x y z : A) : Fin 3 → A
  | 0 => x
  | 1 => y
  | _ => z

theorem finiteLaws (h : FiniteLaws Q o D) :
    Linear (sign (Q:=Q) (o:=o) (D:=D)) := by
  constructor
  · intro x y
    constructor
    · intro e
      let s := support (finite 3) (triple x y y)
      have l := h _ _ _ s.f s.v s.inj
      exact s.reflect 0 1 ((l.eq _ _).mp ((s.signs 0 1).trans e))
    · rintro rfl
      let s := support (finite 3) (triple x x x)
      have l := h _ _ _ s.f s.v s.inj
      exact (s.signs 0 0).symm.trans ((l.eq _ _).mpr rfl)
  · intro x y
    let s := support (finite 3) (triple x y y)
    have l := h _ _ _ s.f s.v s.inj
    exact (s.signs 1 0).symm.trans ((l.rev _ _).trans (congrArg Ordering.swap (s.signs 0 1)))
  · intro x y w xy yw
    let s := support (finite 3) (triple x y w)
    have l := h _ _ _ s.f s.v s.inj
    exact (s.signs 0 2).symm.trans
      (l.trans _ _ _ ((s.signs 0 1).trans xy) ((s.signs 1 2).trans yw))

omit [DecidableEq E] in
theorem move_inj {Y F : Type} {p : Order Y} {D' : Fragment F C}
    (f : Embedding o p) (g : Renaming D D') :
    Function.Injective (move (Q:=Q) f g) := by
  rintro ⟨s,u,v,a,b,c⟩ ⟨t,w,x,d,e,k⟩ h
  have j : s = t := congrArg App.sym h
  subst t
  have m : f.map ∘ u = f.map ∘ w := eq_of_heq (App.mk.inj h).2.1
  have n : g.map ∘ v = g.map ∘ x := eq_of_heq (App.mk.inj h).2.2
  have l : u = w := funext fun i => f.inj (congrFun m i)
  have r : v = x := funext fun i => g.inj (congrFun n i)
  subst w
  subst x
  rfl

theorem finite_iff :
    Linear (sign (Q:=Q) (o:=o) (D:=D)) ↔ FiniteLaws Q o D := by
  refine ⟨?_,finiteLaws⟩
  intro h n m p f v inj
  let g : Renaming (restrict D v) D := ⟨v,inj,rfl⟩
  constructor
  · intro x y
    rw [← moveSign f g,h.eq]
    exact (move_inj f g).eq_iff
  · intro x y
    rw [← moveSign f g,← moveSign f g,h.rev]
  · intro x y w
    rw [← moveSign f g,← moveSign f g,← moveSign f g]
    exact h.trans _ _ _

theorem linear_iff :
    Linear (rawSign (Q:=Q) (o:=o) (D:=D)) ↔ Linear (sign (Q:=Q) (o:=o) (D:=D)) := by
  letI := pointEq o
  refine ⟨orderLaw,?_⟩
  intro h
  constructor
  · intro x y
    rw [← normalizeSign,h.eq]
    exact (Function.LeftInverse.injective expand_normalize).eq_iff
  · intro x y
    rw [← normalizeSign,← normalizeSign,h.rev]
  · intro x y w
    rw [← normalizeSign,← normalizeSign,← normalizeSign]
    exact h.trans _ _ _

theorem structured_finite_iff :
    Linear (rawSign (Q:=Q) (o:=o) (D:=D)) ↔
    ∀ (n m : Nat) (p : Order (Fin n)) (_ : Embedding p o)
      (v : Fin m → E), Function.Injective v →
        Linear (rawSign (Q:=Q) (o:=p) (D:=restrict D v)) := by
  rw [linear_iff,finite_iff]
  exact ⟨fun h n m p f v i => linear_iff.mpr (h n m p f v i),
    fun h n m p f v i => linear_iff.mp (h n m p f v i)⟩

#print axioms structured_finite_iff
#print axioms finite_iff
#print axioms finiteLaws
#print axioms support
#print axioms Support.signs
#print axioms Support.reflect
end PtyxTwo
