import PtyxNormalize

/- The comparison table has only a rectangle of point
   signs and a joint symbol fragment. The two original tags
   select the structured table. No call to Raw or expand is
   made by this algorithm. -/
namespace PtyxTwo
open OrderedPlaces (Order)
variable {S C E X : Type} {Q : Rules S C} {o : Order X} {D : Fragment E C}

/-- The table extends to arbitrary diagrams. Only actual
    joint placements are used in any order assertion. -/
def table (s t : Symbol Q)
    (R : NormalizedCross.Cross s.points.size t.points.size)
    (K : Diagram (Fin s.names.size ⊕ Fin t.names.size) C) : Ordering :=
  Q.cmp s.tag t.tag (OrderedPlaces.full s.points t.points R)
    (pull K (Sum.map s.names.slot t.names.slot))

variable [DecidableEq E]

def rawSign (x y : Raw Q o D) :=
  Q.cmp x.tag y.tag (matrix o (Sum.elim x.pts y.pts))
    (induce D (Sum.elim x.ids y.ids))

def sign (x y : App Q o D) :=
  table x.sym y.sym (OrderedPlaces.rectangle x.points y.points) (joint D x.names y.names)

theorem sides (x y : App Q o D) :
    pull (joint D x.names y.names) Sum.inl = discrete x.sym.phi ∧
    pull (joint D x.names y.names) Sum.inr = discrete y.sym.phi := by
  constructor
  · exact (match_iff D x.v x.sym.phi).mpr ⟨x.inj,x.fits⟩
  · exact (match_iff D y.v y.sym.phi).mpr ⟨y.inj,y.fits⟩

theorem expandSign (x y : App Q o D) :
    sign x y = rawSign (expand x) (expand y) :=
  congr (congrArg (Q.cmp x.sym.tag y.sym.tag)
    (OrderedPlaces.jointSign x.points y.points)) (joint_eq D x.names y.names)

-- Generated symbols of P(D), with no point input yet.
structure Output (Q : Rules S C) (D : Fragment E C) where
  sym : Symbol Q
  v : Fin sym.names.size → E
  inj : Function.Injective v
  fits : restrict D v = sym.phi

def Output.fill (x : Output Q D) (u : Fin x.sym.points.size → X)
    (h : NormalizedCross.increasing o.sign u) : App Q o D :=
  ⟨x.sym,u,x.v,h,x.inj,x.fits⟩

def App.output (x : App Q o D) : Output Q D :=
  ⟨x.sym,x.v,x.inj,x.fits⟩

def Output.cmp (a b : Output Q D) :
    NormalizedCross.Cross a.sym.points.size b.sym.points.size → Ordering :=
  fun r => table a.sym b.sym r (induce D (Sum.elim a.v b.v))

omit [DecidableEq E] in
theorem fill_output (x : App Q o D) : x.output.fill x.u x.inc = x := rfl

theorem applied (x y : App Q o D) :
    x.output.cmp y.output (fun i j => o.sign (x.u i) (y.u j)) =
    rawSign (expand x) (expand y) := expandSign x y

theorem pointSupport (x : App Q o D) (a : X) :
    (∃ i, x.u i = a) ↔ ∃ k, (expand x).pts k = a :=
  OrderedPlaces.support x.points a

theorem nameSupport (x : App Q o D) (a : E) :
    (∃ i, x.v i = a) ↔ ∃ k, (expand x).ids k = a :=
  StructuredPlaces.exactSupport x.names a

theorem guards (x : App Q o D) (B : E → Prop) :
    (∀ i, B ((expand x).ids i)) ↔ ∀ j, B (x.v j) :=
  StructuredPlaces.allSlots x.names B

variable [DecidableEq X]

theorem normalizeSign (x y : Raw Q o D) :
    sign (normalize x) (normalize y) = rawSign x y := by
  rw [expandSign,expand_normalize,expand_normalize]

structure Linear {A : Type} (c : A → A → Ordering) : Prop where
  eq : ∀ x y, c x y = .eq ↔ x = y
  rev : ∀ x y, c y x = (c x y).swap
  trans : ∀ x y z, c x y = .lt → c y z = .lt → c x z = .lt

theorem orderLaw (L : Linear (rawSign (Q:=Q) (o:=o) (D:=D))) :
    Linear (sign (Q:=Q) (o:=o) (D:=D)) := by
  constructor
  · intro x y
    rw [expandSign,L.eq]
    exact injective.eq_iff
  · intro x y
    rw [expandSign,expandSign,L.rev]
  · intro x y z
    rw [expandSign,expandSign,expandSign]
    exact L.trans _ _ _

def WF {A : Type} (c : A → A → Ordering) := WellFounded (fun x y => c x y = .lt)

theorem pullWF {A B : Type} {r : A → A → Ordering} {s : B → B → Ordering}
    (f : A → B) (h : ∀ x y, r x y = s (f x) (f y)) (w : WF s) : WF r := by
  rw [show r = fun x y => s (f x) (f y) from funext fun x => funext (h x)]
  exact InvImage.wf f w

/-- Equivalence only. No well-foundedness hypothesis on
    the input or either of the two presentations. -/
theorem wf_iff :
    WF (sign (Q:=Q) (o:=o) (D:=D)) ↔ WF (rawSign (Q:=Q) (o:=o) (D:=D)) :=
  ⟨pullWF normalize (fun x y => (normalizeSign x y).symm), pullWF expand expandSign⟩

#print axioms sides
#print axioms applied
#print axioms nameSupport
#print axioms pointSupport
#print axioms guards
#print axioms normalizeSign
#print axioms orderLaw
#print axioms wf_iff
end PtyxTwo
