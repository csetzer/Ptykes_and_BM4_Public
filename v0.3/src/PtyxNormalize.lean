import PtyxFragment

/- Proposition 2.13. The structured test is run at symbol
   formation. An application of a normalized symbol only
   supplies increasing points and a matching injection.
   Each original symbol s has its own position sets and
   tables, even for identical arities. -/
namespace PtyxTwo
open OrderedPlaces (Order Matrix)
variable {I S C X E : Type}

structure Rules (S C : Type) where
  P : S → Type
  N : S → Type
  pts : ∀ s, StructuredPlaces.Listing (P s)
  ids : ∀ s, StructuredPlaces.Listing (N s)
  ar : ∀ s, N s → Nat
  test : ∀ s, Matrix (P s) → Diagram (N s) C → Bool
  cmp : ∀ s t, Matrix (P s ⊕ P t) → Diagram (N s ⊕ N t) C → Ordering

def matrix (o : Order X) (x : I → X) : Matrix I :=
  fun i j => o.sign (x i) (x j)

structure Raw (Q : Rules S C) (o : Order X) (D : Fragment E C) [DecidableEq E] where
  tag : S
  pts : Q.P tag → X
  ids : Q.N tag → E
  arity : D.ar ∘ ids = Q.ar tag
  accepts : Q.test tag (matrix o pts) (induce D ids) = true

structure Symbol (Q : Rules S C) where
  tag : S
  points : OrderedPlaces.Shape (Q.P tag)
  names : StructuredPlaces.Shape (Q.ids tag)
  phi : Fragment (Fin names.size) C
  arity : phi.ar ∘ names.slot = Q.ar tag
  accepts : Q.test tag (OrderedPlaces.internal points) (restore names phi) = true

structure App (Q : Rules S C) (o : Order X) (D : Fragment E C) where
  sym : Symbol Q
  u : Fin sym.points.size → X
  v : Fin sym.names.size → E
  inc : NormalizedCross.increasing o.sign u
  inj : Function.Injective v
  fits : restrict D v = sym.phi

variable {Q : Rules S C} {o : Order X} {D : Fragment E C}

def App.points (z : App Q o D) : OrderedPlaces.Record (Q.P z.sym.tag) o :=
  ⟨z.sym.points,z.u,z.inc⟩

def App.names (z : App Q o D) : StructuredPlaces.Record (Q.ids z.sym.tag) E :=
  ⟨z.sym.names,z.v,z.inj⟩

theorem App.frag (z : App Q o D) : restrict D z.names.name = z.sym.phi := z.fits

theorem App.ar (z : App Q o D) : D.ar ∘ StructuredPlaces.read z.names = Q.ar z.sym.tag :=
  (congrArg (fun F => F.ar ∘ z.sym.names.slot) z.fits).trans z.sym.arity

section
variable [DecidableEq E]

theorem App.check (z : App Q o D) :
    Q.test z.sym.tag (matrix o (OrderedPlaces.read z.points))
      (induce D (StructuredPlaces.read z.names)) = true := by
  unfold matrix
  rw [← OrderedPlaces.internalSign,← restore_eq,z.frag]
  exact z.sym.accepts

def expand (z : App Q o D) : Raw Q o D :=
  ⟨z.sym.tag,OrderedPlaces.read z.points,StructuredPlaces.read z.names,z.ar,z.check⟩

def pack (s : S) (x : OrderedPlaces.Record (Q.P s) o)
    (d : StructuredPlaces.Record (Q.ids s) E)
    (a : D.ar ∘ StructuredPlaces.read d = Q.ar s)
    (t : Q.test s (matrix o (OrderedPlaces.read x))
      (induce D (StructuredPlaces.read d)) = true) : App Q o D :=
  ⟨⟨s,x.shape,d.shape,restrict D d.name,a,by
      rw [OrderedPlaces.internalSign,restore_eq]
      exact t⟩,x.point,d.name,x.inc,d.inj,rfl⟩

theorem pack_expand (z : App Q o D) :
    pack (Q:=Q) (D:=D) z.sym.tag z.points z.names z.ar z.check = z := by
  obtain ⟨⟨s,x,d,F,h,k⟩,u,v,inc,inj,eq⟩ := z
  change Fin x.size → X at u
  change Fin d.size → E at v
  change restrict D v = F at eq
  subst F
  rfl

variable [DecidableEq X]

def normalize (z : Raw Q o D) : App Q o D :=
  pack (Q:=Q) (D:=D) z.tag
    (OrderedPlaces.normalize o (Q.pts z.tag) z.pts)
    (StructuredPlaces.normalize (Q.ids z.tag) z.ids)
    (by rw [StructuredPlaces.read_normalize]; exact z.arity)
    (by rw [StructuredPlaces.read_normalize,OrderedPlaces.read_normalize]; exact z.accepts)

theorem expand_normalize (z : Raw Q o D) : expand (normalize z) = z := by
  obtain ⟨s,x,d,a,t⟩ := z
  change Raw.mk s
    (OrderedPlaces.read (OrderedPlaces.normalize o (Q.pts s) x))
    (StructuredPlaces.read (StructuredPlaces.normalize (Q.ids s) d)) _ _ = _
  simp only [OrderedPlaces.read_normalize,StructuredPlaces.read_normalize]

theorem normalize_expand (z : App Q o D) : normalize (expand z) = z := by
  unfold normalize
  change pack z.sym.tag
    (OrderedPlaces.normalize o (Q.pts z.sym.tag) (OrderedPlaces.read z.points))
    (StructuredPlaces.normalize (Q.ids z.sym.tag) (StructuredPlaces.read z.names)) _ _ = z
  simp only [OrderedPlaces.normalize_read,StructuredPlaces.normalize_read]
  exact pack_expand z

theorem injective : Function.Injective (expand (Q:=Q) (o:=o) (D:=D)) := by
  intro z w e
  rw [← normalize_expand z,← normalize_expand w,e]

end

#print axioms App.check
#print axioms normalize
#print axioms expand_normalize
#print axioms normalize_expand
end PtyxTwo
