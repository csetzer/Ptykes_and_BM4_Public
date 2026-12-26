import PtyxReindex

/- Codex, with access from an OpenAI grant.
   Paper II, Section 7. The non-strict comparison of names
   at a fixed arity reads the cell on identical arguments.
   Only linearity is needed, not well-order preservation. -/
namespace PtyxTwo.Reindex
open OrderedPlaces (Order)
open StructuredPlaces (Listing)
variable {I J E X S : Type} {G : Generator E}

def indices : Order Nat where
  sign := compare
  eq _ _ := Nat.compare_eq_eq
  rev a b := (Nat.compare_swap a b).symm
  trans _ _ _ h k := Nat.compare_eq_lt.mpr
    (Nat.lt_trans (Nat.compare_eq_lt.mp h) (Nat.compare_eq_lt.mp k))

theorem initial (n : Nat) : NormalizedCross.increasing indices.sign (Fin.val (n:=n)) :=
  fun _ _ h => Nat.compare_eq_lt.mpr h

/-- A common ambient order handles all arities, including
    zero. Each side takes its initial tuple. -/
def rectangle (n m : Nat) : Rect n m :=
  ⟨fun i j => compare i.val j.val, Nat, indices, Fin.val, Fin.val,
    initial n, initial m, rfl⟩

-- At equal arity every common increasing tuple yields
-- this same rectangle. No assumption on the cell is used.
theorem diagonal {n : Nat} (o : Order X) (u : Fin n → X)
    (inc : NormalizedCross.increasing o.sign u) :
    rectangle n n = (⟨fun i j => o.sign (u i) (u j),
      X,o,u,u,inc,inc,rfl⟩ : Rect n n) :=
  Subtype.ext (funext fun i => funext fun j =>
    NormalizedCross.internal o.sign u o.self o.rev inc i j)

def cellTie (_ : Nat) (c : Cell) : Bool :=
  decide (c.run (rectangle c.left c.right) ≠ .gt)

theorem identical {n : Nat} (run : Rect n n → Ordering)
    (o : Order X) (u : Fin n → X)
    (inc : NormalizedCross.increasing o.sign u) :
    cellTie n ⟨n,n,run⟩ =
      decide (run ⟨fun i j => o.sign (u i) (u j),X,o,u,u,inc,inc,rfl⟩ ≠ .gt) := by
  unfold cellTie
  rw [diagonal o u inc]

def atIndices (G : Generator E) (a : E) : Term G indices :=
  ⟨a, Fin.val, initial _⟩

def nameOrder (h : Linear (G.eval indices)) : Order E where
  sign a b := G.eval indices (atIndices G a) (atIndices G b)
  eq _ _ := (h.eq _ _).trans
    ⟨congrArg Term.name, congrArg (atIndices G)⟩
  rev _ _ := h.rev _ _
  trans _ _ _ := h.trans _ _ _

theorem cellOrder (h : Linear (G.eval indices)) :
    TieOrder G.fragment cellTie := by
  let p := nameOrder h
  constructor
  · intro a b c _ _
    exact p.chain a b c
  · intro a b _
    exact p.total a b
  · intro a b _ ab ba
    change p.le a b = true at ab
    change p.le b a = true at ba
    apply (p.eq a b).mp
    unfold OrderedPlaces.Order.le at ab ba
    rw [p.rev a b] at ba
    cases e : p.sign a b <;> simp_all

theorem generatorCanonical [DecidableEq E] (h : G.Lawful)
    (l : Listing I) (m : Listing J) {x : I → E} {y : J → E}
    (same : ∀ a, (∃ i, x i = a) ↔ ∃ j, y j = a) :
    sorted (byArity G.fragment cellTie) l x =
    sorted (byArity G.fragment cellTie) m y :=
  byArityCanonical (cellOrder (h Nat indices)) l m same

variable [DecidableEq E] {Q : Rules S Cell}

theorem generatedOrder (h : FiniteLaws Q indices G.fragment) :
    Linear ((generated Q G).eval indices) := by
  have r := linear_iff.mpr (finiteLaws h)
  constructor
  · intro x y
    rw [readSign,r.eq]
    exact (Function.LeftInverse.injective write_read).eq_iff
  · intro x y
    rw [readSign,readSign,r.rev]
  · intro x y z
    rw [readSign,readSign,readSign]
    exact r.trans _ _ _

def outputEq (h : FiniteLaws Q indices G.fragment) :
    DecidableEq (Output Q G.fragment) :=
  pointEq (nameOrder (generatedOrder h))

theorem outputCanonical (h : FiniteLaws Q indices G.fragment)
    (l : Listing I) (m : Listing J)
    {x : I → Output Q G.fragment} {y : J → Output Q G.fragment}
    (same : ∀ a, (∃ i, x i = a) ↔ ∃ j, y j = a) :
    letI := outputEq h
    sorted (byArity (generated Q G).fragment cellTie) l x =
    sorted (byArity (generated Q G).fragment cellTie) m y := by
  letI := outputEq h
  exact byArityCanonical (cellOrder (generatedOrder h)) l m same

omit [DecidableEq E] in
theorem restrictLaws {C F : Type} {R : Rules S C}
    {o : Order X} {D : Fragment E C} {D' : Fragment F C}
    (g : Renaming D D') (k : FiniteLaws R o D') :
    FiniteLaws R o D := by
  intro n m p f v inj
  have e := k n m p f (g.map ∘ v) (g.inj.comp inj)
  rw [g.restrict_eq] at e
  exact e

/-- Embed a smaller list of derived names and compare it
    with any larger support in the new environment. -/
theorem outputSublist {F : Type} [DecidableEq F] {H : Generator F}
    (g : Renaming G.fragment H.fragment)
    (k : FiniteLaws Q indices H.fragment)
    (l : Listing I) (m : Listing J)
    {x : I → Output Q G.fragment} {y : J → Output Q H.fragment}
    (sub : ∀ i, ∃ j, y j = Output.move g (x i)) :
    letI := outputEq (restrictLaws g k)
    letI := outputEq k
    ((sorted (byArity (generated Q G).fragment cellTie) l x).map
      (Output.move g)).Sublist
      (sorted (byArity (generated Q H).fragment cellTie) m y) := by
  letI := outputEq (restrictLaws g k)
  letI := outputEq k
  have e := natural (reindex Q g) cellTie l x
  refine e.symm ▸ ?_
  rw [byArityFilter (cellOrder (generatedOrder k)) l m (x:=(reindex Q g).map ∘ x) (y:=y) sub]
  exact List.filter_sublist

#print axioms restrictLaws
#print axioms outputSublist
#print axioms diagonal
#print axioms identical
#print axioms cellOrder
#print axioms generatorCanonical
#print axioms outputEq
#print axioms outputCanonical
end PtyxTwo.Reindex
