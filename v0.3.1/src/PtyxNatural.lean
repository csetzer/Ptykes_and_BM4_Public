import PtyxComparison

/- A change of ambient inputs may introduce new points,
   new generators and new overlaps elsewhere. It leaves a
   placed record's internal tables and its normalized
   symbol exactly unchanged. -/
namespace PtyxTwo
open OrderedPlaces (Order)
variable {S C X Y E E' : Type} {Q : Rules S C} {o : Order X} {p : Order Y}
  {D : Fragment E C} {D' : Fragment E' C}

structure Embedding (o : Order X) (p : Order Y) where
  map : X → Y
  keep : ∀ x y, p.sign (map x) (map y) = o.sign x y

variable (f : Embedding o p) (g : Renaming D D')

theorem Embedding.inj (f : Embedding o p) : Function.Injective f.map := by
  intro i j h
  exact (o.eq _ _).mp ((f.keep i j).symm.trans ((p.eq _ _).mpr h))

def move (z : App Q o D) : App Q p D' :=
  ⟨z.sym,f.map ∘ z.u,g.map ∘ z.v,
   fun i j h => (f.keep _ _).trans (z.inc i j h),
   fun {_ _} e => z.inj (g.inj e), (g.restrict_eq z.v).trans z.fits⟩

theorem fixed (z : App Q o D) : (move f g z).sym = z.sym := rfl

variable [DecidableEq E] [DecidableEq E']

def rename (z : Raw Q o D) : Raw Q p D' :=
  ⟨z.tag, f.map ∘ z.pts, g.map ∘ z.ids,
    (congrArg Fragment.ar (g.restrict_eq z.ids)).trans z.arity, by
      have e : matrix p (f.map ∘ z.pts) = matrix o z.pts :=
        funext fun _ => funext fun _ => f.keep _ _
      rw [e,g.induce_eq]
      exact z.accepts⟩

theorem expand_move (z : App Q o D) :
    expand (move f g z) = rename f g (expand z) := rfl

theorem renameSign (x y : Raw Q o D) :
    rawSign (rename f g x) (rename f g y) = rawSign x y := by
  have points : Sum.elim (f.map ∘ x.pts) (f.map ∘ y.pts) =
      f.map ∘ Sum.elim x.pts y.pts := by funext i; cases i <;> rfl
  have names : Sum.elim (g.map ∘ x.ids) (g.map ∘ y.ids) =
      g.map ∘ Sum.elim x.ids y.ids := by funext i; cases i <;> rfl
  have e : matrix p (f.map ∘ Sum.elim x.pts y.pts) = matrix o (Sum.elim x.pts y.pts) :=
    funext fun _ => funext fun _ => f.keep _ _
  simp only [rawSign,rename,points,names,g.induce_eq,e]

theorem moveSign (x y : App Q o D) :
    sign (move f g x) (move f g y) = sign x y := by
  rw [expandSign,expand_move,expand_move,renameSign,expandSign]

theorem natural [DecidableEq X] [DecidableEq Y] (z : Raw Q o D) :
    normalize (rename f g z) = move f g (normalize z) := by
  apply injective
  rw [expand_normalize,expand_move,expand_normalize]

-- A normalized name of P(D) is a symbol together with a
-- matching tuple in D. Its comparison table is unchanged
-- on *every* rectangle under the generator renaming.
def Output.move (x : Output Q D) : Output Q D' :=
  ⟨x.sym,g.map ∘ x.v, fun {_ _} e => x.inj (g.inj e),
    (g.restrict_eq x.v).trans x.fits⟩

theorem Output.keep (x y : Output Q D) :
    (x.move g).cmp (y.move g) = x.cmp y := by
  have names : Sum.elim (g.map ∘ x.v) (g.map ∘ y.v) =
      g.map ∘ Sum.elim x.v y.v := by funext i; cases i <;> rfl
  funext R
  unfold Output.cmp
  simp only [Output.move,names,g.induce_eq]

omit [DecidableEq E] [DecidableEq E'] in
theorem Output.move_inj : Function.Injective (Output.move (Q:=Q) g) := by
  rintro ⟨s,x,i,a⟩ ⟨t,y,j,b⟩ h
  have e : s = t := congrArg Output.sym h
  subst t
  have k : g.map ∘ x = g.map ∘ y := eq_of_heq (Output.mk.inj h).2
  have u : x = y := funext fun m => g.inj (congrFun k m)
  subst y
  rfl

#print axioms Output.move_inj
#print axioms expand_move
#print axioms moveSign
#print axioms natural
#print axioms Output.keep
end PtyxTwo
