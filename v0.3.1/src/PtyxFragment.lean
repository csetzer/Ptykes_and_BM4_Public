import OrderedPlaces

/- A table entry C may contain the whole lower table. This
   proof does not inspect or compare two such entries.
   Keep equality of names distinct from equality of tables. -/
namespace PtyxTwo
variable {I J E E' C : Type}

structure Fragment (J C : Type) where
  ar : J → Nat
  table : J → J → C

def restrict (D : Fragment E C) (d : J → E) : Fragment J C :=
  ⟨D.ar ∘ d, fun i j => D.table (d i) (d j)⟩

structure Diagram (J C : Type) extends Fragment J C where
  same : J → J → Bool

def induce [DecidableEq E] (D : Fragment E C) (d : J → E) : Diagram J C :=
  ⟨restrict D d, fun i j => decide (d i = d j)⟩

def pull (K : Diagram J C) (r : I → J) : Diagram I C :=
  ⟨restrict K.toFragment r, fun i j => K.same (r i) (r j)⟩

theorem pull_induce [DecidableEq E] (D : Fragment E C) (d : J → E) (r : I → J) :
    pull (induce D d) r = induce D (d ∘ r) := rfl

-- One distinct name per class in the symbol.
def discrete [DecidableEq J] (F : Fragment J C) : Diagram J C :=
  ⟨F, fun i j => decide (i = j)⟩

theorem match_iff [DecidableEq E] [DecidableEq J]
    (D : Fragment E C) (v : J → E) (F : Fragment J C) :
    induce D v = discrete F ↔ Function.Injective v ∧ restrict D v = F := by
  constructor
  · intro h
    refine ⟨?_,congrArg Diagram.toFragment h⟩
    intro i j e
    have k := congrArg (fun K => K.same i j) h
    exact (decide_eq_decide.mp k).mp e
  · rintro ⟨inj,rfl⟩
    exact congrArg (Diagram.mk (restrict D v))
      (funext fun i => funext fun j => decide_eq_decide.mpr inj.eq_iff)

variable {l : StructuredPlaces.Listing I} {m : StructuredPlaces.Listing J}

def restore (a : StructuredPlaces.Shape l) (F : Fragment (Fin a.size) C) :=
  pull (discrete F) a.slot

theorem restore_eq [DecidableEq E] (D : Fragment E C) (z : StructuredPlaces.Record l E) :
    restore z.shape (restrict D z.name) = induce D (StructuredPlaces.read z) := by
  have k := (match_iff D z.name _).mpr ⟨z.inj,rfl⟩
  rw [restore,← k,pull_induce]
  rfl

-- Equality of the whole pulled-back diagram determines
-- the stored table because the class map is onto.
theorem restore_inj (a : StructuredPlaces.Shape l) :
    Function.Injective (restore (C:=C) a) := by
  intro f g h
  have ar : f.ar = g.ar := by
    funext i
    obtain ⟨j,rfl⟩ := StructuredPlaces.coversSlot a i
    exact congrArg (fun k => k.ar j) h
  have tab : f.table = g.table := by
    funext i j
    obtain ⟨x,rfl⟩ := StructuredPlaces.coversSlot a i
    obtain ⟨y,rfl⟩ := StructuredPlaces.coversSlot a j
    exact congrArg (fun k => k.table x y) h
  cases f; cases g
  cases ar; cases tab; rfl

def joint [DecidableEq E] (D : Fragment E C)
    (z : StructuredPlaces.Record l E) (w : StructuredPlaces.Record m E) :=
  induce D (Sum.elim z.name w.name)

theorem joint_eq [DecidableEq E] (D : Fragment E C)
    (z : StructuredPlaces.Record l E) (w : StructuredPlaces.Record m E) :
    pull (joint D z w) (Sum.map z.shape.slot w.shape.slot) =
    induce D (Sum.elim (StructuredPlaces.read z) (StructuredPlaces.read w)) := by
  rw [joint,pull_induce]
  apply congrArg (induce D)
  funext i
  cases i <;> rfl

structure Renaming (D : Fragment E C) (D' : Fragment E' C) where
  map : E → E'
  inj : Function.Injective map
  keep : restrict D' map = D

variable {D : Fragment E C} {D' : Fragment E' C}

theorem Renaming.restrict_eq (g : Renaming D D') (x : I → E) :
    restrict D' (g.map ∘ x) = restrict D x :=
  congrArg (fun B => restrict B x) g.keep

theorem Renaming.induce_eq [DecidableEq E] [DecidableEq E']
    (g : Renaming D D') (x : I → E) :
    induce D' (g.map ∘ x) = induce D x := by
  simp only [induce,g.restrict_eq,Function.comp_apply]
  exact congrArg (Diagram.mk (restrict D x))
    (funext fun i => funext fun j => decide_eq_decide.mpr g.inj.eq_iff)

#print axioms match_iff
#print axioms restore_eq
#print axioms restore_inj
#print axioms joint_eq
#print axioms Renaming.induce_eq
end PtyxTwo
