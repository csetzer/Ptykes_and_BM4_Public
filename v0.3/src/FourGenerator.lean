import PtyxGenerators

/- Type four at the empty point input. A normalized
   generator name has a point tuple there exactly when
   it has arity zero. Only one rectangle is realizable
   at arities (0,0), so a restriction to such names is
   completely determined by their signs. This concerns
   the point arguments of names in a lower generator.
   An upper symbol may still use many generator names.
   No bound on that number is assumed or proved. -/
namespace BM4Four
open PtyxTwo
open OrderedPlaces (Order)
variable {E F J : Type} {G : Generator E} {H : Generator F}

def emptyOrder : Order Empty where
  sign x := nomatch x
  eq x := nomatch x
  rev x := nomatch x
  trans x := nomatch x

abbrev Null (G : Generator E) := {d : E // G.ar d = 0}

def asTerm (x : Null G) : Term G emptyOrder where
  name := x.val
  u i := Fin.elim0 (x.property ▸ i)
  inc i := Fin.elim0 (x.property ▸ i)

def asNull (t : Term G emptyOrder) : Null G :=
  ⟨t.name,Nat.eq_zero_of_not_pos (fun h => nomatch t.u ⟨0,h⟩)⟩

theorem asNull_asTerm (x : Null G) : asNull (asTerm x) = x := rfl

theorem asTerm_asNull (t : Term G emptyOrder) : asTerm (asNull t) = t := by
  cases t with
  | mk d u h =>
    have e : (asTerm (asNull (⟨d,u,h⟩ : Term G emptyOrder))).u = u := by
      funext i
      exact nomatch u i
    exact congrArg (fun p : Fin (G.ar d) → Empty =>
      (⟨d,p,fun i => nomatch p i⟩ : Term G emptyOrder)) e

def nullOrder (G : Generator E) (l : G.Lawful) : Order (Null G) where
  sign x y := G.eval emptyOrder (asTerm x) (asTerm y)
  eq x y := ((l Empty emptyOrder).eq (asTerm x) (asTerm y)).trans
    ((Function.LeftInverse.injective asNull_asTerm).eq_iff)
  rev x y := (l Empty emptyOrder).rev (asTerm x) (asTerm y)
  trans x y z := (l Empty emptyOrder).trans (asTerm x) (asTerm y) (asTerm z)

def zeroRect : Rect 0 0 :=
  ⟨fun i => Fin.elim0 i, Empty,emptyOrder,Fin.elim0,Fin.elim0,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,by funext i; exact Fin.elim0 i⟩

def zeroSign : Cell → Ordering
  | ⟨0,0,k⟩ => k zeroRect
  | _ => .eq

private theorem readCell {n m : Nat} (a : n = 0) (b : m = 0)
    (k : Rect n m → Ordering) (r : Rect n m) :
    zeroSign ⟨n,m,k⟩ = k r := by
  subst n m
  have e : zeroRect = r := Subtype.ext (funext fun i => Fin.elim0 i)
  exact congrArg k e

theorem readNull (l : G.Lawful) (x y : Null G) :
    zeroSign (G.fragment.table x.val y.val) = (nullOrder G l).sign x y :=
  readCell x.property y.property _ _

theorem nullWF (d : G.Dilator) : WF (nullOrder G d.1).sign :=
  pullWF asTerm (fun _ _ => rfl) (d.2 Empty emptyOrder ⟨fun x => nomatch x⟩)

theorem nullWF_iff (l : G.Lawful) :
    WF (nullOrder G l).sign ↔ WF (G.eval emptyOrder) := by
  constructor
  · intro w
    apply pullWF asNull _ w
    intro x y
    change G.eval emptyOrder x y =
      G.eval emptyOrder (asTerm (asNull x)) (asTerm (asNull y))
    rw [asTerm_asNull,asTerm_asNull]
  · exact pullWF asTerm (fun _ _ => rfl)

def nullCell (s : Ordering) : Cell := ⟨0,0,fun _ => s⟩

private theorem reduceCell {n m : Nat} (a : n = 0) (b : m = 0)
    (k : Rect n m → Ordering) :
    Cell.mk n m k = nullCell (zeroSign ⟨n,m,k⟩) := by
  subst n m
  apply congrArg (Cell.mk 0 0)
  funext r
  exact (readCell rfl rfl k r).symm

theorem nullTable (l : G.Lawful) (x y : Null G) :
    G.fragment.table x.val y.val = nullCell ((nullOrder G l).sign x y) := by
  rw [← readNull]
  exact reduceCell x.property y.property _

theorem nullFragment (l : G.Lawful) (x : J → Null G) :
    restrict G.fragment (fun i => (x i).val) =
      ⟨fun _ => 0,fun i j => nullCell ((nullOrder G l).sign (x i) (x j))⟩ := by
  unfold restrict
  exact congr (congrArg Fragment.mk (funext fun i => (x i).property))
    (funext fun i => funext fun j => nullTable l (x i) (x j))

theorem nullFragmentIff (l : G.Lawful) (k : H.Lawful)
    (x : J → Null G) (y : J → Null H) :
    restrict G.fragment (fun i => (x i).val) =
      restrict H.fragment (fun i => (y i).val) ↔
    ∀ i j, (nullOrder G l).sign (x i) (x j) = (nullOrder H k).sign (y i) (y j) := by
  rw [nullFragment l x,nullFragment k y]
  constructor
  · intro e i j
    exact congrArg (fun m : Fragment J Cell => zeroSign (m.table i j)) e
  · intro h
    exact congrArg (Fragment.mk _) (funext fun i => funext fun j =>
      congrArg nullCell (h i j))

theorem singleton (l : G.Lawful) (k : H.Lawful) (x : Null G) (y : Null H) :
    restrict G.fragment (fun _ : Fin 1 => x.val) =
      restrict H.fragment (fun _ : Fin 1 => y.val) := by
  apply (nullFragmentIff l k (fun _ => x) (fun _ => y)).mpr
  intro i j
  exact ((nullOrder G l).self x).trans ((nullOrder H k).self y).symm

#print axioms nullFragmentIff
#print axioms singleton
#print axioms nullWF_iff
#print axioms asTerm_asNull
#print axioms readNull
#print axioms nullWF
end BM4Four
