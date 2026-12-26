import PtyxNullarySyntax

/- Paper II Section 7.1. Codex developed and checked
   this proof with access provided by an OpenAI grant.
   Compare the uniform nullary syntax for 1 + E(0)
   with the separate closed calculation in PtyxOmega.
   Uniqueness of the latter comparison identifies all
   signs before admission. Every tree passes the guard.
   The two admitted orders have inverse maps.
   This check does not involve positive arities. -/
namespace PtyxTwo.Successor.Closed.Uniform
open BM4Four (emptyOrder)
open Nullary.Syntax.Tree (node)
open Tree

abbrev U := Nullary.Syntax.Tree rules Empty
abbrev A := Nullary.Syntax.Admitted rules emptyOrder

def packTree : Tree → U
  | base => node false Empty.elim Empty.elim
  | next x => node true Empty.elim (fun _ => packTree x)

def unpack : U → Tree
  | node false _ _ => base
  | node true _ k => next (unpack (k ()))

theorem unpackPack (x : Tree) : unpack (packTree x) = x := by
  induction x with
  | base => rfl
  | next x ih => exact congrArg next ih

theorem packUnpack (x : U) : packTree (unpack x) = x := by
  induction x with
  | node s p k ih =>
    have e : p = Empty.elim := funext fun i => nomatch i
    subst p
    cases s with
    | false =>
      have h : k = Empty.elim := funext fun i => nomatch i
      subst k
      rfl
    | true =>
      change node true Empty.elim (fun _ => packTree (unpack (k ()))) = _
      apply congrArg (node (Q:=rules) (X:=Empty) true Empty.elim)
      funext i
      change Unit at i
      cases i
      exact ih ()

def pulled : Signs := fun x y =>
  Nullary.Syntax.cmp emptyOrder (packTree x) (packTree y)

theorem same : pulled = cmp := by
  apply unique
  intro x y
  change step pulled x y = Nullary.Syntax.cmp emptyOrder (packTree x) (packTree y)
  rw [stepEq,← Nullary.Syntax.equation]
  cases x <;> cases y <;> rfl

theorem signs (x y : U) :
    Nullary.Syntax.cmp emptyOrder x y = cmp (unpack x) (unpack y) := by
  rw [← same,pulled,packUnpack,packUnpack]

theorem validPack (x : Tree) : Nullary.Syntax.Valid emptyOrder (packTree x) := by
  induction x with
  | base =>
    rw [packTree]
    unfold Nullary.Syntax.Valid
    exact ⟨(fun i => nomatch i),(fun i => nomatch i),rfl,fun i => nomatch i⟩
  | next x ih =>
    rw [packTree]
    unfold Nullary.Syntax.Valid
    refine ⟨fun _ => ih,fun _ => rfl,rfl,fun _ => ?_⟩
    change pulled x (next x) = .lt
    rw [same,value,Nat.compare_eq_lt]
    exact Nat.lt_succ_self _

theorem valid (x : U) : Nullary.Syntax.Valid emptyOrder x := by
  have h := validPack (unpack x)
  rw [packUnpack] at h
  exact h

def toClosed (x : A) : ClosedTerm :=
  ⟨head cmp (unpack x.val),allAdmitted _⟩

def fromClosed (x : ClosedTerm) : A :=
  ⟨packTree (tree x.val),validPack _⟩

theorem toFrom (x : ClosedTerm) : toClosed (fromClosed x) = x := by
  apply Subtype.ext
  change head cmp (unpack (packTree (tree x.val))) = x.val
  rw [unpackPack,headTree]

theorem fromTo (x : A) : fromClosed (toClosed x) = x := by
  apply Subtype.ext
  change packTree (tree (head cmp (unpack x.val))) = x.val
  rw [treeHead,packUnpack]

theorem orderIsoSign (x y : A) :
    Nullary.Syntax.order emptyOrder x y = closedSign (toClosed x) (toClosed y) :=
  (signs _ _).trans (comparison _ _).symm

#print axioms same
#print axioms valid
#print axioms toFrom
#print axioms fromTo
#print axioms orderIsoSign

-- Under this change of component names even the
-- normalized applications agree.
def renameBody :
    Renaming (Nullary.body (Nullary.Syntax.order (Q:=rules) emptyOrder)).fragment
      (components cmp).fragment where
  map x := unpack x.val
  inj := fun {_ _} e =>
    Subtype.ext (Function.LeftInverse.injective packUnpack e)
  keep := by
    refine congrArg (Fragment.mk _) ?_
    funext x y
    exact congrArg BM4Four.nullCell (signs x.val y.val).symm

def identity : Embedding emptyOrder emptyOrder := ⟨id,fun _ _ => rfl⟩

theorem headAgreement (x : A) :
    move identity renameBody (Nullary.Syntax.head emptyOrder x) = (toClosed x).val := by
  apply injective
  rw [expand_move,Nullary.Syntax.expandHead]
  change _ = expand (normalize (encode emptyOrder (body cmp (unpack x.val))))
  rw [expand_normalize]
  suffices ∀ t : Tree, ∀ h : Nullary.Syntax.Valid emptyOrder (packTree t),
      rename identity renameBody (Nullary.Syntax.raw emptyOrder ⟨packTree t,h⟩) =
        encode emptyOrder (body cmp (unpack (packTree t))) by
    have e : x = ⟨packTree (unpack x.val),validPack _⟩ :=
      Subtype.ext (packUnpack _).symm
    rw [e]
    exact this _ _
  intro t h
  rw [← right (rename identity renameBody (Nullary.Syntax.raw emptyOrder ⟨packTree t,h⟩))]
  cases t <;> rfl

theorem uniformCollapse :
    Linear (Nullary.Syntax.order (Q:=rules) emptyOrder) ∧
    WF (Nullary.Syntax.order (Q:=rules) emptyOrder) :=
  Nullary.Syntax.collapse emptyOrder (fun _ _ _ h => lawful h)
    (fun _ _ _ d => (sound d).2) ⟨fun x => nomatch x⟩

def index (x : A) := rank (toClosed x)
def atIndex (n : Nat) := fromClosed (term n)

theorem indexAt (n : Nat) : index (atIndex n) = n := by
  rw [index,atIndex,toFrom,rankTerm]

theorem atIndexOf (x : A) : atIndex (index x) = x := by
  rw [atIndex,index,termRank,fromTo]

theorem orderAtIndex (x y : A) :
    Nullary.Syntax.order emptyOrder x y = compare (index x) (index y) :=
  (orderIsoSign x y).trans (closedOrder _ _)

#print axioms headAgreement
#print axioms uniformCollapse
#print axioms indexAt
#print axioms atIndexOf
#print axioms orderAtIndex
end PtyxTwo.Successor.Closed.Uniform
