import PtyxOmega

/- Codex developed and checked this proof with access
   provided by an OpenAI grant. Paper II, R334.
   For a fixed point order, represent admitted terms by
   injective normalized heads with nullary components.
   Assume the comparison equation and decreasing depth.
   Restriction to smaller depths proves linearity.
   With the guard, restriction to accessible components
   proves well-foundedness, using preservation by Q.
   This does not construct the admitted syntax or handle
   positive arities. The final test uses PtyxOmega. -/
namespace PtyxTwo.Nullary
open OrderedPlaces (Order)
variable {S X E : Type} {Q : Rules S Cell} {o : Order X}

def body (c : E → E → Ordering) : Generator E where
  ar _ := 0
  cmp x y _ := c x y

variable {c : E → E → Ordering}

theorem lawful (l : Linear c) : (body c).Lawful := by
  intro Y p
  have inj : Function.Injective (Term.name (G:=body c) (o:=p)) := by
    rintro ⟨a,u,h⟩ ⟨b,v,k⟩ e
    change a = b at e
    subst b
    have uv : u = v := funext fun i => Fin.elim0 i
    subst v
    rfl
  exact ⟨fun x y => (l.eq x.name y.name).trans inj.eq_iff,
    fun x y => l.rev x.name y.name,
    fun x y z => l.trans x.name y.name z.name⟩

theorem dilator (l : Linear c) (w : WF c) : (body c).Dilator :=
  ⟨lawful l,fun _ _ _ => pullWF Term.name (fun _ _ => rfl) w⟩

variable [DecidableEq E]

structure Presentation (Q : Rules S Cell) (o : Order X)
    (c : E → E → Ordering) where
  head : E → App Q o (body c).fragment
  inj : Function.Injective head
  cmp : ∀ x y, sign (head x) (head y) = c x y
  depth : E → Nat
  smaller : ∀ x i, depth ((head x).v i) < depth x

namespace Presentation
variable (P : Presentation Q o c)

omit [DecidableEq E] in
def sub (c : E → E → Ordering) (A : E → Prop) (x y : Subtype A) :=
  c x.val y.val

def Over (A : E → Prop) (x : E) := ∀ i, A ((P.head x).v i)
def Guard := ∀ x i, c ((P.head x).v i) x = .lt

variable {A B : E → Prop} (h : ∀ x, B x → P.Over A x)
include h in
def lift (x : Subtype B) : App Q o (body (sub c A)).fragment :=
  let z := P.head x.val
  ⟨z.sym,z.u,fun i => ⟨z.v i,h x.val x.property i⟩,z.inc,
   fun {_ _} e => z.inj (congrArg Subtype.val e),z.fits⟩

def inclusion (c : E → E → Ordering) (A : E → Prop) :
    Renaming (body (sub c A)).fragment (body c).fragment :=
  ⟨Subtype.val,fun {_ _} e => Subtype.ext e,rfl⟩

theorem lifted (x y : Subtype B) :
    sign (P.lift h x) (P.lift h y) = sub c B x y :=
  (moveSign (o:=o) (p:=o) ⟨id,fun _ _ => rfl⟩ (inclusion c A)
    (P.lift h x) (P.lift h y)).symm.trans (P.cmp x.val y.val)

def Laws (Q : Rules S Cell) (o : Order X) :=
  ∀ (F : Type) [DecidableEq F] (D : Generator F), D.Lawful →
    Linear (rawSign (Q:=Q) (D:=D.fragment) (o:=o))

include h in
theorem step (L : Laws Q o) (l : Linear (sub c A)) :
    Linear (sub c B) := by
  letI := pointEq o
  have t := orderLaw (L _ _ (lawful l))
  have inj : Function.Injective (P.lift h) := by
    intro x y e
    exact Subtype.ext (P.inj (congrArg
      (move (o:=o) (p:=o) ⟨id,fun _ _ => rfl⟩ (inclusion c A)) e))
  constructor
  · intro x y
    rw [← P.lifted h,t.eq,inj.eq_iff]
  · intro x y
    rw [← P.lifted h,← P.lifted h,t.rev]
  · intro x y z
    rw [← P.lifted h,← P.lifted h,← P.lifted h]
    exact t.trans _ _ _

theorem stage (L : Laws Q o) (n : Nat) :
    Linear (sub c (fun x => P.depth x < n)) := by
  induction n with
  | zero =>
    have bad (x : {x // P.depth x < 0}) := Nat.not_lt_zero _ x.property
    exact ⟨fun x => (bad x).elim,fun x => (bad x).elim,fun x => (bad x).elim⟩
  | succ n ih =>
    exact P.step (fun x hx i => Nat.lt_of_lt_of_le (P.smaller x i)
      (Nat.le_of_lt_succ hx)) L ih

include P in
theorem linear (L : Laws Q o) : Linear c := by
  constructor
  · intro x y
    have t := P.stage L (P.depth x + P.depth y + 1)
    exact (t.eq ⟨x,by omega⟩ ⟨y,by omega⟩).trans ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  · intro x y
    have t := P.stage L (P.depth x + P.depth y + 1)
    exact t.rev ⟨x,by omega⟩ ⟨y,by omega⟩
  · intro x y z
    have t := P.stage L (P.depth x + P.depth y + P.depth z + 1)
    exact t.trans ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩

def Good (c : E → E → Ordering) := Acc (fun x y => c x y = .lt)

omit [DecidableEq E] in
theorem goodWF (c : E → E → Ordering) : WF (sub c (Good c)) := by
  constructor
  intro x
  suffices ∀ y, Good c y → ∀ h : Good c y,
      Acc (fun u v => sub c (Good c) u v = .lt) ⟨y,h⟩ from
    this x.val x.property x.property
  intro y a
  induction a with
  | intro y _ ih =>
    intro h
    exact .intro _ (fun z hz => ih z.val hz z.property)

-- Structural induction over the finite components.
theorem inductionOn {T : E → Prop} (x : E)
    (f : ∀ y, P.Over T y → T y) : T x := by
  suffices ∀ n y, P.depth y < n → T y from
    this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro y hy; exact (Nat.not_lt_zero _ hy).elim
  | succ n ih =>
    intro y hy
    exact f y fun i => ih _ (Nat.lt_of_lt_of_le (P.smaller y i)
      (Nat.le_of_lt_succ hy))

-- A predecessor need not have accessible components
-- a priori. Each component is itself a predecessor
-- by the guard, so structural induction suffices.
theorem close (l : Linear c) (g : P.Guard)
    (w : WF (sub c (P.Over (Good c)))) : WF c := by
  have front (x : Subtype (P.Over (Good c))) : Good c x.val := by
    induction x using WellFounded.induction w with
    | h x ih =>
      apply Acc.intro
      intro y
      apply P.inductionOn (T:=fun z => c z x.val = .lt → Good c z) y
      intro z prior hz
      exact ih ⟨z,fun i => prior i (l.trans _ _ _ (g z i) hz)⟩ hz
  exact ⟨fun x => P.inductionOn (T:=Good c) x fun y h => front ⟨y,h⟩⟩

def Preserves (Q : Rules S Cell) :=
  ∀ (F : Type) [DecidableEq F] (D : Generator F), D.Dilator →
    (generated Q D).Preserves

theorem wellFounded (l : Linear c) (g : P.Guard)
    (d : Preserves Q) (w : WF o.sign) : WF c := by
  have sl : Linear (sub c (Good c)) := by
    constructor
    · intro x y
      exact (l.eq _ _).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    · intro x y
      exact l.rev _ _
    · intro x y z
      exact l.trans _ _ _
  letI := pointEq o
  have a := preserves_iff.mp (d _ _ (dilator sl (goodWF c))) _ o w
  apply P.close l g
  have h : ∀ x, P.Over (Good c) x → P.Over (Good c) x := fun _ u => u
  exact pullWF (P.lift h) (fun x y => (P.lifted h x y).symm) (wf_iff.mpr a)

end Presentation
#print axioms Presentation.linear
#print axioms Presentation.close
#print axioms Presentation.wellFounded
end PtyxTwo.Nullary

namespace PtyxTwo.Successor.Closed
open BM4Four (emptyOrder)
open Nullary (Presentation)
open Tree

def presentation : Presentation rules emptyOrder cmp where
  head := head cmp
  inj := Function.LeftInverse.injective (treeHead cmp)
  cmp := comparison
  depth := depth
  smaller x := by
    apply (slots cmp x (fun y => depth y < depth x)).mpr
    cases x with
    | base => trivial
    | next y => exact Nat.lt_succ_self _

theorem presentationGuard : presentation.Guard := by
  intro x i
  have prior : Guard (head cmp x) := (admission _).mp (allAdmitted x) |>.2
  exact (comparison _ _).symm.trans (prior i)

theorem viaPresentation : Linear cmp ∧ WF cmp := by
  have l := presentation.linear (fun _ _ _ h => lawful h)
  exact ⟨l,presentation.wellFounded l presentationGuard
    (fun _ _ _ d => (sound d).2) ⟨fun x => nomatch x⟩⟩

#print axioms Presentation.inductionOn
#print axioms Presentation.goodWF
#print axioms viaPresentation
end PtyxTwo.Successor.Closed
