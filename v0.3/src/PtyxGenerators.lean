import PtyxNatural

/- Apply the normalization theorem to lower comparison
   tables. Only their values on realizable rectangles
   enter the fragment. No equality test on functions or
   oracle for well-foundedness is needed. -/
namespace PtyxTwo
open OrderedPlaces (Order)
open NormalizedCross (Cross increasing)
variable {S X E F : Type} {n m : Nat}

def Realized (r : Cross n m) : Prop :=
  ∃ (A : Type) (o : Order A) (u : Fin n → A) (v : Fin m → A),
    increasing o.sign u ∧ increasing o.sign v ∧ r = fun i j => o.sign (u i) (v j)

abbrev Rect (n m : Nat) := { r : Cross n m // Realized r }

structure Cell where
  left : Nat
  right : Nat
  run : Rect left right → Ordering

structure Generator (E : Type) where
  ar : E → Nat
  cmp : ∀ i j, Rect (ar i) (ar j) → Ordering

def Generator.fragment (G : Generator E) : Fragment E Cell :=
  ⟨G.ar, fun i j => ⟨_,_,G.cmp i j⟩⟩

structure Term (G : Generator E) (o : Order X) where
  name : E
  u : Fin (G.ar name) → X
  inc : increasing o.sign u

def Generator.eval (G : Generator E) (o : Order X) (x y : Term G o) :=
  G.cmp x.name y.name ⟨fun i j => o.sign (x.u i) (y.u j),
    X,o,x.u,y.u,x.inc,y.inc,rfl⟩

def Generator.Lawful (G : Generator E) :=
  ∀ (X : Type) (o : Order X), Linear (G.eval o)

def Generator.Preserves (G : Generator E) :=
  ∀ (X : Type) (o : Order X), WF o.sign → WF (G.eval o)

def Generator.Dilator (G : Generator E) := G.Lawful ∧ G.Preserves

variable [DecidableEq E] {Q : Rules S Cell} {G : Generator E} {o : Order X}

def generated (Q : Rules S Cell) (G : Generator E) :
    Generator (Output Q G.fragment) :=
  ⟨fun x => x.sym.points.size, fun x y r => x.cmp y r.val⟩

def reindex [DecidableEq F] (Q : Rules S Cell) {H : Generator F}
    (g : Renaming G.fragment H.fragment) :
    Renaming (generated Q G).fragment (generated Q H).fragment where
  map := Output.move g
  inj := Output.move_inj g
  keep := by
    unfold Generator.fragment restrict
    refine congrArg (Fragment.mk _) ?_
    funext x y
    exact congrArg (fun k => Cell.mk _ _ (fun r => k r.val)) (Output.keep g x y)

-- Decidable equality of points is obtained from their signs.
def pointEq (o : Order X) : DecidableEq X := fun i j =>
  if h : o.sign i j = .eq then isTrue ((o.eq i j).mp h)
  else isFalse (fun e => h ((o.eq i j).mpr e))

def readTerm (x : Term (generated Q G) o) : Raw Q o G.fragment :=
  expand (x.name.fill x.u x.inc)

def writeTerm (x : Raw Q o G.fragment) : Term (generated Q G) o :=
  letI := pointEq o
  let z := normalize x
  ⟨z.output,z.u,z.inc⟩

theorem read_write (x : Raw Q o G.fragment) : readTerm (writeTerm x) = x := by
  letI := pointEq o
  exact expand_normalize x

theorem write_read (x : Term (generated Q G) o) : writeTerm (readTerm x) = x := by
  letI := pointEq o
  have e := normalize_expand (x.name.fill x.u x.inc)
  exact congrArg (fun z : App Q o G.fragment =>
    (⟨z.output,z.u,z.inc⟩ : Term (generated Q G) o)) e

theorem readSign (x y : Term (generated Q G) o) :
    (generated Q G).eval o x y = rawSign (readTerm x) (readTerm y) :=
  applied (x.name.fill x.u x.inc) (y.name.fill y.u y.inc)

theorem writeSign (x y : Raw Q o G.fragment) :
    (generated Q G).eval o (writeTerm x) (writeTerm y) = rawSign x y := by
  rw [readSign,read_write,read_write]

theorem laws (h : ∀ (A : Type) (p : Order A),
    Linear (rawSign (Q:=Q) (D:=G.fragment) (o:=p))) :
    (generated Q G).Lawful := by
  intro A p
  have L := h A p
  constructor
  · intro x y
    rw [readSign,L.eq]
    exact (Function.LeftInverse.injective write_read).eq_iff
  · intro x y
    rw [readSign,readSign,L.rev]
  · intro x y z
    rw [readSign,readSign,readSign]
    exact L.trans _ _ _

theorem preserves_iff :
    (generated Q G).Preserves ↔ ∀ (A : Type) (p : Order A),
      WF p.sign → WF (rawSign (Q:=Q) (D:=G.fragment) (o:=p)) := by
  constructor
  · intro h A p w
    exact pullWF writeTerm (fun x y => (writeSign x y).symm) (h A p w)
  · intro h A p w
    exact pullWF readTerm readSign (h A p w)

-- Quantify over supplied lower dilators. This equivalence
-- does not establish either side for a particular Q.
theorem preservation_iff (Q : Rules S Cell) :
    (∀ (A : Type) [DecidableEq A] (D : Generator A), D.Dilator →
      (generated Q D).Preserves) ↔
    (∀ (A : Type) [DecidableEq A] (D : Generator A), D.Dilator →
      ∀ (Y : Type) (p : Order Y), WF p.sign →
        WF (rawSign (Q:=Q) (D:=D.fragment) (o:=p))) := by
  constructor
  · intro h A i D d
    exact preserves_iff.mp (h A D d)
  · intro h A i D d
    exact preserves_iff.mpr (h A D d)

theorem ptyx_iff (Q : Rules S Cell)
    (law : ∀ (A : Type) [DecidableEq A] (D : Generator A), D.Lawful →
      ∀ (Y : Type) (p : Order Y), Linear (rawSign (Q:=Q) (D:=D.fragment) (o:=p))) :
    (∀ (A : Type) [DecidableEq A] (D : Generator A), D.Dilator →
      (generated Q D).Dilator) ↔
    (∀ (A : Type) [DecidableEq A] (D : Generator A), D.Dilator →
      ∀ (Y : Type) (p : Order Y), WF p.sign →
        WF (rawSign (Q:=Q) (D:=D.fragment) (o:=p))) := by
  constructor
  · intro h
    exact (preservation_iff Q).mp (fun A _ D d => (h A D d).2)
  · intro h A i D d
    exact ⟨laws (law A D d.1), (preservation_iff Q).mpr h A D d⟩

#print axioms reindex
#print axioms read_write
#print axioms write_read
#print axioms readSign
#print axioms laws
#print axioms preserves_iff
#print axioms ptyx_iff
end PtyxTwo
