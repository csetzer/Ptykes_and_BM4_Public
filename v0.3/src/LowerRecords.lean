import LowerPlaces

/- Read an actual record, not just a table entry supplied
   independently. Its old and new placements have the same
   addresses. A pair selects from one common ambient family.
   In particular, each side may use any of the other side's
   argument names. Finite index types give the paper case. -/
namespace BM4Lower
open BM4Kinds
open OrderedPlaces (Matrix)

variable {X I Y J Z K : Type} {a : I → Kind} {b : J → Kind} {c : K → Kind}
    {n : Nat} {B : Type → Type}

structure Positions (X : Type) {I : Type} (a : I → Kind)
    (Y : Type) {J : Type} (b : J → Kind) where
  pts : Y → X
  names : J → I
  profile : a ∘ names = b

def Positions.joint (p : Positions X a Y b) (q : Positions X a Z c) :
    Positions X a (Y ⊕ Z) (Sum.elim b c) where
  pts := Sum.elim p.pts q.pts
  names := Sum.elim p.names q.names
  profile := by
    funext j
    cases j with
    | inl x => exact congrFun p.profile x
    | inr y => exact congrFun q.profile y

-- A joint family need not be injective. Each application
-- separately uses injections on its two sets of places.
def Positions.Injects (p : Positions X a Y b) :=
  Function.Injective p.pts ∧ Function.Injective p.names

def Positions.read (p : Positions X a Y b) (r : Reindex B)
    (d : Tables B n X I a) : Tables B n Y J b :=
  p.profile ▸ select r n d p.pts p.names

theorem read (p : Positions X a Y b) (d : Old n X I a) :
    translate (p.read pickNulls d) = p.read pickMatrix (translate d) := by
  rcases p with ⟨f,g,rfl⟩
  exact pick d f g

theorem placement (p : Positions X a Y b) (d : Old n X I a) (e : Old n Y J b) :
    (p.Injects ∧ p.read pickMatrix (translate d) = translate e) ↔
    (p.Injects ∧ p.read pickNulls d = e) := by
  rw [← read,tableIff]

structure Record {T : Type} (t : T → Kind) (X : Type) {I : Type} (a : I → Kind) where
  tag : T
  pos : Positions X a (Bottom (t tag)) (profile (t tag))
  inj : pos.Injects

variable {T L : Type} {t : T → Kind}

def passes (r : Reindex B) (d : Layer B (Tables B n) L T t)
    (e : Tables B n X I a) (x : Record t X a) : Bool :=
  d.chk x.tag (x.pos.read r e)

def pair (r : Reindex B) (d : Layer B (Tables B n) L T t)
    (e : Tables B n X I a) (x y : Record t X a) : Ordering :=
  d.cmp x.tag y.tag ((x.pos.joint y.pos).read r e)

theorem admission (d : Old (n+1) L T t) (e : Old n X I a) (x : Record t X a) :
    passes pickMatrix (translate d) (translate e) x = passes pickNulls d e x := by
  unfold passes
  rw [← read]
  exact check d _ _

theorem comparison (d : Old (n+1) L T t) (e : Old n X I a) (x y : Record t X a) :
    pair pickMatrix (translate d) (translate e) x y = pair pickNulls d e x y := by
  unfold pair
  rw [← read]
  exact compare d _ _ _

-- Test in the common context before testing the guard.
-- The argument also covers entries on unadmitted records
-- when these cells are padded identically.
theorem opening (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x y : Record t (X ⊕ Y) (Sum.elim a b)) :
    pair pickMatrix (translate d) (extend addMatrix n (translate e) (translate h)) x y =
    pair pickNulls d (extend addNulls n e h) x y := by
  rw [← append,comparison]

-- The predicate quantifies over every required opening.
-- No comparison is inferred from admission of the parent.
def guarded (r : Reindex B) (p : AppendBase B)
    (d : Layer B (Tables B n) L T t) (e : Tables B n X I a)
    (parent : Record t X a) (J : K → Type) (Y : K → Type)
    (b : ∀ i, J i → Kind) (fresh : ∀ i, Tables B n (Y i) (J i) (b i))
    (child lifted : ∀ i, Record t (X ⊕ Y i) (Sum.elim a (b i))) :=
  passes r d e parent = true ∧ ∀ i,
    pair r d (extend p n e (fresh i)) (child i) (lifted i) = .lt

theorem guard (d : Old (n+1) L T t) (e : Old n X I a)
    (parent : Record t X a) (J : K → Type) (Y : K → Type)
    (b : ∀ i, J i → Kind) (fresh : ∀ i, Old n (Y i) (J i) (b i))
    (child lifted : ∀ i, Record t (X ⊕ Y i) (Sum.elim a (b i))) :
    guarded pickMatrix addMatrix (translate d) (translate e) parent J Y b
      (fun i => translate (fresh i)) child lifted ↔
    guarded pickNulls addNulls d e parent J Y b fresh child lifted := by
  simp only [guarded,admission,opening]

#print axioms read
#print axioms placement
#print axioms admission
#print axioms comparison
#print axioms opening
#print axioms guard
end BM4Lower
