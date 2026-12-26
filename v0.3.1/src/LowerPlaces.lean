import LowerTables
import LowerSum

/- Transport commutes with selection and arbitrary
   identifications of positions, and with adjoining a
   fresh family. No injectivity is needed for selection.
   Apply it to Sum.elim of two placements to obtain
   the joint comparison, including coincidences. -/
namespace BM4Lower
open BM4Kinds BM4Four.LowerSum
open OrderedPlaces (Matrix)

variable {I J X Y : Type} {a : I → Kind} {b : J → Kind}
  {B : Type → Type} {F : Family} {n : Nat}

abbrev Reindex (B : Type → Type) :=
  ∀ {X Y : Type}, B X → (Y → X) → B Y

def pickMatrix : Reindex Matrix := fun m f x y => m (f x) (f y)
def pickNulls : Reindex Nulls := fun z f => nulls (pickMatrix (signs z.val) f)

theorem pickNulls_exact (z : Nulls X) (f : Y → X) :
    (pickNulls z f).val = PtyxTwo.pull z.val f := by
  change diagram (pickMatrix (signs z.val) f) = _
  exact (pullDiagram (signs z.val) f).symm.trans (congrArg (fun D => PtyxTwo.pull D f) z.property)

def select (p : Reindex B) (n : Nat) :
    Tables B n X I a → (Y → X) → (g : J → I) → Tables B n Y J (a ∘ g) :=
  match n with
  | 0 => fun d f _ => p d f
  | _+1 => fun d f g =>
    ⟨p d.bottom f,fun i j => d.same (g i) (g j),
      fun i => d.chk (g i),fun i j => d.cmp (g i) (g j)⟩

theorem pick (d : Old n X I a) (f : Y → X) (g : J → I) :
    translate (select pickNulls n d f g) =
      select pickMatrix n (translate d) f g := by
  cases n <;> rfl

theorem fit (d : Old n X I a) (f : Y → X) (g : J → I)
    (c : Old n Y J (a ∘ g)) :
    select pickMatrix n (translate d) f g = translate c ↔ select pickNulls n d f g = c := by
  rw [← pick,tableIff]

abbrev AppendBase (B : Type → Type) :=
  ∀ {X Y : Type}, B X → B Y → B (X ⊕ Y)

def addMatrix : AppendBase Matrix := fun x y => sumSign x y
def addNulls : AppendBase Nulls := fun x y => nulls (sumSign (signs x.val) (signs y.val))

def together (p : AppendBase B) (d : Layer B F X I a) (e : Layer B F Y J b) :
    Layer B F (X ⊕ Y) (I ⊕ J) (Sum.elim a b) where
  bottom := p d.bottom e.bottom
  same
    | .inl i, .inl j => d.same i j
    | .inr i, .inr j => e.same i j
    | _, _ => false
  chk
    | .inl i => d.chk i
    | .inr j => e.chk j
  cmp
    | .inl i, .inl j => d.cmp i j
    | .inr i, .inr j => e.cmp i j
    | .inl _, .inr _ => fun _ => .lt
    | .inr _, .inl _ => fun _ => .gt

def extend (p : AppendBase B) (n : Nat) :
    Tables B n X I a → Tables B n Y J b →
    Tables B n (X ⊕ Y) (I ⊕ J) (Sum.elim a b) :=
  match n with
  | 0 => fun x y => p x y
  | _+1 => together p

theorem append (d : Old n X I a) (e : Old n Y J b) :
    translate (extend addNulls n d e) =
      extend addMatrix n (translate d) (translate e) := by
  cases n with
  | zero => rfl
  | succ n =>
    change forward (lower n) (together addNulls d e) =
      together addMatrix (forward (lower n) d) (forward (lower n) e)
    unfold forward together
    congr 1
    · funext i; cases i <;> rfl
    · funext i j; cases i <;> cases j <;> rfl

-- Opening a bracket after adjoining a fresh fragment.
-- The formal places of either argument may be repeated.
theorem extendedFit {Z K : Type} (d : Old n X I a) (e : Old n Y J b)
    (f : Z → X ⊕ Y) (g : K → I ⊕ J)
    (c : Old n Z K ((Sum.elim a b) ∘ g)) :
    select pickMatrix n (extend addMatrix n (translate d) (translate e)) f g =
      translate c ↔ select pickNulls n (extend addNulls n d e) f g = c := by
  rw [← append,fit]

#print axioms pickNulls_exact
#print axioms pick
#print axioms fit
#print axioms append
#print axioms extendedFit
end BM4Lower
