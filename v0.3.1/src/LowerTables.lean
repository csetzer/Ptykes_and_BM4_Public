import BM4KindsShift
import LowerNull

/- R94. An array of full higher tables with fixed arities.
   X indexes occurrences of nullary names, I occurrences
   of higher names. Same-level pairs are read together.
   We pad unused cells (different levels and impossible
   arguments) and transport even the padding. The theorem
   concerns data, not the validity of a presentation.
   Keep the original kinds as addresses on both sides,
   so that slots are never reordered or split. -/
namespace BM4Lower
open BM4Kinds PtyxTwo
open OrderedPlaces (Matrix)

abbrev Nulls (X : Type) := {D : Diagram X Cell // diagram (signs D) = D}

def nulls {X : Type} (m : Matrix X) : Nulls X := ⟨diagram m,rfl⟩

theorem asNulls {X E : Type} [DecidableEq E] {G : Generator E} (l : G.Lawful)
    (x : X → BM4Four.Null G) : (nulls (matrix l x)).val = induce G.fragment (places x) :=
  recover l x

structure Iso (A B : Type) where
  down : A → B
  up : B → A
  back : ∀ a, up (down a) = a
  forth : ∀ b, down (up b) = b

def base (X : Type) : Iso (Nulls X) (Matrix X) where
  down z := signs z.val
  up := nulls
  back z := Subtype.ext z.property
  forth _ := rfl

theorem Iso.exact {A B : Type} (e : Iso A B) (x y : A) :
    e.down x = e.down y ↔ x = y :=
  (Function.LeftInverse.injective e.back).eq_iff

abbrev Slot (a : Kind) := Fin a.slots.length
def child (a : Kind) (i : Slot a) := a.slots.get i
abbrev Bottom (a : Kind) := {i : Slot a // (child a i).level = 1}
abbrev High (a : Kind) := {i : Slot a // 1 < (child a i).level}
def profile (a : Kind) (i : High a) := child a i.val

abbrev Family := Type → (I : Type) → (I → Kind) → Type
abbrev One (F : Family) (a : Kind) :=
  F (Bottom a) (High a) (profile a)
abbrev Both (F : Family) (a b : Kind) :=
  F (Bottom a ⊕ Bottom b) (High a ⊕ High b) (Sum.elim (profile a) (profile b))

structure Layer (B : Type → Type) (F : Family) (X I : Type) (a : I → Kind) where
  bottom : B X
  same : I → I → Bool
  chk : ∀ i, One F (a i) → Bool
  cmp : ∀ i j, Both F (a i) (a j) → Ordering

def Tables (B : Type → Type) : Nat → Family
  | 0 => fun X _ _ => B X
  | n+1 => Layer B (Tables B n)

abbrev Old := Tables Nulls
abbrev New := Tables Matrix
abbrev Change (F G : Family) := ∀ X I a, Iso (F X I a) (G X I a)

variable {F G : Family} {X I : Type} {a : I → Kind}

def forward (e : Change F G) (d : Layer Nulls F X I a) : Layer Matrix G X I a where
  bottom := (base X).down d.bottom
  same := d.same
  chk i u := d.chk i ((e _ _ _).up u)
  cmp i j v := d.cmp i j ((e _ _ _).up v)

def backward (e : Change F G) (d : Layer Matrix G X I a) : Layer Nulls F X I a where
  bottom := (base X).up d.bottom
  same := d.same
  chk i u := d.chk i ((e _ _ _).down u)
  cmp i j v := d.cmp i j ((e _ _ _).down v)

def next (e : Change F G) : Change (Layer Nulls F) (Layer Matrix G) :=
  fun _ _ _ => {
    down := forward e
    up := backward e
    back := by
      rintro ⟨b,s,c,r⟩
      simp only [backward,forward,Iso.back]
    forth := by
      rintro ⟨b,s,c,r⟩
      simp only [backward,forward,Iso.forth]
  }

-- n counts the levels strictly above the nullary layer.
def lower : (n : Nat) → Change (Old n) (New n)
  | 0 => fun X _ _ => base X
  | n+1 => next (lower n)

variable {n : Nat}
abbrev translate (d : Old n X I a) := (lower n X I a).down d
abbrev restore (d : New n X I a) := (lower n X I a).up d

theorem tableIff (d h : Old n X I a) :
    translate d = translate h ↔ d = h := (lower n X I a).exact d h

theorem check (d : Old (n+1) X I a) (i : I) (u : One (Old n) (a i)) :
    (translate d).chk i (translate u) = d.chk i u :=
  congrArg (d.chk i) ((lower n _ _ _).back u)

theorem compare (d : Old (n+1) X I a) (i j : I) (v : Both (Old n) (a i) (a j)) :
    (translate d).cmp i j (translate v) = d.cmp i j v :=
  congrArg (d.cmp i j) ((lower n _ _ _).back v)

#print axioms lower
#print axioms tableIff
#print axioms check
#print axioms compare
end BM4Lower
