import AppliedRestriction

/- At a positive-arity application the accepted shape
   is computed from actual tables. Both applications
   are compared on the same restriction of the ambient
   tuple. Unused joint codes need not be decodable. -/
namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

structure Binding (i : Nat) where
  size : Sizes i
  contents : Tuple size

abbrev Bindings (Z : Type) := ∀ i : Nat, Z → Binding i
def codes {Z : Type} (B : Bindings Z) : Shapes Z :=
  fun i z => encode (B i z).contents

variable {A I Z : Type} {i : Nat} {b : Sizes i} {B : Bindings Z}
    (P : Panel A I (codes B) i) (D : Tuple b) (x y : Z)

theorem typedCheck (f : Maps (B i x).size b) :
    check (H:=encode D) P (.inr x) f = true ↔
      P.present (.inr x) = true ∧ Fits (B i x).contents D f := by
  refine (checkIff (H:=encode D) P (.inr x) f).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨r,h⟩
    apply (exactPlacement _ _ _).mp
    exact h ▸ valid r
  · intro h
    exact ⟨pack f ((exactPlacement _ _ _).mpr h),rfl⟩

def placed {a : Sizes i} {E : Tuple a} {D : Tuple b} {f : Maps a b}
    (h : Fits E D f) : Place (encode E) (encode D) :=
  pack f ((exactPlacement E D f).mpr h)

theorem typedRead {f : Maps (B i x).size b} {g : Maps (B i y).size b}
    (p : Fits (B i x).contents D f) (q : Fits (B i y).contents D g) :
    total (H:=encode D) P (.inr x) (.inr y) f g =
      P.read (.inr x) (.inr y) (union (placed p) (placed q)) :=
  totalAt P (.inr x) (.inr y) (placed p) (placed q)

theorem overlap {a c : Sizes i} {F : Tuple a} {G : Tuple c}
    {f : Maps a b} {g : Maps c b} (p : Fits F D f) (q : Fits G D g) :
    let U := union (placed p) (placed q)
    let L := both (placed p) (placed q)
    encode (part D L) = U.target ∧
      (∀ j x y, U.left.pos j x = U.right.pos j y ↔ f j x = g j y) :=
  ⟨bothCode D _ _,coincidence _ _⟩

#print axioms typedCheck
#print axioms typedRead
#print axioms overlap
end BM4Applied
