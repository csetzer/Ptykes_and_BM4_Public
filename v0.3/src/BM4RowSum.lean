import BM4Marker
import BM4CutSum
import BM4Palette
import BM4WordInput

/- Paper II, Theorem 1.2(a,c), in the standard word order.
   We isolate two properties of the diagonal cuts. The
   cuts cover the field, and elements strictly below
   a diagonal have a history from that diagonal.
   BM4Diagonal proves both locally for padded matrices.
   BM4Rows identifies the covered field with seed
   generation. For the palette bound only the last-row
   projection of a history is needed.
   No well-ordering proof is used in the embedding.
   The target consists of the admitted marker fragment,
   not a formalization of arbitrary higher binders. -/
namespace BM4RowSum
open BM4Relabel
open BM4Palette
variable {A : Type}

structure Source (A : Type) where
  gen : Word A Nat → Prop
  r : A → A → Prop
  diag : Nat → A
  tri : Tri r
  tr : Tr r
  cover : ∀ w, gen w → ∃ t,
    w = diagonal diag t ∨ Less r (· < ·) w (diagonal diag t)
  history : ∀ w, gen w → ∀ t, Less r (· < ·) w (diagonal diag t) →
    History (diagonal diag t) w

variable (S : Source A)

def sourceLt := order S.gen S.r (· < ·)
def cut (t : Nat) (x : Subtype S.gen) :=
  x.val = diagonal S.diag t ∨ Less S.r (· < ·) x.val (diagonal S.diag t)

theorem covered (x : Subtype S.gen) : ∃ t, cut S t x := S.cover _ x.property

theorem trichotomy : Tri (sourceLt S) := by
  intro x y
  exact (BM4WordInput.wordTri S.tri Nat.lt_trichotomy x.val y.val).imp
    id (Or.imp Subtype.ext id)

theorem down (t : Nat) (x y : Subtype S.gen) (h : sourceLt S x y)
    (u : cut S t y) : cut S t x := by
  right
  change Less S.r (· < ·) x.val y.val at h
  rcases u with e | l
  · rw [← e]
    exact h
  · exact BM4Relabel.trans (r:=S.r) (s:=fun i j : Nat => i < j)
      S.tr (fun {_ _ _} => Nat.lt_trans) h l

theorem bound (t : Nat) (x : Subtype (cut S t)) : Bounded t x.val.val := by
  rcases x.property with h | h
  · rw [h]
    exact diagonalBound _ _
  · exact fromDiagonal (S.history _ x.val.property _ h)

-- The compressed cut is a predicate on words. History
-- witnesses and multiple presentations of a word are erased.
def words (t : Nat) (w : Word A (Fin (t+1))) :=
  ∃ x : Subtype (cut S t), clip t x.val.val = w

def restrictWord (t : Nat) (x : Subtype (cut S t)) : Subtype (words S t) :=
  ⟨clip t x.val.val, x, rfl⟩

theorem restrictInj (t : Nat) : Function.Injective (restrictWord S t) := by
  intro x y e
  exact Subtype.ext (Subtype.ext (BM4Palette.injective (bound S t x)
      (bound S t y) (congrArg Subtype.val e)))

theorem restrictCmp (t : Nat) (x y : Subtype (cut S t)) :
    order (words S t) S.r (· < ·) (restrictWord S t x) (restrictWord S t y) ↔
      sourceLt S x.val y.val :=
  compareClip S.r (bound S t x) (bound S t y)

-- The palette operation sees exactly the order of the cut.
def unclip (t : Nat) (w : Subtype (words S t)) : Subtype (cut S t) :=
  ⟨⟨change Fin.val w.val, by
      obtain ⟨x,e⟩ := w.property
      rw [← e,restore (bound S t x)]
      exact x.val.property⟩, by
    obtain ⟨x,e⟩ := w.property
    change change Fin.val w.val = _ ∨ Less _ _ (change Fin.val w.val) _
    rw [← e,restore (bound S t x)]
    exact x.property⟩

theorem inverse (t : Nat) (w : Subtype (words S t)) :
    restrictWord S t (unclip S t w) = w := Subtype.ext (clipChange _)

def cutLt (t : Nat) (x y : Subtype (cut S t)) := sourceLt S x.val y.val

theorem exactCost (k t : Nat) :
    BM4WordInput.Preserves (k-2) (words S t) S.r (· < ·) ↔
      WellFounded (cutLt S t) := by
  rw [BM4WordInput.palette (r:=S.r) (B:=words S t) k t S.tr S.tri]
  constructor
  · intro W
    apply Classical.byContradiction
    intro h
    obtain ⟨f,H⟩ := path h
    exact noPath W.2.2 (fun i => restrictWord S t (f i))
      (fun i => (restrictCmp S t _ _).mpr (H i))
  · intro W
    apply BM4WordInput.orderWO (r:=S.r) (s:=fun i j : Fin (t+1) => i < j)
      S.tr S.tri (fun {_ _ _} => Fin.lt_trans) (BM4WordInput.finTri _)
    apply Classical.byContradiction
    intro h
    obtain ⟨f,H⟩ := path h
    apply noPath W (fun i => unclip S t (f i))
    intro i
    apply (restrictCmp S t _ _).mp
    rw [inverse, inverse]
    exact H i

-- d = k - 2, so d = 0 is the type-two case.
variable (d : Nat)

abbrev Target (t : Nat) := BM4Marker.Term (words S t) S.r (· < ·) d
def targetLt (t : Nat) : Target S d t → Target S d t → Prop :=
  BM4Marker.earlier S.r (· < ·) d

def atCut (t : Nat) (x : Subtype (cut S t)) : Target S d t :=
  BM4Marker.embed S.r (· < ·) d (restrictWord S t x)

theorem inj (t : Nat) : Function.Injective (atCut S d t) :=
  (BM4Marker.embedding (U:=words S t) S.r (· < ·) d).1.comp (restrictInj S t)

theorem cmp (t : Nat) (x y : Subtype (cut S t)) :
    targetLt S d t (atCut S d t x) (atCut S d t y) ↔ sourceLt S x.val y.val :=
  ((BM4Marker.embedding (U:=words S t) S.r (· < ·) d).2 _ _).trans
    (restrictCmp S t x y)

-- A witness with data gives an executable bound for
-- each point. BM4Diagonal takes the word length.
variable (cap : ∀ x, {t // cut S t x}) (dec : ∀ t x, Decidable (cut S t x))

def all := BM4CutSum.embed (cut S) cap (atCut S d) dec

theorem embedding : Function.Injective (all S d cap dec) ∧
    ∀ x y, PSigma.Lex (· < ·) (targetLt S d) (all S d cap dec x) (all S d cap dec y) ↔
      sourceLt S x y :=
  ⟨BM4CutSum.injective _ _ _ _ (inj S d),
   BM4CutSum.comparison _ _ _ _ _ (trichotomy S) (down S) (cmp S d)⟩

-- Each endpoint can supply an arbitrary diagonal witness.
theorem compute
    (x : Subtype S.gen) (t : Nat) (h : cut S t x) :
    BM4CutSum.run (cut S) (atCut S d) dec x t h = all S d cap dec x :=
  BM4CutSum.runEq _ _ _ _ _ _ _

#print axioms exactCost
#print axioms embedding
#print axioms compute
end BM4RowSum
