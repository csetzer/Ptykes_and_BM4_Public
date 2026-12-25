import FourGenerator

/- R94. Replace names of arity zero by points of G(0).
   The matrix of signs recovers every arity, whole cell,
   and equality of names in the original induced diagram.
   This uses lawfulness of G alone. In particular two
   different names can have identical singleton fragments
   without giving an equality entry in the joint matrix.

   With finite listings, OrderedPlaces sorts each support
   independently and records the original slots. One
   rectangle then suffices even with overlaps or repeats.
   Equality of tables below concerns the lower places.
   Higher symbols and fresh extensions require a further
   argument. -/
namespace BM4Lower
open BM4Four PtyxTwo
open OrderedPlaces (Matrix Shape Record read rectangle)
open StructuredPlaces (Listing)
variable {E F I J : Type} {G : Generator E} {H : Generator F}

def places (x : I → Null G) : I → E := fun i => (x i).val

def diagram (r : Matrix I) : Diagram I Cell :=
  ⟨⟨fun _ => 0,fun i j => nullCell (r i j)⟩,
    fun i j => decide (r i j = .eq)⟩

def signs (K : Diagram I Cell) : Matrix I :=
  fun i j => zeroSign (K.table i j)

theorem signs_diagram (r : Matrix I) : signs (diagram r) = r := rfl

theorem pullDiagram (r : Matrix I) (f : J → I) :
    pull (diagram r) f = diagram (fun i j => r (f i) (f j)) := rfl

def matrix (l : G.Lawful) (x : I → Null G) : Matrix I :=
  fun i j => (nullOrder G l).sign (x i) (x j)

section
variable [DecidableEq E]

theorem recover (l : G.Lawful) (x : I → Null G) :
    diagram (matrix l x) = induce G.fragment (places x) := by
  unfold induce places
  rw [nullFragment l x]
  apply congrArg (Diagram.mk _)
  funext i j
  exact decide_eq_decide.mpr (((nullOrder G l).eq _ _).trans Subtype.ext_iff)

theorem recoverIff [DecidableEq F] (l : G.Lawful) (k : H.Lawful)
    (x : I → Null G) (y : I → Null H) :
    induce G.fragment (places x) = induce H.fragment (places y) ↔
    matrix l x = matrix k y := by
  rw [← recover l x,← recover k y]
  exact ⟨fun h => congrArg signs h,congrArg diagram⟩

theorem recoverPull (l : G.Lawful) (x : I → Null G) (f : J → I) :
    pull (diagram (matrix l x)) f = induce G.fragment (places (x ∘ f)) := by
  rw [recover l x,pull_induce]
  rfl
end

def jointDiagram (a : Shape I) (b : Shape J)
    (r : NormalizedCross.Cross a.size b.size) : Diagram (I ⊕ J) Cell :=
  diagram (OrderedPlaces.full a b r)

-- Every entry of the rectangle is visible, because both
-- slot maps cover the separately enumerated supports.
theorem jointInj (a : Shape I) (b : Shape J) :
    Function.Injective (jointDiagram a b) := by
  intro r s e
  funext i j
  obtain ⟨p,rfl⟩ := a.onto i
  obtain ⟨q,rfl⟩ := b.onto j
  exact congrArg (fun K => signs K (.inl p) (.inr q)) e

variable [DecidableEq E]

theorem jointRecover (l : G.Lawful)
    (z : Record I (nullOrder G l)) (w : Record J (nullOrder G l)) :
    jointDiagram z.shape w.shape (rectangle z w) =
      induce G.fragment (places (Sum.elim (read z) (read w))) := by
  rw [jointDiagram,OrderedPlaces.jointSign]
  exact recover l _

theorem normalized (l : G.Lawful) (p : Listing I) (q : Listing J)
    (x : I → Null G) (y : J → Null G) :
    let z := OrderedPlaces.normalize (nullOrder G l) p x
    let w := OrderedPlaces.normalize (nullOrder G l) q y
    jointDiagram z.shape w.shape (rectangle z w) =
      induce G.fragment (places (Sum.elim x y)) := by
  dsimp only
  rw [jointRecover l,OrderedPlaces.read_normalize,OrderedPlaces.read_normalize]

#print axioms recover
#print axioms recoverIff
#print axioms recoverPull
#print axioms jointInj
#print axioms jointRecover
#print axioms normalized
end BM4Lower
