import LowerOpening

/- Compile a family of brackets with record bodies.
   On the joint formal positions inject the bound names
   into the left and right slots, without changing old
   numbers. Identifications are stored by the joint
   fragment, not by merging these two lists of slots.
   These equations apply to a supplied table of body
   symbols. They do not assert recursive admissibility. -/
namespace BM4Lower
open BM4Kinds
open OrderedPlaces (Matrix)
variable {I X T L V : Type} {a : I → Kind} {t : T → Kind} {v : V → Kind}
    {n : Nat} {B : Type → Type}

abbrev Body (t : T → Kind) (X : Type) {I : Type} (a : I → Kind) (k : Kind) :=
  Record t (X ⊕ Bottom k) (Sum.elim a (profile k))

abbrev JointBody (t : T → Kind) (X : Type) {I : Type} (a : I → Kind) (k l : Kind) :=
  Record t (X ⊕ (Bottom k ⊕ Bottom l))
    (Sum.elim a (Sum.elim (profile k) (profile l)))

private theorem embedRight {U V W : Type} {f : V → W} (h : Function.Injective f) :
    Function.Injective (Sum.map (id : U → U) f) := by
  intro x y
  cases x <;> cases y <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
    Sum.inr.injEq,reduceCtorEq,h.eq_iff,id_eq] <;> exact id

def placeBody {k l m : Kind} (x : Body t X a m)
    (f : Bottom m → Bottom k ⊕ Bottom l) (g : High m → High k ⊕ High l)
    (p : Function.Injective f) (q : Function.Injective g)
    (r : ∀ i, Sum.elim (profile k) (profile l) (g i) = profile m i) :
    JointBody t X a k l where
  tag := x.tag
  pos := ⟨Sum.map id f ∘ x.pos.pts,Sum.map id g ∘ x.pos.names,by
    funext j
    refine Eq.trans ?_ (congrFun x.pos.profile j)
    simp only [Function.comp_apply]
    cases x.pos.names j with
    | inl => rfl
    | inr i => exact r i⟩
  inj := ⟨(embedRight p).comp x.inj.1,(embedRight q).comp x.inj.2⟩

def first {k : Kind} (l : Kind) (x : Body t X a k) : JointBody t X a k l :=
  placeBody x Sum.inl Sum.inl (fun _ _ => Sum.inl.inj) (fun _ _ => Sum.inl.inj) (fun _ => rfl)

def second (k : Kind) {l : Kind} (y : Body t X a l) : JointBody t X a k l :=
  placeBody y Sum.inr Sum.inr (fun _ _ => Sum.inr.inj) (fun _ _ => Sum.inr.inj) (fun _ => rfl)

def brackets (empty : B Empty) (r : Reindex B) (p : AppendBase B)
    (d : Layer B (Tables B n) L T t) (e : Tables B n X I a)
    (same : V → V → Bool) (chk : ∀ i, One (Tables B n) (v i) → Bool)
    (body : ∀ i, Body t X a (v i)) :
    Layer B (Tables B n) Empty V v where
  bottom := empty
  same := same
  chk := chk
  cmp i j H := pair r d (extend p n e H) (first (v j) (body i)) (second (v i) (body j))

def compileOld (d : Old (n+1) L T t) (e : Old n X I a)
    (same : V → V → Bool) (chk : ∀ i, One (Old n) (v i) → Bool)
    (body : ∀ i, Body t X a (v i)) : Old (n+1) Empty V v :=
  brackets (nulls (fun i => nomatch i)) pickNulls addNulls d e same chk body

def compileNew (d : New (n+1) L T t) (e : New n X I a)
    (same : V → V → Bool) (chk : ∀ i, One (New n) (v i) → Bool)
    (body : ∀ i, Body t X a (v i)) : New (n+1) Empty V v :=
  brackets (fun i => nomatch i) pickMatrix addMatrix d e same chk body

theorem compile (d : Old (n+1) L T t) (e : Old n X I a)
    (same : V → V → Bool) (chk : ∀ i, One (Old n) (v i) → Bool)
    (test : ∀ i, One (New n) (v i) → Bool)
    (compat : ∀ i u, test i (translate u) = chk i u)
    (body : ∀ i, Body t X a (v i)) :
    translate (compileOld d e same chk body) =
    compileNew (translate d) (translate e) same test body := by
  change forward (lower n) (compileOld d e same chk body) = _
  unfold forward compileOld compileNew brackets
  congr 1
  · funext i u
    exact ((compat i (restore u)).symm.trans
      (congrArg (test i) ((lower n _ _ _).forth u)))
  · funext i j h
    have p := opening d e (restore h) (first (v j) (body i)) (second (v i) (body j))
    change pair _ _ (extend _ n _ ((lower n _ _ _).down ((lower n _ _ _).up h))) _ _ = _ at p
    rw [Iso.forth] at p
    exact p.symm

-- The Boolean test need not be the same algorithm in
-- both presentations. Only its exact acceptance set matters.
theorem exactCheck {k : Kind} (fixed : One (Old n) k)
    (chk : One (Old n) k → Bool) (test : One (New n) k → Bool)
    (original : ∀ u, chk u = true ↔ u = fixed)
    (lowered : ∀ u, test u = true ↔ u = translate fixed)
    (u : One (Old n) k) : test (translate u) = chk u := by
  apply Bool.eq_iff_iff.mpr
  rw [lowered,original,tableIff]

#print axioms placeBody
#print axioms compile
#print axioms exactCheck
end BM4Lower
