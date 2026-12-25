import LowerUnion

/- Bracket comparison at arbitrary finite depth. Evaluate
   directly in the ambient sum, or first restrict to the
   joint fragment and use the compiled table. A placement
   acts only on the bound names. No disjointness between
   the two images is imposed. -/
namespace BM4Lower
open BM4Kinds

variable {I X J Y T L V : Type} {a : I → Kind} {b : J → Kind}
    {t : T → Kind} {v : V → Kind} {n : Nat} {k l : Kind}

abbrev Site (Y : Type) {J : Type} (b : J → Kind) (k : Kind) :=
  Positions Y b (Bottom k) (profile k)

theorem rightInj {U V W : Type} {f : V → W} (h : Function.Injective f) :
    Function.Injective (Sum.map (id : U → U) f) := by
  intro x y
  cases x <;> cases y <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
    Sum.inr.injEq,reduceCtorEq,h.eq_iff,id_eq] <;> exact id

def realize (x : Body t X a k) (p : Site Y b k) (h : p.Injects) :
    Record t (X ⊕ Y) (Sum.elim a b) :=
  ⟨x.tag,(p.keep X a).comp x.pos,
    (rightInj h.1).comp x.inj.1,(rightInj h.2).comp x.inj.2⟩

theorem bodyCheck (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x : Body t X a k) (p : Site Y b k) (u : p.Injects) (f : One (Old n) k)
    (fits : p.read pickNulls h = f) :
    passes pickMatrix (translate d) (extend addMatrix n (translate e) (translate h))
      (realize x p u) = passes pickNulls d (extend addNulls n e f) x := by
  rw [← append,admission,← fits]
  unfold passes
  rw [through]
  rfl

private theorem combineMap {U V W R S A : Type}
    (p : V → A) (q : W → A) (x : R → U ⊕ V) (y : S → U ⊕ W) :
    Sum.map id (Sum.elim p q) ∘ Sum.elim (Sum.map id Sum.inl ∘ x) (Sum.map id Sum.inr ∘ y) =
    Sum.elim (Sum.map id p ∘ x) (Sum.map id q ∘ y) := by
  funext z
  cases z with
  | inl i => simp only [Function.comp_apply,Sum.elim_inl]; cases x i <;> rfl
  | inr j => simp only [Function.comp_apply,Sum.elim_inr]; cases y j <;> rfl

theorem combine (x : Body t X a k) (y : Body t X a l)
    (p : Site Y b k) (q : Site Y b l) (u : p.Injects) (w : q.Injects) :
    ((p.joint q).keep X a).comp ((first l x).pos.joint (second k y).pos) =
    (realize x p u).pos.joint (realize y q w).pos := by
  unfold Positions.comp Positions.joint
  congr 1
  · exact combineMap p.pts q.pts x.pos.pts y.pos.pts
  · exact combineMap p.names q.names x.pos.names y.pos.names

theorem jointBody (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x : Body t X a k) (y : Body t X a l)
    (p : Site Y b k) (q : Site Y b l) (u : p.Injects) (w : q.Injects) :
    pair pickNulls d (extend addNulls n e ((p.joint q).read pickNulls h))
      (first l x) (second k y) =
    pair pickNulls d (extend addNulls n e h) (realize x p u) (realize y q w) := by
  unfold pair
  rw [through,combine x y p q u w]
  rfl

theorem jointEntry (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (same : V → V → Bool) (test : ∀ i, One (New n) (v i) → Bool)
    (body : ∀ i, Body t X a (v i)) (i j : V)
    (p : Site Y b (v i)) (q : Site Y b (v j)) (u : p.Injects) (w : q.Injects) :
    (compileNew (translate d) (translate e) same test body).cmp i j
      ((p.joint q).read pickMatrix (translate h)) =
    pair pickNulls d (extend addNulls n e h)
      (realize (body i) p u) (realize (body j) q w) := by
  rw [← read]
  exact (opening d e _ (first _ (body i)) (second _ (body j))).trans
    (jointBody d e h _ _ p q u w)

#print axioms bodyCheck
#print axioms combine
#print axioms jointBody
#print axioms jointEntry
end BM4Lower
