import PtyxLift

/- Codex, with access from an OpenAI grant.
   Paper II, Section 7. Keep the first-occurrence Shape.
   Use a separate enumeration for the finite fragment
   passed to the body. The comparison on names can use
   arity and the sign on identical arguments. -/
namespace PtyxTwo.Reindex
open StructuredPlaces
variable {I J E F C : Type}

/-- An injective numbering of precisely the used names. -/
structure Names (x : I → E) where
  size : Nat
  name : Fin size → E
  inj : Function.Injective name
  slot : I → Fin size
  read : name ∘ slot = x
  used : ∀ k, ∃ i, slot i = k

def first {l : Listing I} (z : Record l E) : Names (read z) :=
  ⟨_, z.name, z.inj, z.shape.slot, rfl, coversSlot z.shape⟩

variable {x : I → E} {y : J → E}

theorem permute (a b : Names x) :
    ∃ (p : Fin a.size → Fin b.size) (q : Fin b.size → Fin a.size),
      Function.LeftInverse q p ∧ Function.LeftInverse p q ∧
      b.name ∘ p = a.name ∧ a.name ∘ q = b.name ∧
      p ∘ a.slot = b.slot ∧ q ∘ b.slot = a.slot := by
  have cover (u v : Names x) : Covered u.name v.name := by
    intro k
    obtain ⟨i,rfl⟩ := v.used k
    exact ⟨u.slot i,congrFun (u.read.trans v.read.symm) i⟩
  obtain ⟨p,hp⟩ := tuple _ _ (cover b a)
  obtain ⟨q,hq⟩ := tuple _ _ (cover a b)
  exact ⟨p,q,fun i => a.inj ((congrFun hq (p i)).trans (congrFun hp i)),
    fun j => b.inj ((congrFun hp (q j)).trans (congrFun hq j)),
    hp,hq,funext fun i => b.inj ((congrFun hp (a.slot i)).trans
      (congrFun (a.read.trans b.read.symm) i)),
    funext fun i => a.inj ((congrFun hq (b.slot i)).trans
      (congrFun (b.read.trans a.read.symm) i))⟩

variable [DecidableEq E]

theorem single (D : Fragment E C) (a : Names x) :
    pull (discrete (restrict D a.name)) a.slot = induce D x := by
  rw [← (match_iff D a.name _).mpr ⟨a.inj,rfl⟩,pull_induce,a.read]

-- The two supports can overlap. Keep all cross equalities.
theorem both (D : Fragment E C) (a : Names x) (b : Names y) :
    pull (induce D (Sum.elim a.name b.name)) (Sum.map a.slot b.slot) =
      induce D (Sum.elim x y) := by
  rw [pull_induce]
  apply congrArg (induce D)
  funext i
  cases i with
  | inl j => exact congrFun a.read j
  | inr j => exact congrFun b.read j

def sorted (le : E → E → Bool) (l : Listing I) (x : I → E) :=
  (names l x).mergeSort le

theorem mem (le : E → E → Bool) (l : Listing I) (x : I → E) (a : E) :
    a ∈ sorted le l x ↔ ∃ i, x i = a := by
  rw [sorted,(List.mergeSort_perm _ _).mem_iff,names,
    BM4Table.distinctMem,List.mem_map]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨i,l.covers i,h⟩⟩

theorem nodup (le : E → E → Bool) (l : Listing I) (x : I → E) :
    (sorted le l x).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (BM4Table.distinctNodup _)

def number (le : E → E → Bool) (l : Listing I) (x : I → E) : Names x := by
  let s := sorted le l x
  let r : I → Fin s.length := fun i => ⟨s.idxOf (x i),
    List.idxOf_lt_length_of_mem ((mem le l x _).mpr ⟨i,rfl⟩)⟩
  have inj : Function.Injective s.get :=
    fun {i j} h => Fin.ext (((nodup le l x).getElem_inj
      (hi:=i.isLt) (hj:=j.isLt)).mp h)
  have eq : s.get ∘ r = x := funext fun i => List.getElem_idxOf (r i).isLt
  refine ⟨_,s.get,inj,r,eq,?_⟩
  intro k
  obtain ⟨i,h⟩ := (mem le l x (s.get k)).mp (List.get_mem s k)
  exact ⟨i,inj ((congrFun eq i).trans h)⟩

private theorem orderedUnique (le : E → E → Bool)
    (anti : ∀ a b, le a b → le b a → a = b)
    (u v : List E) (hu : u.Nodup) (hv : v.Nodup)
    (su : u.Pairwise (fun a b => le a b = true))
    (sv : v.Pairwise (fun a b => le a b = true))
    (h : ∀ a, a ∈ u ↔ a ∈ v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs => exact False.elim (List.not_mem_nil ((h b).mpr (List.mem_cons_self ..)))
  | cons a u ih =>
    cases v with
    | nil => exact False.elim (List.not_mem_nil ((h a).mp (List.mem_cons_self ..)))
    | cons b v =>
      obtain ⟨ha,du⟩ := List.nodup_cons.mp hu
      obtain ⟨hb,dv⟩ := List.nodup_cons.mp hv
      obtain ⟨lu,tu⟩ := List.pairwise_cons.mp su
      obtain ⟨lv,tv⟩ := List.pairwise_cons.mp sv
      have e : a = b := by
        rcases List.mem_cons.mp ((h a).mp (List.mem_cons_self ..)) with e|av
        · exact e
        rcases List.mem_cons.mp ((h b).mpr (List.mem_cons_self ..)) with e|bu
        · exact e.symm
        exact anti a b (lu b bu) (lv a av)
      subst b
      apply congrArg (List.cons a)
      apply ih v du dv tu tv
      intro c
      by_cases eq : c = a
      · subst c
        exact iff_of_false ha hb
      simpa only [List.mem_cons,eq,false_or] using h c

theorem canonical (le : E → E → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true)
    (anti : ∀ a b, le a b → le b a → a = b)
    (l : Listing I) (m : Listing J)
    (h : ∀ a, (∃ i, x i = a) ↔ ∃ j, y j = a) :
    sorted le l x = sorted le m y := by
  apply orderedUnique le anti _ _ (nodup le l x) (nodup le m y)
    (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _)
  intro a
  rw [mem,mem,h]

/-- For equal arities, tie reads the non-strict sign
    on the common increasing argument tuple. -/
def byArity (D : Fragment E C) (tie : Nat → C → Bool) (a b : E) : Bool :=
  if D.ar a = D.ar b then tie (D.ar a) (D.table a b)
  else decide (D.ar a < D.ar b)

theorem natural [DecidableEq F] {D : Fragment E C} {D' : Fragment F C}
    (g : Renaming D D') (tie : Nat → C → Bool) (l : Listing I) (x : I → E) :
    (sorted (byArity D tie) l x).map g.map =
      sorted (byArity D' tie) l (g.map ∘ x) := by
  have changeOrder (a b : E) :
      byArity D tie a b = byArity D' tie (g.map a) (g.map b) := by
    exact congrArg (fun T => byArity T tie a b) g.keep.symm
  rw [sorted,sorted,List.map_mergeSort (s:=byArity D' tie)
    (fun a _ b _ => changeOrder a b),names,names,← List.map_map,
    BM4Table.distinctMap _ g.inj]

variable {S X : Type} {Q : Rules S C} {o : OrderedPlaces.Order X}
  {D : Fragment E C}

theorem accepts (u : Raw Q o D) (a : Names u.ids) :
    Q.test u.tag (matrix o u.pts)
      (pull (discrete (restrict D a.name)) a.slot) = true := by
  rw [single]
  exact u.accepts

theorem comparison (u v : Raw Q o D) (a : Names u.ids) (b : Names v.ids) :
    Q.cmp u.tag v.tag (matrix o (Sum.elim u.pts v.pts))
      (pull (induce D (Sum.elim a.name b.name)) (Sum.map a.slot b.slot)) =
      rawSign u v := by
  rw [both]
  rfl

theorem sortedSign (u v : App Q o D) (tie : Nat → C → Bool) :
    let a := number (byArity D tie) (Q.ids u.sym.tag) (expand u).ids
    let b := number (byArity D tie) (Q.ids v.sym.tag) (expand v).ids
    Q.cmp u.sym.tag v.sym.tag (matrix o (Sum.elim (expand u).pts (expand v).pts))
      (pull (induce D (Sum.elim a.name b.name)) (Sum.map a.slot b.slot)) =
      sign u v := by
  dsimp only
  rw [expandSign]
  exact comparison (expand u) (expand v) _ _

/-- Require laws of the opaque table type C only for
    comparison on identical arguments at one arity. -/
structure TieOrder (D : Fragment E C) (tie : Nat → C → Bool) : Prop where
  trans : ∀ a b c, D.ar a = D.ar b → D.ar b = D.ar c →
    tie (D.ar a) (D.table a b) → tie (D.ar b) (D.table b c) →
    tie (D.ar a) (D.table a c)
  total : ∀ a b, D.ar a = D.ar b →
    (tie (D.ar a) (D.table a b) || tie (D.ar b) (D.table b a)) = true
  anti : ∀ a b, D.ar a = D.ar b →
    tie (D.ar a) (D.table a b) → tie (D.ar b) (D.table b a) → a = b

private theorem sortedFilter (le : E → E → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true)
    (anti : ∀ a b, le a b → le b a → a = b)
    (l : Listing I) (m : Listing J)
    (h : ∀ i, ∃ j, y j = x i) :
    sorted le l x = (sorted le m y).filter (sorted le l x).contains := by
  apply orderedUnique le anti _ _ (nodup le l x)
    ((nodup le m y).sublist List.filter_sublist)
    (List.pairwise_mergeSort trans total _)
    (List.Pairwise.filter _ (List.pairwise_mergeSort trans total _))
  intro a
  rw [List.mem_filter,List.contains_iff_mem,mem,mem]
  exact ⟨fun ⟨i,e⟩ => ⟨e ▸ h i, i,e⟩, And.right⟩

theorem byArityFilter {tie : Nat → C → Bool}
    (t : TieOrder D tie) (l : Listing I) (m : Listing J)
    (h : ∀ i, ∃ j, y j = x i) :
    sorted (byArity D tie) l x = (sorted (byArity D tie) m y).filter
      (sorted (byArity D tie) l x).contains := by
  have bound (a b : E) (e : byArity D tie a b) : D.ar a ≤ D.ar b := by
    unfold byArity at e
    split at e
    · omega
    exact Nat.le_of_lt (of_decide_eq_true e)
  refine sortedFilter _ ?_ ?_ ?_ l m h
  · intro a b c ab bc
    have i := bound a b ab
    have j := bound b c bc
    by_cases e : D.ar a = D.ar c
    · have f : D.ar a = D.ar b := by omega
      have g : D.ar b = D.ar c := by omega
      rw [byArity,ite_eq_left f] at ab
      rw [byArity,ite_eq_left g] at bc
      rw [byArity,ite_eq_left e]
      exact t.trans a b c f g ab bc
    rw [byArity,ite_eq_right e,decide_eq_true_eq]
    omega
  · intro a b
    by_cases e : D.ar a = D.ar b
    · rw [byArity,ite_eq_left e,byArity,ite_eq_left e.symm]
      exact t.total a b e
    rw [byArity,ite_eq_right e,byArity,ite_eq_right (Ne.symm e),Bool.or_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  · intro a b ab ba
    have e := Nat.le_antisymm (bound a b ab) (bound b a ba)
    rw [byArity,ite_eq_left e] at ab
    rw [byArity,ite_eq_left e.symm] at ba
    exact t.anti a b e ab ba

theorem byArityCanonical {tie : Nat → C → Bool}
    (t : TieOrder D tie) (l : Listing I) (m : Listing J)
    (h : ∀ a, (∃ i, x i = a) ↔ ∃ j, y j = a) :
    sorted (byArity D tie) l x = sorted (byArity D tie) m y := by
  refine (byArityFilter t l m (x:=x) (y:=y)
    (fun i => (h (x i)).mp ⟨i,rfl⟩)).trans ?_
  apply List.filter_eq_self.mpr
  intro a
  rw [List.contains_iff_mem,mem,mem]
  exact (h a).mpr

#print axioms byArityFilter
#print axioms byArityCanonical
#print axioms permute
#print axioms number
#print axioms canonical
#print axioms natural
#print axioms accepts
#print axioms sortedSign
end PtyxTwo.Reindex
