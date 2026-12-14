import BM4Bind
import BM4Joint

/- A child and its caller share the original key order.
   Only the child uses keys at or above the caller's cut. -/
namespace BM4Open
open BM4Section BM4Transport BM4Placement BM4Bind BM4Rise BM4Names
open BM4Scan BM4CutWitness BM4Last BM4Supply
variable {A : Type} {n m a : Nat} {r s : RawBody}
variable {x : Tree A n Key} {y : Tree A m Key}

def ClosedAt (a : Nat) (s : RawBody) := (names a s).length = 0

theorem lower (z : ClosedAt a s) {i : Key} (hi : i ∈ names 0 s) :
    BM4Supply.lev i < a := by
  apply Nat.lt_of_not_ge; intro h
  have E := (member a s i).mpr ⟨hi,h⟩
  rw [List.length_eq_zero_iff.mp z] at E
  contradiction

theorem pairOrder (z : ClosedAt a s)
    (i : Key) (hi : i ∈ names 0 r ∨ i ∈ names 0 s)
    (j : Key) (hj : j ∈ names 0 r ∨ j ∈ names 0 s) :
    ord (cut a r i) (cut a r j) = compare i j := by
  rcases hi with h|h <;> rcases hj with k|k
  · exact faithful a i h j k
  · rw [cut,cut,ite_eq_left (lower z k)]
    split
    · rfl
    · rw [Std.OrientedOrd.eq_swap (a:=i) (b:=j),
        separated k h (Nat.lt_of_lt_of_le (lower z k) (by omega))]
      rfl
  · rw [cut,cut,ite_eq_left (lower z h)]
    split
    · rfl
    · exact (separated h k (Nat.lt_of_lt_of_le (lower z h) (by omega))).symm
  · rw [cut,cut,ite_eq_left (lower z h),ite_eq_left (lower z k)]
    rfl

theorem original (P : Rules) (e : Env A) (z : ClosedAt a s)
    (h : Exact r x) (g : Exact s y) :
    cmp P e n m ord (BM4Bind.body a r x) (act id m Sum.inl y) =
      cmp P e n m compare x y := by
  let Q := fun i => i ∈ names 0 r ∨ i ∈ names 0 s
  have E := localCmp P e compare ord (cut a r)
    ((h Q).mpr (fun _ t => Or.inl t)) ((g Q).mpr (fun _ t => Or.inr t))
    (pairOrder z)
  have f : act id m (cut a r) y = act id m (Sum.inl : Key → Pt) y := by
    apply actCongr id _ _ _ _ _ ((g (· ∈ names 0 s)).mpr (fun _ t => t))
    intro i hi
    simp [cut,lower z hi]
  rw [f] at E
  exact E


theorem openingIff (P : Rules) (e : Env A) {t : Head A n Key}
    (z : ClosedAt a s) (h : Exact r x) (g : Exact (A:=A) (n:=n+1) s (Sum.inr t : Tree A (n+1) Key))
    {u : MapN} (U : inc (names a r).length u) :
    BM4Section.opening P e compare n (act id n (place u) (BM4Bind.body a r x)) t ↔
      cmp P e n (n+1) compare x (.inr t) = .lt := by
  rw [finiteOpening P e compare n _ _ t (BM4Bind.full a h) u U]
  unfold BM4Section.opening
  exact Iff.of_eq (congrArg (fun o : Ordering => o = Ordering.lt) (original P e z h g))

def rawAt (p : Spot) := BM4Names.body p.w p.v

theorem callerClosed (p : Spot) : ClosedAt (lvl p) (rawAt p) := noRight p.w p.v

def nativeSign (p : Spot) := read p.w p.v true false

theorem guard {p : Spot} {c : Cuts (lvl p) a} {es name}
    (H : Built c p es) (used : name ∈ es.flatMap BM4Supply.used) (col : name.1 = a) :
    ∃ (v : Nat) (hv : v < p.w.length),
      caller p.w v = some p.v ∧ name.2 = nu p.w p.v v ∧
      compare (nativeSign (point p.good hv)) (nativeSign p) = .lt := by
  obtain ⟨v,hv,t,l,G⟩ := BM4Joint.recursiveGuard H used col
  have E := G (mat id id)
  rw [BM4Joint.allTables] at E
  change reads (nu p.w p.v v) (nu p.w p.v p.v) _ = .lt at E
  rw [independent] at E
  exact ⟨v,hv,t,l,E⟩



-- A reference can occur more than once. We need the symbol
-- at the caller's cut, not uniqueness of the source position.
theorem named {p : Spot} {c : Cuts (lvl p) a} {es name}
    (H : Built c p es) (used : name ∈ es.flatMap BM4Supply.used) (col : name.1 = a)
    (v : Nat) (hv : v < p.w.length) (E : name.2 = nu p.w p.v v) :
    compare (nativeSign (point p.good hv)) (nativeSign p) = .lt := by
  obtain ⟨j,_,_,F,G⟩ := guard H used col
  change compare (read p.w v true false) (read p.w p.v true false) = .lt
  rw [← independent p.w p.v v (mat id id),← E,F,independent]
  exact G

def Ground (A : Type) (n : Nat) (t : Head A n Key) : Tree A (n+1) Key := .inr t

-- Compute exactly the free points, dropping the locally
-- bound slots at each edge. Multiplicity is harmless.
def oldPoint {X : Type} : X ⊕ Nat → Option X
  | .inl x => some x
  | .inr _ => none

def points {A : Type} : (n : Nat) → {X : Type} → Tree A n X → List X
  | 0, _, x => [x]
  | _+1, _, .inl x => [x]
  | n+1, _, .inr t => t.labels ++
      t.kids.flatMap (fun z => (points n z.2).filterMap oldPoint)

theorem freePoints {X : Type} (n : Nat) (Q : X → Prop) (t : Tree A n X) :
    allOf Q t ↔ ∀ i ∈ points n t, Q i := by
  induction n generalizing X with
  | zero => change X at t; change Q t ↔ ∀ i ∈ ([t] : List X), Q i; simp
  | succ n ih =>
    cases t with
    | inl => simp [allOf,covers,points]
    | inr t =>
      have E (u : Tree A n (X ⊕ Nat)) :
          allOf (skip Q) u ↔ ∀ i ∈ (points n u).filterMap oldPoint, Q i := by
        rw [ih]
        constructor
        · intro H i h
          obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp h
          cases p with
          | inl j =>
            change some j = some i at e
            cases e
            exact H _ hp
          | inr => contradiction
        · intro H i h
          cases i with
          | inl j => exact H j (List.mem_filterMap.mpr ⟨_,h,rfl⟩)
          | inr => trivial
      unfold allOf at *
      simp only [covers,points,E,List.mem_append,List.mem_flatMap]
      constructor
      · rintro ⟨_,l,k⟩ i (h|⟨z,h,j⟩)
        · exact l _ h
        · exact k _ h _ j
      · exact fun H => ⟨fun _ _ => trivial,fun i h => H i (.inl h),
          fun z h i j => H i (.inr ⟨z,h,j⟩)⟩

def exactTest (p : Spot) (t : Tree A n Key) :=
  (points n t).all (fun i => (names 0 (rawAt p)).contains i) &&
    (names 0 (rawAt p)).all (fun i => (points n t).contains i)

theorem matchesIff (p : Spot) (t : Tree A n Key) :
    exactTest p t = true ↔ Exact (rawAt p) t := by
  simp only [exactTest,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · intro H Q
    rw [freePoints]
    exact ⟨fun h i hi => h i (H.2 i hi),fun h i hi => h i (H.1 i hi)⟩
  · intro h
    exact ⟨(freePoints n _ t).mp ((h _).mpr (fun _ z => z)),
      (h _).mp ((freePoints n _ t).mpr (fun _ z => z))⟩

-- No recursive admission, opening or comparison at a new cut
-- is postulated here. The comparison premise is at the old points.
def Model (P : Rules) (e : Env A) (a : Nat) :
    (n : Nat) → Spot → Tree A n Key → Prop
  | 0, _, _ => False
  | _+1, _, .inl _ => False
  | n+1, p, .inr t =>
    exactTest p (Ground A n t) = true ∧ candidate P e compare n t ∧
    ∃ (c : Cuts (lvl p) a) (es : List (Entry Name Key)), Built c p es ∧
    ∀ z ∈ t.kids, ∃ name ∈ es.flatMap BM4Supply.used,
      name.1 = a ∧ ∃ (v : Nat) (hv : v < p.w.length) (u : Tree A n Key),
        name.2 = nu p.w p.v v ∧
        z.1 = (names (lvl p) (BM4Names.body p.w v)).length ∧
        z.2 = BM4Bind.body (lvl p) (BM4Names.body p.w v) u ∧
        cmp P e n (n+1) compare u (Ground A n t) =
          compare (nativeSign (point p.good hv)) (nativeSign p) ∧
        Model P e a n (point p.good hv) u

theorem verify (P : Rules) (e : Env A) (a : Nat) (n : Nat) (p : Spot)
    (x : Tree A n Key) (H : Model P e a n p x) :
    Exact (rawAt p) x ∧ admitted P e n compare x := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | inl => contradiction
    | inr t =>
      obtain ⟨T,C,c,es,B,F⟩ := H
      have K := (matchesIff p (Ground A n t)).mp T
      have each (z) (hz : z ∈ t.kids) :
          fullBlock n z.1 z.2 ∧ admitted P e n ord z.2 ∧
          BM4Section.opening P e compare n z.2 t := by
        obtain ⟨name,m,i,v,hv,u,N,L,U,D,R⟩ := F z hz
        obtain ⟨k,h⟩ := ih _ u R
        rw [L,U]
        refine ⟨BM4Bind.full _ k,(BM4Bind.legal P e _ k).mpr h,?_⟩
        unfold BM4Section.opening
        exact (original P e (callerClosed p) k K).trans
          (D.trans (named B m i v hv N))
      exact ⟨K,fun z hz => ⟨(each z hz).1,(each z hz).2.1⟩,C,fun z hz => (each z hz).2.2⟩


-- A sufficient way to get the ordinary comparison used in Model.
theorem edgeFromTest (P : Rules) (e : Env A) (p q : Spot)
    (h : Exact (rawAt p) x) (g : Exact (rawAt q) y)
    (ok : BM4Placement.test P e compare
      (BM4Bind.body 0 (rawAt p) x) (BM4Bind.body 0 (rawAt q) y)
      (BM4Joint.head p 0) (BM4Joint.head q 0) = true) :
    cmp P e n m compare x y = compare (nativeSign p) (nativeSign q) :=
  (BM4Bind.native P e h g ok).trans
    (BM4Names.packSign _ _ (readGood _ _ _ _) (readGood _ _ _ _))

namespace Boundary
def raw (i : Nat) : RawBody := [.exit 0 i []]
def tree (i : Nat) := leaf Unit 1 ([[[i]]] : List Key)
def book : Book := fun _ => [wire 0]
def P := rules 0 book
def e := BM4Section.Example.emptyEnv

theorem support (i : Nat) : Exact (raw i) (tree i) := by
  intro Q
  have E : names 0 (raw i) = [[[i]]] := by
    change places [[ [i] ]] = _
    simp [places,unique]
  rw [E]
  simp [allOf,tree,leaf,covers]

theorem failsWithoutClosure :
    Exact (raw 0) (tree 0) ∧ Exact (raw 1) (tree 1) ∧
    admitted P e 1 compare (tree 0) ∧ admitted P e 1 compare (tree 1) ∧
    ¬ ClosedAt 0 (raw 1) ∧
    cmp P e 1 1 compare (tree 0) (tree 1) = .lt ∧
    cmp P e 1 1 ord (BM4Bind.body 0 (raw 0) (tree 0))
      (act id 1 Sum.inl (tree 1)) = .gt := by
  have ok (i : Nat) : admitted P e 1 compare (tree i) :=
    BM4Branch.leafAdmitted 0 book e compare 1 [[[i]]] rfl (by simp)
  refine ⟨support 0,support 1,ok 0,ok 1,?_⟩
  unfold ClosedAt
  decide +kernel

end Boundary
#print axioms openingIff
#print axioms verify
#print axioms edgeFromTest
#print axioms Boundary.failsWithoutClosure


#print axioms matchesIff
end BM4Open
