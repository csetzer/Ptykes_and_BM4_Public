import BM4Section

/- The positive last colour. Finite lists over B + L + H.
All lookups used in a well-shaped record have finite domains.
No recursive J symbol occurs at this colour. -/
namespace BM4Last
open Std BM4Names BM4Transport BM4Section BM4CutWitness BM4Rise

-- Number a joint placement directly from its comparison matrix.
-- Counting occurrences can leave gaps after an overlap.
def domain (a b : Nat) : List Place :=
  (List.range a).map Sum.inl ++ (List.range b).map Sum.inr

def rank (a b : Nat) (M : Matrix) (x : Place) :=
  (domain a b).countP (fun z => M z x == .lt)

theorem countMono (l : List α) (p q : α → Bool)
    (h : ∀ i ∈ l, p i = true → q i = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have k := ih (fun i hi => h i (by simp [hi]))
    have m := h a (by simp)
    rw [List.countP_cons,List.countP_cons]
    split <;> split <;> first | omega | grind

theorem countStrict (l : List α) (p q : α → Bool)
    (h : ∀ i ∈ l, p i = true → q i = true)
    (x : α) (hx : x ∈ l) (hp : p x = false) (hq : q x = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have k : ∀ i ∈ l, p i = true → q i = true := fun i hi => h i (by simp [hi])
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst a
      simp [hp,hq,Nat.lt_succ_of_le (countMono l p q k)]
    · have r := ih k e
      have m := h a (by simp)
      split <;> split <;> first | omega | grind

theorem transKey {x y z : Key} (l : compare x y = .lt) (r : compare y z = .lt) :
    compare x z = .lt := by
  have b := TransOrd.isLE_trans (a:=x) (b:=y) (c:=z)
    (by rw [l];rfl) (by rw [r];rfl)
  cases e : compare x z with
  | lt => rfl
  | gt => rw [e] at b; contradiction
  | eq =>
    obtain rfl := LawfulEqOrd.compare_eq_iff_eq.mp e
    rw [OrientedOrd.eq_swap,l] at r
    contradiction

def models (a b : Nat) (M : Matrix) (k : Place → Key) :=
  ∀ i ∈ domain a b, ∀ j ∈ domain a b, M i j = compare (k i) (k j)

theorem ranked {a b : Nat} {M : Matrix} {k : Place → Key}
    (h : models a b M k) (x y : Place) (hx : x ∈ domain a b) (hy : y ∈ domain a b) :
    compare (rank a b M x) (rank a b M y) = compare (k x) (k y) := by
  have lt (i j : Place) (hi : i ∈ domain a b) (hj : j ∈ domain a b)
      (l : compare (k i) (k j) = .lt) : rank a b M i < rank a b M j := by
    refine countStrict _ _ _ ?_ i hi ?_ ?_
    · intro z hz
      simp only [beq_iff_eq,h z hz i hi,h z hz j hj]
      exact fun e => transKey e l
    · simp [h i hi i hi]
    · simp [h i hi j hj,l]
  cases e : compare (k x) (k y) with
  | lt => exact Nat.compare_eq_lt.mpr (lt x y hx hy e)
  | gt =>
    apply Nat.compare_eq_gt.mpr
    apply lt y x hy hx
    rw [OrientedOrd.eq_swap,e]; rfl
  | eq =>
    apply LawfulEqOrd.compare_eq_iff_eq.mpr
    apply List.countP_congr
    intro z hz
    rw [h z hz x hx,h z hz y hy,LawfulEqOrd.compare_eq_iff_eq.mp e]

def numbered (a b : Nat) (M : Matrix) : Matrix := fun x y =>
  compare (rank a b M x) (rank a b M y)

theorem keyModels (x y : Call) (hx : x.values.length = x.head.arity)
    (hy : y.values.length = y.head.arity) :
    models x.head.arity y.head.arity (diagramOf compare x.values y.values)
      (Sum.elim (atKey x.values) (atKey y.values)) := by
  rw [← hx,← hy]
  intro i hi j hj
  have inside (p : Place) (hp : p ∈ domain x.values.length y.values.length) :
      entryAt x.values y.values p =
        some (Sum.elim (atKey x.values) (atKey y.values) p) := by
    cases p <;> simp [domain] at hp <;>
      simp [entryAt,atKey,List.getElem?_eq_getElem hp]
  simp [diagramOf,inside i hi,inside j hj]

theorem rankCall (x y : Call) (rx : ready x) (ry : ready y)
    (hx : x.values.length = x.head.arity) (hy : y.values.length = y.head.arity) :
    reads x.head y.head (numbered x.head.arity y.head.arity
      (diagramOf compare x.values y.values)) = compareCalls x y := by
  apply onLists
  intro i hi j hj
  apply ranked (keyModels x y hx hy)
  · simp [domain,← hx,rx i hi]
  · simp [domain,← hy,ry j hj]

-- A wiring specifies which old (left) or current (right)
-- place is used. There is a separate list of current ordinal
-- places and a list of current generator places.
abbrev Entry (S X : Type) := X ⊕ (Low S X ⊕ High S X)
abbrev Wire := Entry Place Place
abbrev Book := Nat → List Wire

def order (p : Family S X) : Cmp (Entry S X) :=
  sumCmp p.ord (sumCmp (lowCmp p) (highCmp p))

def legal (p : Family S X) (r : Nat) : Entry S X → Prop
  | .inl x => p.block x ≤ r
  | .inr (.inl l) => lowOk p r l
  | .inr (.inr h) => highOk p r h

def allowed (p : Family S X) (r : Nat) (l : List (Entry S X)) :=
  (∀ a ∈ l, legal p r a) ∧ l.Pairwise (fun a b => order p a b ≠ .lt)

def liftEntry (f : S → T) (g : X → Y) : Entry S X → Entry T Y :=
  Sum.map g (Sum.map (liftApp f g) (raiseHigh f g))

theorem orderMap {p : Family S X} {q : Family T Y} {f : S → T} {g : X → Y}
    (h : Emb p q f g) : carries (order p) (order q) (liftEntry f g) := by
  rintro (x|x|x) (y|y|y) <;> first | rfl | exact h.ord _ _ | exact lowMap h _ _ | exact highMap h _ _

theorem legalMap {p : Family S X} {q : Family T Y} {f : S → T} {g : X → Y}
    (h : Emb p q f g) (r : Nat) (x : Entry S X) :
    legal q r (liftEntry f g x) ↔ legal p r x := by
  rcases x with (a|a|a)
  · simp [legal,liftEntry,h.tag]
  · exact lowReflect h r a
  · exact highReflect h r a

theorem allowedMap {p : Family S X} {q : Family T Y} {f : S → T} {g : X → Y}
    (h : Emb p q f g) (r : Nat) (l : List (Entry S X)) :
    allowed q r (l.map (liftEntry f g)) ↔ allowed p r l := by
  simp only [allowed,List.forall_mem_map,List.pairwise_map,legalMap h,orderMap h _ _]

def signList (p : Family S X) := List.compareLex (order p)
theorem signMap {p : Family S X} {q : Family T Y} {f : S → T} {g : X → Y}
    (h : Emb p q f g) (l k : List (Entry S X)) :
    signList q (l.map (liftEntry f g)) (k.map (liftEntry f g)) = signList p l k := by
  unfold signList
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | nil => rfl
    | cons b k =>
      rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,
        List.compareLex_cons_cons,orderMap h a b,ih]

-- A two-sided lookup. False denotes the first head.
structure Pair where
  left : View
  right : View
  lr : Cross
  rl : Cross

def side (w : Pair) (s : Bool) := if s then w.right else w.left
def rect (w : Pair) : Bool → Bool → Cross
  | false,false => w.left.own
  | false,true => w.lr
  | true,false => w.rl
  | true,true => w.right.own

abbrev Ref := Bool × Place
def lookup (x : List (List α)) (i j : Nat) (d : α) := ((x[i]?.getD [])[j]?).getD d
def descriptor (v : View) (j : Nat) := (v.old[j]?).getD (0,0)

def block (r : Nat) (w : Pair) (x : Ref) :=
  match x.2 with
  | .inl j => (descriptor (side w x.1) j).1 / 2
  | .inr _ => r

def arity (w : Pair) (x : Ref) :=
  match x.2 with
  | .inl j => (descriptor (side w x.1) j).2
  | .inr j => ((side w x.1).arities[j]?).getD 0

def sameOrd (w : Pair) (x y : Ref) :=
  let c := rect w x.1 y.1
  match x.2,y.2 with
  | .inl i,.inl j => lookup c.earlier i j (fun _ => .eq) (fun _ _ => .eq)
  | .inr i,.inr j => lookup c.ords i j .eq
  | .inl _,.inr _ => Ordering.lt
  | .inr _,.inl _ => Ordering.gt

def sameGen (w : Pair) (x y : Ref) (M : Matrix) :=
  let c := rect w x.1 y.1
  match x.2,y.2 with
  | .inl i,.inl j => lookup c.earlier i j (fun _ => .eq) M
  | .inr i,.inr j =>
    let k := rank (arity w x) (arity w y) M
    lookup c.bodies i j (fun _ _ => .eq) (k ∘ Sum.inl) (k ∘ Sum.inr)
  | .inl _,.inr _ => Ordering.lt
  | .inr _,.inl _ => Ordering.gt

def family (r : Nat) (w : Pair) : Family Ref Ref :=
  ⟨⟨arity w,fun x y M => (compare (block r w x) (block r w y)).then (sameGen w x y M)⟩,
   fun x y => (compare (block r w x) (block r w y)).then (sameOrd w x y),
   block r w,block r w⟩

def expand (book : Book) (w : Pair) (s : Bool) :=
  (book (side w s).tag).map (liftEntry (Prod.mk s) (Prod.mk s))

def compareHeads (r : Nat) (book : Book) (v u : View) (l k : Cross) :=
  let w : Pair := ⟨v,u,l,k⟩
  signList (family r w) (expand book w false) (expand book w true)

-- Explicit Boolean tests. Old descriptors are even for
-- generators, odd for ordinals. Never accept a missing place.
def refsLow (l : Low Place Place) : List (Bool × Place) :=
  (true,l.sym) :: l.vals.map (Prod.mk false)
def refsArg : Place ⊕ Low Place Place → List (Bool × Place)
  | .inl x => [(false,x)]
  | .inr l => refsLow l
def refs : Wire → List (Bool × Place)
  | .inl x => [(false,x)]
  | .inr (.inl l) => refsLow l
  | .inr (.inr h) => (true,h.sym) :: h.vals.flatMap refsArg

def definedAt (r : Nat) (v : View) : Bool × Place → Bool
  | (gen,.inl j) =>
    let k := (descriptor v j).1
    decide (j < v.old.length ∧ k / 2 < r) && (gen == (k % 2 == 0))
  | (true,.inr j) => decide (j < v.arities.length)
  | (false,.inr j) => decide (j < v.own.ords.length)

def shape (r : Nat) (v : View) (ws : List Wire) :=
  let names := ws.flatMap refs
  names.all (definedAt r v) &&
  (List.range v.old.length).all (fun i => names.any (fun x => x.2 == .inl i)) &&
  (List.range v.arities.length).all (fun i => names.contains (true,.inr i)) &&
  (List.range v.own.ords.length).all (fun i => names.contains (false,.inr i)) &&
  (List.range v.arities.length).all (fun i => (List.range i).all fun j =>
    v.arities[i]? != v.arities[j]? ||
    lookup v.own.bodies i j (fun _ _ => .eq) id id != .eq)

def testApp (p : Tables S) (c : Cmp X) (x : App S X) :=
  decide (x.vals.length = p.arity x.sym ∧ x.vals.Pairwise (fun a b => c a b = .lt))
def testLow (p : Family S X) (r : Nat) (l : Low S X) :=
  decide (p.gen l.sym ≤ r) && testApp p.tab p.ord l &&
    l.vals.all (fun x => decide (p.gen l.sym < p.block x ∧ p.block x ≤ r))
def testArg (p : Family S X) (r : Nat) (s : S) : X ⊕ Low S X → Bool
  | .inl x => decide (p.gen s < p.block x ∧ p.block x ≤ r)
  | .inr l => testLow p r l
def test (p : Family S X) (r : Nat) : Entry S X → Bool
  | .inl x => decide (p.block x ≤ r)
  | .inr (.inl l) => testLow p r l
  | .inr (.inr h) =>
    decide (p.gen h.sym ≤ r) && testApp p.tab (highArgs p) h &&
      h.vals.all (testArg p r h.sym)

theorem lowTest (p : Family S X) (r : Nat) (l : Low S X) :
    testLow p r l = true ↔ lowOk p r l := by
  simp [testLow,testApp,lowOk,okApp,later,and_assoc]

theorem testIff (p : Family S X) (r : Nat) (x : Entry S X) :
    test p r x = true ↔ legal p r x := by
  rcases x with (a|a|a)
  · simp [test,legal]
  · exact lowTest p r a
  · have e (z : X ⊕ Low S X) : testArg p r a.sym z = true ↔ argOk p r a.sym z := by
      cases z <;> simp [testArg,argOk,later,lowTest]
    simp [test,testApp,legal,highOk,okApp,and_assoc,e]

def selfPair (v : View) : Pair := ⟨v,v,v.own,v.own⟩
def check (r : Nat) (book : Book) (v : View) :=
  let w := selfPair v
  let l := expand book w false
  let p := family r w
  shape r v (book v.tag) && l.all (test p r) &&
    decide (l.Pairwise (fun a b => order p a b ≠ .lt))

def rules (r : Nat) (book : Book) : Rules := ⟨check r book,compareHeads r book⟩

theorem checks (r : Nat) (book : Book) (v : View) :
    (rules r book).check v = true ↔
      shape r v (book v.tag) = true ∧
      allowed (family r (selfPair v)) r (expand book (selfPair v) false) := by
  simp [rules,check,allowed,and_assoc,testIff]

-- A tree may come from either word. Its key is the root level
-- and colour followed by the unnormalized child forest.
structure Spot where
  w : Word
  v : Nat
  mode : Bool
  good : accepted w mode = true
  inside : v < w.length

def lvl (x : Spot) := level x.w x.v
def col (x : Spot) := colour x.w x.v
def native (x : Spot) := key (level x.w) (colour x.w) (x.v,children x.w x.v)
def call (a b : Nat) (x : Spot) := localCall x.w a b x.v

theorem originalKey (x y : Spot) :
    compare (native x) (native y) =
      compare (read x.w x.v false false) (read y.w y.v false false) := by
  rw [originalRead (x.v,children x.w x.v) (complete x.good x.v x.inside),
      originalRead (y.v,children y.w y.v) (complete y.good y.v y.inside)]
  simp [native,key,pre,flat,Ordering.then_assoc]

def step (b : Nat) (x : Spot) := lvl x = b ∨ lvl x = b+1
theorem callSign {a b : Nat} (ab : a ≤ b) {x y : Spot} (hx : step b x) (hy : step b y)
    (e : lvl x = lvl y) :
    compareCalls (call a b x) (call a b y) = compare (native x) (native y) := by
  unfold call
  rw [assembledSign x.good y.good _ _ _ _ _ ab ab
    x.inside y.inside hx hy,originalKey,normRead,normRead]
  change level x.w x.v = level y.w y.v at e
  rw [e,equalBase,flatRead,flatRead]

theorem rootSign {x y : Spot} (e : lvl x = lvl y) (d : col x ≠ col y) :
    compare (native x) (native y) = compare (col x) (col y) := by
  unfold lvl at e
  unfold col at *
  have ne := mt LawfulEqOrd.compare_eq_iff_eq.mp d
  simp [native,key,e,List.compare_cons_cons]
  cases h : compare (colour x.w x.v) (colour y.w y.v) <;> simp_all

theorem earlierRoot {x y : Spot} (h : lvl x < lvl y) :
    compare (native x) (native y) = .lt := below _ _ _ _ h

-- The two interfaces to a generator name are its stored
-- matrix table and its comparison on formal placements.
def fits (s : Symbol) (xs : List Key) :=
  xs.length = s.arity ∧ xs.Pairwise (fun a b => compare a b = .lt)

structure Meaning (p : Family S X) where
  old : X → Key
  name : S → Symbol
  cut : Nat → Nat
  label : X → Prop
  gen : S → Prop
  ord : ∀ x y, label x → label y → p.ord x y = compare (old x) (old y)
  tag : ∀ s t, p.gen s ≠ p.gen t → ∀ M,
    p.tab.entry s t M = compare (p.gen s) (p.gen t)
  entry : ∀ s t, gen s → gen t → p.gen s = p.gen t →
    ∀ xs ys, fits (name s) xs → fits (name t) ys →
    let M := diagramOf compare xs ys
    p.tab.entry s t M = reads (name s) (name t) M ∨
    p.tab.entry s t M = reads (name s) (name t)
        (numbered (name s).arity (name t).arity M)

variable {p : Family S X} (d : Meaning p)

structure Named (b : Nat) (s : S) (x : Spot) : Prop where
  ok : d.gen s
  le : d.cut (p.gen s) ≤ b
  colour : p.gen s = col x
  head : d.name s = (call (d.cut (p.gen s)) b x).head

theorem tableSign {s t : S} {x y : Spot} {b : Nat}
    (l : Named d b s x) (r : Named d b t y)
    (hx : step b x) (hy : step b y) (e : lvl x = lvl y)
    (M : Matrix) (hm : M = diagramOf compare (call (d.cut (p.gen s)) b x).values (call (d.cut (p.gen t)) b y).values) :
    p.tab.entry s t M = compare (native x) (native y) := by
  by_cases h : p.gen s = p.gen t
  · have rh := r.head
    rw [← h] at rh hm
    have rx := isReady x.good _ b x.v l.le x.inside hx
    have ry := isReady y.good _ b y.v l.le y.inside hy
    have ax := (callOk x.good _ b x.v l.le x.inside hx).1
    have ay := (callOk y.good _ b y.v l.le y.inside hy).1
    rw [hm,← callSign l.le hx hy e]
    have fx : fits (d.name s) (call (d.cut (p.gen s)) b x).values := by
      rw [l.head]
      exact callOk x.good _ b x.v l.le x.inside hx
    have fy : fits (d.name t) (call (d.cut (p.gen s)) b y).values := by
      rw [rh]
      exact callOk y.good _ b y.v l.le y.inside hy
    rcases d.entry s t l.ok r.ok h _ _ fx fy with a|a
    · rw [a,l.head,rh]
      exact bridge _ _ rx ry
    · rw [a,l.head,rh]
      exact rankCall _ _ rx ry ax ay
  · rw [d.tag s t h,l.colour,r.colour,rootSign e (by simpa [l.colour,r.colour] using h)]


inductive Together (R : A → B → Prop) : List A → List B → Prop
  | nil : Together R [] []
  | cons {x y xs ys} : R x y → Together R xs ys → Together R (x::xs) (y::ys)

theorem atIndex {R : A → B → Prop} {xs ys} (h : Together R xs ys) (i : Nat) :
    Option.Rel R xs[i]? ys[i]? := by
  induction h generalizing i with
  | nil => simp
  | cons a _ ih =>
    cases i with
    | zero => exact .some a
    | succ i => exact ih i

theorem jointDiagram {R : A → Key → Prop} {xs ys us vs} (c : Cmp A)
    (sig : ∀ {i j a b}, R i a → R j b → c i j = compare a b)
    (l : Together R xs us) (r : Together R ys vs) :
    diagramOf c xs ys = diagramOf compare us vs := by
  have E (i : Place) : Option.Rel R (entryAt xs ys i) (entryAt us vs i) := by
    cases i with
    | inl i => exact atIndex l i
    | inr i => exact atIndex r i
  funext i j
  unfold diagramOf
  generalize hx : entryAt xs ys i = x
  generalize hy : entryAt xs ys j = y
  generalize ha : entryAt us vs i = a
  generalize hb : entryAt us vs j = b
  have hi := E i
  have hj := E j
  rw [hx,ha] at hi
  rw [hy,hb] at hj
  cases hi <;> cases hj <;> first | rfl | exact sig (by assumption) (by assumption)

def OldAt (b : Nat) (i : X) (k : Key) :=
  d.label i ∧ d.old i = k ∧ ∃ x, lvl x < b ∧ native x = k

structure LowAt (b : Nat) (l : Low S X) (x : Spot) : Prop where
  level : lvl x = b
  symbol : Named d b l.sym x
  args : Together (OldAt d b) l.vals (call (d.cut (p.gen l.sym)) b x).values

theorem oldSign {b : Nat} {i j : X} {x y : Key}
    (l : OldAt d b i x) (r : OldAt d b j y) : p.ord i j = compare x y := by
  rw [d.ord i j l.1 r.1,l.2.1,r.2.1]

theorem lowSign {b : Nat} {i j : Low S X} {x y : Spot}
    (l : LowAt d b i x) (r : LowAt d b j y) :
    lowCmp p i j = compare (native x) (native y) :=
  tableSign d l.symbol r.symbol (.inl l.level) (.inl r.level)
    (l.level.trans r.level.symm) _ (jointDiagram p.ord (oldSign d) l.args r.args)

def ArgAt (b : Nat) : X ⊕ Low S X → Key → Prop
  | .inl i,k => OldAt d b i k
  | .inr i,k => ∃ x, LowAt d b i x ∧ native x = k

theorem argSign {b : Nat} {i j : X ⊕ Low S X} {x y : Key}
    (l : ArgAt d b i x) (r : ArgAt d b j y) :
    highArgs p i j = compare x y := by
  cases i <;> cases j
  · exact oldSign d l r
  · obtain ⟨_,_,a,ha,rfl⟩ := l
    obtain ⟨z,hz,rfl⟩ := r
    exact (earlierRoot (show lvl a < lvl z by rw [hz.level]; exact ha)).symm
  · obtain ⟨a,ha,rfl⟩ := l
    obtain ⟨_,_,z,hz,rfl⟩ := r
    rw [OrientedOrd.eq_swap,earlierRoot (show lvl z < lvl a by rw [ha.level];exact hz)]
    rfl
  · obtain ⟨a,ha,rfl⟩ := l
    obtain ⟨z,hz,rfl⟩ := r
    exact lowSign d ha hz

structure HighAt (b : Nat) (l : High S X) (x : Spot) : Prop where
  level : lvl x = b+1
  symbol : Named d b l.sym x
  args : Together (ArgAt d b) l.vals (call (d.cut (p.gen l.sym)) b x).values

theorem highSign {b : Nat} {i j : High S X} {x y : Spot}
    (l : HighAt d b i x) (r : HighAt d b j y) :
    highCmp p i j = compare (native x) (native y) :=
  tableSign d l.symbol r.symbol (.inr l.level) (.inr r.level)
    (l.level.trans r.level.symm) _ (jointDiagram (highArgs p) (argSign d) l.args r.args)

def Denotes (b : Nat) : Entry S X → Spot → Prop
  | .inl i,x => d.label i ∧ d.old i = native x ∧ lvl x < b
  | .inr (.inl l),x => LowAt d b l x
  | .inr (.inr h),x => HighAt d b h x

theorem laterRoot {x y : Spot} (h : lvl y < lvl x) :
    compare (native x) (native y) = .gt := by
  rw [OrientedOrd.eq_swap,earlierRoot h];rfl

theorem entrySign {b : Nat} {i j : Entry S X} {x y : Spot}
    (l : Denotes d b i x) (r : Denotes d b j y) :
    order p i j = compare (native x) (native y) := by
  rcases i with (i|i|i) <;> rcases j with (j|j|j) <;> simp only [Denotes] at l r
  · exact (d.ord i j l.1 r.1).trans (by rw [l.2.1,r.2.1])
  · exact (earlierRoot (show lvl x < lvl y by rw [r.level];exact l.2.2)).symm
  · exact (earlierRoot (show lvl x < lvl y by rw [r.level];exact Nat.lt_succ_of_lt l.2.2)).symm
  · exact (laterRoot (show lvl y < lvl x by rw [l.level];exact r.2.2)).symm
  · exact lowSign d l r
  · exact (earlierRoot (show lvl x < lvl y by rw [l.level,r.level];omega)).symm
  · exact (laterRoot (show lvl y < lvl x by rw [l.level];exact Nat.lt_succ_of_lt r.2.2)).symm
  · exact (laterRoot (show lvl y < lvl x by rw [l.level,r.level];omega)).symm
  · exact highSign d l r

def treeOrder (x y : Spot) :=
  compare (read x.w x.v false false) (read y.w y.v false false)

theorem forestSign {b : Nat} {i j : List (Entry S X)} {xs ys : List Spot}
    (l : Together (Denotes d b) i xs) (r : Together (Denotes d b) j ys) :
    signList p i j = List.compareLex treeOrder xs ys := by
  unfold signList
  induction l generalizing j ys with
  | nil => cases r <;> rfl
  | cons a _ ih =>
    cases r with
    | nil => rfl
    | cons b t =>
      rw [List.compareLex_cons_cons,List.compareLex_cons_cons,entrySign d a b,
        originalKey,ih t]
      rfl

theorem forestSorted {b : Nat} {i : List (Entry S X)} {xs : List Spot}
    (l : Together (Denotes d b) i xs) :
    i.Pairwise (fun a z => order p a z ≠ .lt) ↔
      xs.Pairwise (fun a z => treeOrder a z ≠ .lt) := by
  have E {a x} (h : Denotes d b a x) {j ys} (k : Together (Denotes d b) j ys) :
      (∀ z ∈ j, order p a z ≠ .lt) ↔ (∀ w ∈ ys, treeOrder x w ≠ .lt) := by
    induction k with
    | nil => simp
    | cons e _ ih =>
      rw [List.forall_mem_cons,List.forall_mem_cons,ih,entrySign d h e,originalKey]
      rfl
  induction l with
  | nil => simp
  | cons e t ih => exact List.pairwise_cons.trans ((and_congr (E e t) ih).trans (List.pairwise_cons (R:=fun a z => treeOrder a z ≠ .lt)).symm)

theorem lastComparison (r : Nat) (book : Book) (pair : Pair) (b : Nat)
    (sem : Meaning (family r pair)) (xs ys : List Spot)
    (l : Together (Denotes sem b) (expand book pair false) xs)
    (k : Together (Denotes sem b) (expand book pair true) ys) :
    (rules r book).sign pair.left pair.right pair.lr pair.rl =
      List.compareLex treeOrder xs ys := forestSign sem l k

theorem lastCheck (r : Nat) (book : Book) (v : View) (b : Nat)
    (sem : Meaning (family r (selfPair v))) (xs : List Spot)
    (h : Together (Denotes sem b) (expand book (selfPair v) false) xs) :
    (rules r book).check v = true ↔
      shape r v (book v.tag) = true ∧
      (∀ x ∈ expand book (selfPair v) false, legal (family r (selfPair v)) r x) ∧
      xs.Pairwise (fun a z => treeOrder a z ≠ .lt) := by
  rw [checks,allowed,forestSorted sem h]



namespace Trial
def word (j : Nat) : Word :=
  [(0,0,0),(1,1,1),(2,2,1),(3,1,j),(2,2,0),(3,1,1),
   (2,1,1),(2,1,0),(2,0,0)]

set_option maxHeartbeats 4000000 in
theorem forests :
    accepted (word 0) true = true ∧ accepted (word 1) true = true ∧
    compare (read (word 0) 1 false false) (read (word 1) 1 false false) = .lt := by
  decide +kernel

-- Earlier input E_0. Only its nullary leaf and unary
-- rising symbol are needed. X_0 is empty.
def leaf : Symbol := ⟨0,[.node 0 0 0]⟩
def rising : Symbol := ⟨1,[.node 0 0 0,.slot 1 0]⟩
def base : Family Symbol Empty :=
  ⟨sectionTable,(fun x => nomatch x),fun _ => 0,fun _ => 0⟩

def point : Point base 0 :=
  ⟨⟨leaf,[]⟩,⟨Nat.le_refl _,⟨rfl,.nil⟩,by simp⟩⟩

def earlierLeaf : Low Place Place := ⟨.inl 0,[]⟩
def ownLeaf : Low Place Place := ⟨.inr 0,[]⟩

def layout : Book
  | 0 => []
  | 1 => [.inl (.inr 0)]
  | j+2 =>
    [.inr (.inr ⟨.inr 1,[.inr (if j = 0 then earlierLeaf else ownLeaf)]⟩),
     .inr (.inr ⟨.inl 1,[.inr ownLeaf]⟩),
     .inr (.inl ownLeaf),.inr (.inl earlierLeaf),.inl (.inr 0)]

def term (j : Nat) : Section base 0 2 :=
  .inr ⟨j+2,[.inl leaf,.inl rising],[point],
    [(0,.inr ⟨0,[],[],[]⟩),(1,.inr ⟨1,[],[.inr 0],[]⟩)]⟩

def P := rules 1 layout
def rootCompare (a b : Nat) :=
  cmp P (prior base) 2 2 (pointCmp base 0) (term a) (term b)

set_option maxHeartbeats 6000000 in
theorem agree : rootCompare 0 1 =
    compare (read (word 0) 1 false false) (read (word 1) 1 false false) := by
  rw [forests.2.2]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem acceptedTerms : BM4Section.valid P base 0 2 (term 0) ∧
    BM4Section.valid P base 0 2 (term 1) := by
  simp only [BM4Section.valid,term,admitted,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,fullBlock,covers,Sum.elim_inr,
    skip, Nat.not_lt_zero, Nat.lt_one_iff,forall_eq, Ne,not_true_eq_false,not_false_eq_true,
    true_and]
  unfold candidate BM4Section.opening
  decide +kernel


-- Position 4 supplies the earlier rising symbol, position 7
-- the earlier leaf. The current generator uses positions 2,6.
def first (j : Nat) : Key := [[1],[j]]
def own : Symbol := ⟨0,[.node 0 0 1]⟩
def higher : Symbol := ⟨1,[.node 0 0 1,.slot 1 0]⟩
def records (j : Nat) :=
  let w := word j
  [localCall w 1 1 2, localCall w 0 1 4, localCall w 1 1 6, localCall w 0 1 7]

def expected (j : Nat) : List Call :=
  [⟨higher,[first j]⟩,⟨rising,[first 1]⟩,⟨own,[]⟩,⟨leaf,[]⟩]

deriving instance DecidableEq for BM4Rise.Call
set_option maxHeartbeats 6000000 in
theorem recordKeys (j : Nat) (ok : accepted (word j) true = true) :
    records j = expected j := by
  unfold records
  dsimp only
  rw [localExact ok 1 1 2 (by decide) (by simp [word]) (by right;rfl),
    localExact ok 0 1 4 (by decide) (by simp [word]) (by right;rfl),
    localExact ok 1 1 6 (by decide) (by simp [word]) (by left;rfl),
    localExact ok 0 1 7 (by decide) (by simp [word]) (by left;rfl)]
  have l : j = 0 ∨ j = 1 := by
    have e : checkAt (word j) true 3 = true :=
      List.all_eq_true.mp ok _ (List.mem_range.mpr (by simp [word]))
    have m := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp e).1).1).1).1).1
    change decide (j ≤ 1) = true at m
    have := of_decide_eq_true m
    omega
  rcases l with rfl|rfl <;> decide +kernel
end Trial


-- When one bound argument occurs on both sides, a gap in
-- its successors' numbering must not change their signs.
def shared (i : Nat) : Call :=
  ⟨⟨2,[.slot 1 0,.slot 1 1]⟩,[[[0]],[[i]]]⟩
def jointSample := diagramOf compare (shared 1).values (shared 2).values

theorem gaps :
    rank 2 2 jointSample (.inl 0) = 0 ∧ rank 2 2 jointSample (.inr 0) = 0 ∧
    rank 2 2 jointSample (.inl 1) = 2 ∧ rank 2 2 jointSample (.inr 1) = 3 ∧
    reads (shared 1).head (shared 2).head (numbered 2 2 jointSample) = .lt := by
  decide +kernel


-- Only strictly increasing finite placements need to be
-- supplied for the current generator.
def inc (a : Nat) (u : Nat → Nat) := ∀ i j, i < j → j < a → u i < u j

theorem ranksIncrease {s t : Symbol} {xs ys : List Key}
    (l : fits s xs) (r : fits t ys) :
    let k := rank s.arity t.arity (diagramOf compare xs ys)
    inc s.arity (k ∘ Sum.inl) ∧ inc t.arity (k ∘ Sum.inr) := by
  have E := keyModels ⟨s,xs⟩ ⟨t,ys⟩ l.1 r.1
  constructor
  · intro i j ij hj
    have hi : i < s.arity := by omega
    have a := ranked E (.inl i) (.inl j) (by simp [domain,hi]) (by simp [domain,hj])
    have u : i < xs.length := by rw [l.1];exact hi
    have v : j < xs.length := by rw [l.1];exact hj
    have z := List.pairwise_iff_getElem.mp l.2 i j u v ij
    apply Nat.compare_eq_lt.mp
    exact a.trans (by simpa [atKey,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v] using z)
  · intro i j ij hj
    have hi : i < t.arity := by omega
    have a := ranked E (.inr i) (.inr j) (by simp [domain,hi]) (by simp [domain,hj])
    have u : i < ys.length := by rw [r.1];exact hi
    have v : j < ys.length := by rw [r.1];exact hj
    have z := List.pairwise_iff_getElem.mp r.2 i j u v ij
    apply Nat.compare_eq_lt.mp
    exact a.trans (by simpa [atKey,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v] using z)

-- Assumptions only on the free names and the smaller bodies
-- in the two input fragments. None concern the output lists.
structure Inputs (r : Nat) (w : Pair) where
  old : Ref → Key
  name : Ref → Symbol
  cut : Nat → Nat
  label : Ref → Prop
  gen : Ref → Prop
  ord : ∀ i j, label i → label j → (family r w).ord i j = compare (old i) (old j)
  earlier : ∀ a i, gen (a,.inl i) → block r w (a,.inl i) < r
  size : ∀ i, gen i → arity w i = (name i).arity
  stored : ∀ a i b j, gen (a,.inl i) → gen (b,.inl j) →
    block r w (a,.inl i) = block r w (b,.inl j) →
    ∀ xs ys, fits (name (a,.inl i)) xs → fits (name (b,.inl j)) ys →
    let M := diagramOf compare xs ys
    lookup (rect w a b).earlier i j (fun _ => .eq) M =
      reads (name (a,.inl i)) (name (b,.inl j)) M
  body : ∀ a i b j, gen (a,.inr i) → gen (b,.inr j) →
    ∀ u v, inc (name (a,.inr i)).arity u → inc (name (b,.inr j)).arity v →
    lookup (rect w a b).bodies i j (fun _ _ => .eq) u v =
      reads (name (a,.inr i)) (name (b,.inr j))
        (fun k l => compare (Sum.elim u v k) (Sum.elim u v l))

def meaning {r : Nat} {w : Pair} (h : Inputs r w) : Meaning (family r w) where
  old := h.old
  name := h.name
  cut := h.cut
  label := h.label
  gen := h.gen
  ord := h.ord
  tag := by
    intro s t e M
    change block r w s ≠ block r w t at e
    simp only [family]
    cases a : compare (block r w s) (block r w t) with
    | gt | lt => rfl
    | eq => exact False.elim (e (LawfulEqOrd.compare_eq_iff_eq.mp a))
  entry := by
    rintro ⟨a,i⟩ ⟨b,j⟩ hi hj e xs ys l k
    change block r w (a,i) = block r w (b,j) at e
    simp only [family,e,compare_self]
    cases i <;> cases j
    · exact .inl (h.stored _ _ _ _ hi hj e _ _ l k)
    · exact False.elim ((Nat.ne_of_lt (h.earlier _ _ hi)) e)
    · exact False.elim ((Nat.ne_of_lt (h.earlier _ _ hj)) e.symm)
    · right
      have m := ranksIncrease l k
      simp only [sameGen,h.size _ hi,h.size _ hj]
      rw [h.body _ _ _ _ hi hj _ _ m.1 m.2]
      unfold numbered
      congr 1

theorem fromInputs {r : Nat} {w : Pair} (h : Inputs r w) (book : Book) (b : Nat)
    (xs ys : List Spot)
    (l : Together (Denotes (meaning h) b) (expand book w false) xs)
    (k : Together (Denotes (meaning h) b) (expand book w true) ys) :
    (rules r book).sign w.left w.right w.lr w.rl =
      List.compareLex treeOrder xs ys := lastComparison r book w b (meaning h) xs ys l k

#print axioms ranksIncrease
#print axioms fromInputs
#print axioms ranked
#print axioms rankCall
#print axioms allowedMap
#print axioms signMap
#print axioms checks
#print axioms tableSign
#print axioms highSign
#print axioms lastComparison
#print axioms lastCheck
#print axioms Trial.forests
#print axioms Trial.recordKeys
#print axioms Trial.acceptedTerms
#print axioms Trial.agree
#print axioms gaps
end BM4Last
