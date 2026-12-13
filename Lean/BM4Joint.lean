import BM4Supply

/- Simultaneous substitution at arbitrary joint diagrams.
   The recursive calculation sees only tags and an exit comparison.
   Its correctness is proved against the independently flattened code. -/
namespace BM4Joint
open BM4CutWitness BM4Names BM4Scan BM4Rise BM4Tie.Branching
abbrev Test := Branch → Branch → Ordering

def one (p : Branch) : Forest := .node p.1 p.2 .nil

-- At a rise, old exits precede new return arguments.
def liftTest (m n : Nat → Nat) (b c : Nat) (old fresh : Test) : Test :=
  fun p q =>
    if m p.1 < b then if n q.1 < c then old p q else .lt
    else if n q.1 < c then .gt else fresh p q

structure Side where
  lev : Nat → Nat
  tag : Nat → Nat
  base : Nat
  cut : Nat
  rank : Key → Nat

-- Zero fuel is used only for two empty lists.
def run (x y : Side) : Nat → Nat → Test → Forest → Forest → Ordering
  | 0, _, _, _, _ => .eq
  | _+1, _, _, .nil, .nil => .eq
  | _+1, _, _, .nil, .node .. => .lt
  | _+1, _, _, .node .., .nil => .gt
  | h+1, d, E, .node i a t, .node j b u =>
    let l := x.base + d
    let r := y.base + d
    let head :=
      if x.lev i < l then
        if y.lev j < r then E (i,a) (j,b) else .lt
      else if y.lev j < r then .gt
      else
        let child :=
          if x.lev i = l then run x y h d E a b
          else
            let R := fun p q => run x y h d E (one p) (one q)
            run x y h (d+1) (liftTest x.lev y.lev l r E R) a b
        (compare (x.lev i - l) (y.lev j - r)).then
          ((compare (x.tag i) (y.tag j)).then child)
    head.then (run x y h d E t u)

def out (x : Side) (p : Branch) : Label :=
  let k := key x.lev x.tag p
  if x.lev p.1 < x.cut then .old k else .slot (x.rank k)

def image (x : Side) : Forest → Grove
  | .nil => .nil
  | .node i a t =>
    if x.lev i < x.base then .cons (out x (i,a)) .nil (image x t)
    else .cons (.node (x.lev i-x.base) (x.tag i)) (image x a) (image x t)

theorem imageView (x : Side) (f : Forest) :
    image x f = viewTree x.cut x.rank (view x.lev x.tag x.base f) := by
  induction f with
  | nil => rfl
  | node i a t ha ht =>
    rw [image,view]
    split <;> simp [viewTree,original,out,key,ha,ht]

variable (x y : Side) (C : Nat → Nat → Ordering)
def flatCmp (a b : Forest) := treeCmp C (image x a) (image y b)
def initial : Test := fun p q => payload C (markAt 0 (out x p)) (markAt 0 (out y q))

theorem resume (i j : Nat) (a b t u : Forest) :
    flatCmp x y C (.node i a t) (.node j b u) =
    (flatCmp x y C (one (i,a)) (one (j,b))).then (flatCmp x y C t u) := by
  unfold flatCmp one
  simp only [image]
  split <;> split <;> simp [treeCmp,Ordering.then_assoc]

theorem showBoth {i j : Nat} (a b : Forest) (l : x.base ≤ x.lev i) (r : y.base ≤ y.lev j) :
    flatCmp x y C (one (i,a)) (one (j,b)) =
      (compare (x.lev i-x.base) (y.lev j-y.base)).then
        ((compare (x.tag i) (y.tag j)).then (flatCmp x y C a b)) := by
  simp [flatCmp,one,image,Nat.not_lt_of_ge l,Nat.not_lt_of_ge r,
    treeCmp,payload,markAt,Ordering.then_assoc]

theorem earlierLeft {i j d : Nat} (a b : Forest)
    (l : x.lev i < x.base+d) (r : y.base+d ≤ y.lev j) :
    flatCmp x y C (one (i,a)) (one (j,b)) = .lt := by
  by_cases s : x.lev i < x.base
  · have R : ¬ y.lev j < y.base := by omega
    simp [flatCmp,one,image,s,R,treeCmp,out]
    split <;> rfl
  rw [showBoth x y C a b (by omega) (by omega),Nat.compare_eq_lt.mpr (by omega)]
  rfl

theorem earlierRight {i j d : Nat} (a b : Forest)
    (l : x.base+d ≤ x.lev i) (r : y.lev j < y.base+d) :
    flatCmp x y C (one (i,a)) (one (j,b)) = .gt := by
  by_cases s : y.lev j < y.base
  · have L : ¬ x.lev i < x.base := by omega
    simp [flatCmp,one,image,s,L,treeCmp,out]
    split <;> rfl
  rw [showBoth x y C a b (by omega) (by omega),Nat.compare_eq_gt.mpr (by omega)]
  rfl

def agreesAt (h d : Nat) (E : Test) :=
  ∀ p q, size (one p) ≤ h → size (one q) ≤ h →
    x.lev p.1 < x.base+d → y.lev q.1 < y.base+d →
    E p q = flatCmp x y C (one p) (one q)

theorem baseTest (h : Nat) : agreesAt x y C h 0 (initial x y C) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ _ _ l r
  simp only [Nat.add_zero] at l r
  simp [flatCmp,one,image,l,r,initial,treeCmp]

theorem extendTest {h d : Nat} {E R : Test} (H : agreesAt x y C h d E)
    (K : ∀ p q, size (one p) ≤ h → size (one q) ≤ h →
      x.lev p.1 = x.base+d → y.lev q.1 = y.base+d →
      R p q = flatCmp x y C (one p) (one q)) :
    agreesAt x y C h (d+1) (liftTest x.lev y.lev (x.base+d) (y.base+d) E R) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ A B L U
  dsimp only at L U
  simp only [liftTest]
  split <;> split
  · exact H _ _ A B ‹_› ‹_›
  · exact (earlierLeft x y C (i:=i) (j:=j) (d:=d) a b (by omega) (by omega)).symm
  · exact (earlierRight x y C (i:=i) (j:=j) (d:=d) a b (by omega) (by omega)).symm
  · apply K _ _ A B <;> dsimp only <;> omega

theorem shift {i j d : Nat} (l : x.base+d ≤ x.lev i) (r : y.base+d ≤ y.lev j) :
    compare (x.lev i-(x.base+d)) (y.lev j-(y.base+d)) =
      compare (x.lev i-x.base) (y.lev j-y.base) := by
  rcases Nat.lt_trichotomy (x.lev i-x.base) (y.lev j-y.base) with a|a|a
  · rw [Nat.compare_eq_lt.mpr a,Nat.compare_eq_lt.mpr (by omega)]
  · rw [a,show x.lev i-(x.base+d) = y.lev j-(y.base+d) by omega]
    simp
  · rw [Nat.compare_eq_gt.mpr a,Nat.compare_eq_gt.mpr (by omega)]

theorem substitution (h d : Nat) (E : Test) (A : agreesAt x y C h d E)
    (f g : Forest) (L : size f ≤ h) (R : size g ≤ h) :
    run x y h d E f g = flatCmp x y C f g := by
  induction h generalizing d E f g with
  | zero =>
    cases f <;> cases g <;> simp [size] at L R <;> try omega
    rfl
  | succ h ih =>
    have H : agreesAt x y C h d E :=
      fun p q a b => A p q (by omega) (by omega)
    cases f with
    | nil =>
      cases g with
      | nil => rfl
      | node => simp only [run,flatCmp,image]; split <;> rfl
    | node i a t =>
      cases g with
      | nil => simp only [run,flatCmp,image]; split <;> rfl
      | node j b u =>
        simp only [size] at L R
        rw [run,resume,ih d E H t u (by omega) (by omega)]
        apply congrArg (fun z : Ordering => z.then (flatCmp x y C t u))
        dsimp only
        split
        · rename_i l
          split
          · rename_i r
            exact A (i,a) (j,b) (by simp [one,size]; omega)
              (by simp [one,size]; omega) l r
          · exact (earlierLeft x y C a b l (by omega)).symm
        · rename_i l
          split
          · rename_i r
            exact (earlierRight x y C a b (by omega) r).symm
          · rw [showBoth x y C a b (by omega) (by omega),
              shift x y (d:=d) (i:=i) (j:=j) (by omega) (by omega)]
            split
            · rw [ih d E H a b (by omega) (by omega)]
            · have Q := extendTest x y C (R:=fun p q => run x y h d E (one p) (one q))
                H (fun p q hp hq _ _ => ih d E H _ _ hp hq)
              rw [ih _ _ Q a b (by omega) (by omega)]

open BM4Last (Spot lvl col)
open BM4Supply (Cuts Built)

def root (p : Spot) := one (p.v,children p.w p.v)

def side (p : Spot) (a : Nat) : Side :=
  ⟨level p.w,colour p.w,lvl p,a,(names a (actual p.w p.v)).idxOf⟩

def head (p : Spot) (a : Nat) := symbol a (body p.w p.v)

theorem rootView (p : Spot) (a : Nat) :
    image (side p a) (root p) = branchAt p.w a p.v := by
  have I := complete p.good p.v p.inside
  have H := BM4Rise.legal p.good p.v _ _ p.inside I.shape I.fits (startAt _ _)
  rw [imageView,branchAt,headForm,evaluateNested _ _ _ _ _ H]
  simp [root,one,side,lvl,view]

theorem rootCode (p : Spot) (a : Nat) :
    code 0 (image (side p a) (root p)) = (head p a).code := by
  rw [rootView,readRecord,record,exactBody p.good _ p.inside]
  rfl

def compareOpen (p q : Spot) (a b : Nat) (M : Matrix) :=
  let X := side p a
  let Y := side q b
  run X Y (max (size (root p)) (size (root q))) 0
    (initial X Y (cross M)) (root p) (root q)

theorem allTables (p q : Spot) (a b : Nat) (M : Matrix) :
    compareOpen p q a b M = reads (head p a) (head q b) M := by
  unfold compareOpen
  dsimp only
  rw [substitution _ _ (cross M) _ _ _ (baseTest _ _ _ _)
    _ _ (Nat.le_max_left _ _) (Nat.le_max_right _ _)]
  rw [flatCmp,← compareCode,rootCode,rootCode]
  rfl

theorem arbitrary (p q : Spot) (a b : Nat) (u v : Nat → Nat) :
    compareOpen p q a b (BM4Placement.mat u v) =
      reads (head p a) (head q b) (BM4Placement.mat u v) :=
  allTables _ _ _ _ _

theorem nativeLists {l r : Nat} {a : Cuts l r} {p q : Spot} {es fs}
    (P : Built a p es) (Q : Built a q fs) (L : lvl p = l) (T : lvl q = l)
    (I : col p = r) (J : col q = r) (M : Matrix) :
    compareOpen p q l l M = BM4Last.signList (BM4Supply.env a) es fs := by
  rw [allTables,BM4Supply.nativeSign a P Q (L.trans T.symm) (I.trans J.symm)]
  change level p.w p.v = l at L
  change level q.w q.v = l at T
  have S := pairSign p.good q.good l p.v q.v p.inside q.inside
  rw [normRead,normRead,L,T,equalBase,← flatRead,← flatRead] at S
  unfold nameAt inst at S
  rw [exactBody p.good _ p.inside,exactBody q.good _ q.inside] at S
  refine Eq.trans ?_ S
  unfold reads
  apply onLists
  intro i hi
  have H := (full ((body p.w p.v).map (classify l)) i).mp hi
  rw [← L] at H
  change i < (nu p.w p.v p.v).arity at H
  rw [noRight] at H
  omega

-- A joint entry computed from two actual argument keys.
-- Keys store the first level and colour separately.
def unflat : Key → Word
  | [] => []
  | [d,_,m,t]::xs => (d,m,t)::unflat xs
  | _::xs => unflat xs

theorem unflatFlat (w : Word) : unflat (flat w) = w := by
  induction w with
  | nil => rfl
  | cons z w ih => obtain ⟨d,m,t⟩ := z; simp [flat,unflat,ih]

def unpack : Key → Word
  | [m]::[t]::xs => (0,m,t)::unflat xs
  | _ => []

def branchKey (x : Side) := key x.lev x.tag

def placed (x : Side) (k : Key) :=
  ((pack (mark x.base clear (unpack k))).map (classify x.cut)).map (change x.rank)

theorem placeKey (p : Branch) :
    placed x (branchKey x p) = code 0 (image x (one p)) := by
  have E := packView x.lev x.tag x.base 0 (one p) [] (by intro i j m; contradiction)
  rw [List.append_nil,mark,pack,List.append_nil] at E
  have U : unpack (branchKey x p) = pre x.lev x.tag 0 (one p) := by
    simp [unpack,branchKey,key,unflatFlat,one,pre]
  rw [placed,U,E,imageView,serial]

def argSign (k l : Key) := List.compareLex (sign C) (placed x k) (placed y l)

theorem argument (p q : Branch) :
    argSign x y C (branchKey x p) (branchKey y q) =
      run x y (max (size (one p)) (size (one q))) 0 (initial x y C) (one p) (one q) := by
  rw [substitution _ _ C _ _ _ (baseTest _ _ _ _) _ _ (Nat.le_max_left _ _)
    (Nat.le_max_right _ _),argSign,placeKey,placeKey,compareCode]
  rfl

-- Projection at an arbitrary later layer. Its labels are normalized
-- anew. The comparison of all arguments is made in the outer context.
def slice (x : Side) (d : Nat) (f : Forest) :=
  emit 0 (view x.lev x.tag (x.base+d) f)

def layer (x : Side) (d a : Nat) (f : Forest) : Side :=
  { x with base := x.base+d, cut := a, rank := (names a (slice x d f)).idxOf }

def tableFor (xs ys : List Key) : Matrix := fun i j =>
  let l := atKey xs
  let r := atKey ys
  match i,j with
  | .inl u,.inl v => argSign x x compare (l u) (l v)
  | .inr u,.inr v => argSign y y compare (r u) (r v)
  | .inl u,.inr v => argSign x y C (l u) (r v)
  | .inr v,.inl u => (argSign x y C (l u) (r v)).swap

def argumentTable (d a : Nat) (f g : Forest) : Matrix :=
  tableFor x y C (names a (slice x d f)) (names a (slice y d g))

def seen (x : Side) (d : Nat) (p : Branch) (f : Forest) :=
  ∃ l k t, Raw.exit l k t ∈ slice x d f ∧ [k]::t = branchKey x p

theorem lookup {d a : Nat} {f : Forest} {p : Branch} (H : seen x d p f)
    (L : a ≤ x.lev p.1) :
    atKey (names a (slice x d f)) ((layer x d a f).rank (branchKey x p)) =
      branchKey x p := by
  obtain ⟨l,k,t,m,E⟩ := H
  have K : k = x.lev p.1 := by simp [branchKey,key] at E; exact E.1
  have A := (memNames a (slice x d f) (branchKey x p)).mpr ⟨l,k,t,m,by omega,E⟩
  have B := List.idxOf_lt_length_iff.mpr A
  simp [layer,atKey,List.getElem?_eq_getElem B,List.getElem_idxOf B]

def exits (x : Side) (d : Nat) : Forest → List Branch
  | .nil => []
  | .node i a t =>
    (if x.lev i < x.base+d then [(i,a)] else exits x d a) ++ exits x d t

theorem seenExit {p : Branch} {d : Nat} {f : Forest} (m : p ∈ exits x d f) :
    seen x d p f := by
  suffices ∀ n, ∃ l k t, Raw.exit l k t ∈ emit n (view x.lev x.tag (x.base+d) f) ∧
      [k]::t = branchKey x p from this 0
  intro n
  induction f generalizing n with
  | nil => contradiction
  | node i a t ha ht =>
    rw [exits] at m
    rw [view]
    split
    · rename_i h
      rw [ite_eq_left h] at m
      rcases List.mem_append.mp m with l|r
      · obtain rfl := List.mem_singleton.mp l
        simp only [emit,original]
        exact ⟨_,_,_,List.mem_cons_self,rfl⟩
      · obtain ⟨l,k,y,H,K⟩ := ht r n
        exact ⟨l,k,y,List.mem_cons_of_mem _ H,K⟩
    · rename_i h
      rw [ite_eq_right h] at m
      rcases List.mem_append.mp m with l|r
      · obtain ⟨l,k,y,H,K⟩ := ha l (n+1)
        exact ⟨l,k,y,List.mem_cons_of_mem _ (List.mem_append_left _ H),K⟩
      · obtain ⟨l,k,y,H,K⟩ := ht r n
        exact ⟨l,k,y,List.mem_cons_of_mem _ (List.mem_append_right _ H),K⟩

theorem oldLeft {a : Nat} {p q : Branch}
    (l : x.lev p.1 < a) (r : a ≤ y.lev q.1)
    (X : a ≤ x.cut) (A : x.cut ≤ x.base) :
    flatCmp x y C (one p) (one q) = .lt := by
  by_cases R : y.lev q.1 < y.base
  · have L : x.lev p.1 < x.base := by omega
    simp only [flatCmp,one,image,ite_eq_left L,ite_eq_left R,treeCmp,out,
      ite_eq_left (show x.lev p.1 < x.cut by omega)]
    split
    · simp [markAt,payload,key,below _ _ _ _ (show x.lev p.1 < y.lev q.1 by omega)]
    · rfl
  · exact earlierLeft x y C (d:=0) p.2 q.2 (by simp; omega) (by simp; omega)

theorem oldRight {a : Nat} {p q : Branch}
    (l : a ≤ x.lev p.1) (r : y.lev q.1 < a)
    (Y : a ≤ y.cut) (B : y.cut ≤ y.base) :
    flatCmp x y C (one p) (one q) = .gt := by
  by_cases L : x.lev p.1 < x.base
  · have R : y.lev q.1 < y.base := by omega
    simp only [flatCmp,one,image,ite_eq_left L,ite_eq_left R,treeCmp,out,
      ite_eq_left (show y.lev q.1 < y.cut by omega)]
    split
    · simp [markAt,payload,key,List.compare_cons_cons,
        Nat.compare_eq_gt.mpr (show x.lev p.1 > y.lev q.1 by omega)]
    · rfl
  · exact earlierRight x y C (d:=0) p.2 q.2 (by simp; omega) (by simp; omega)

theorem layerExit {d a : Nat} {p q : Branch} {f g : Forest}
    (X : a ≤ x.cut) (Y : a ≤ y.cut) (A : x.cut ≤ x.base) (B : y.cut ≤ y.base)
    (l : p ∈ exits x d f) (r : q ∈ exits y d g) :
    initial (layer x d a f) (layer y d a g) (cross (argumentTable x y C d a f g)) p q =
    flatCmp x y C (one p) (one q) := by
  let ls := (layer x d a f).rank (branchKey x p)
  let rs := (layer y d a g).rank (branchKey y q)
  change payload (cross (argumentTable x y C d a f g)) (markAt 0 (if x.lev p.1 < a then .old (key x.lev x.tag p) else .slot ls))
    (markAt 0 (if y.lev q.1 < a then .old (key y.lev y.tag q) else .slot rs)) = _
  by_cases L : x.lev p.1 < a
  · rw [ite_eq_left L]
    by_cases R : y.lev q.1 < a
    · rw [ite_eq_left R]
      have l1 : x.lev p.1 < x.base := by omega
      have r1 : y.lev q.1 < y.base := by omega
      simp [flatCmp,one,image,l1,r1,treeCmp,out,show x.lev p.1 < x.cut by omega,
        show y.lev q.1 < y.cut by omega]
      rfl
    · rw [ite_eq_right R,oldLeft x y C L (by omega) X A]; rfl
  · rw [ite_eq_right L]
    by_cases R : y.lev q.1 < a
    · rw [ite_eq_left R]
      rw [oldRight x y C (by omega) R Y B]; rfl
    · rw [ite_eq_right R]
      change argSign x y C (atKey (names a (slice x d f)) ((layer x d a f).rank (branchKey x p)))
        (atKey (names a (slice y d g)) ((layer y d a g).rank (branchKey y q))) = _
      rw [lookup x (seenExit x l) (by omega),lookup y (seenExit y r) (by omega),
        argSign,placeKey,placeKey,compareCode]
      rfl

theorem throughLayer (d a : Nat) (f g : Forest)
    (X : a ≤ x.cut) (Y : a ≤ y.cut) (A : x.cut ≤ x.base) (B : y.cut ≤ y.base) :
    flatCmp (layer x d a f) (layer y d a g) (cross (argumentTable x y C d a f g)) f g =
    flatCmp x y C f g := by
  let L := layer x d a f
  let R := layer y d a g
  let D := cross (argumentTable x y C d a f g)
  suffices ∀ s t, (∀ p ∈ exits x d s, p ∈ exits x d f) →
      (∀ q ∈ exits y d t, q ∈ exits y d g) →
      flatCmp L R D s t = flatCmp x y C s t from this f g (by simp) (by simp)
  intro s
  induction s with
  | nil =>
    intro t _ _
    cases t with
    | nil => rfl
    | node => simp only [flatCmp,image]; split <;> split <;> rfl
  | node i u s hu hs =>
    intro t P Q
    cases t with
    | nil => simp only [flatCmp,image]; split <;> split <;> rfl
    | node j v t =>
      rw [resume,resume x y C,hs t (fun p h => P p (by rw [exits]; exact List.mem_append_right _ h))
        (fun q h => Q q (by rw [exits]; exact List.mem_append_right _ h))]
      apply congrArg (fun z : Ordering => z.then (flatCmp x y C s t))
      by_cases l : x.lev i < x.base+d
      · have ll : L.lev i < L.base := l
        by_cases r : y.lev j < y.base+d
        · have rr : R.lev j < R.base := r
          have I : (i,u) ∈ exits x d f := P _ (by simp [exits,l])
          have J : (j,v) ∈ exits y d g := Q _ (by simp [exits,r])
          refine Eq.trans ?_ (layerExit x y C X Y A B I J)
          change _ = initial L R D (i,u) (j,v)
          simp [flatCmp,one,image,ll,rr,treeCmp,initial]
        · exact (earlierLeft L R D (d:=0) u v ll (Nat.le_of_not_gt r)).trans
            (earlierLeft x y C u v l (Nat.le_of_not_gt r)).symm
      · have ll : L.base ≤ L.lev i := Nat.le_of_not_gt l
        by_cases r : y.lev j < y.base+d
        · exact (earlierRight L R D (d:=0) u v ll r).trans
            (earlierRight x y C u v (Nat.le_of_not_gt l) r).symm
        · have rr : R.base ≤ R.lev j := Nat.le_of_not_gt r
          have E := hu v (fun p h => P p (by rw [exits,ite_eq_right l]; exact List.mem_append_left _ h))
            (fun q h => Q q (by rw [exits,ite_eq_right r]; exact List.mem_append_left _ h))
          rw [showBoth L R D u v ll rr,showBoth x y C u v (by omega) (by omega),E,
            ← shift x y (d:=d) (i:=i) (j:=j) (by omega) (by omega)]
          rfl

theorem sliceCode (d a : Nat) (f : Forest) :
    code 0 (image (layer x d a f) f) = (symbol a (slice x d f)).code := by
  rw [imageView,serial]
  rfl

theorem factor (d a : Nat) (f g : Forest)
    (X : a ≤ x.cut) (Y : a ≤ y.cut) (A : x.cut ≤ x.base) (B : y.cut ≤ y.base) :
    reads (symbol a (slice x d f)) (symbol a (slice y d g))
      (argumentTable x y C d a f g) = flatCmp x y C f g := by
  rw [← throughLayer x y C d a f g X Y A B,flatCmp,← compareCode,sliceCode,sliceCode]
  rfl

theorem rootSlice (p : Spot) (d : Nat)
    (m : x.lev = level p.w) (t : x.tag = colour p.w)
    (e : lvl p = x.base + d) :
    slice x d (root p) = body p.w p.v := by
  have I := complete p.good p.v p.inside
  have H := BM4Rise.legal p.good p.v _ _ p.inside I.shape I.fits (startAt _ _)
  rw [slice,m,t,← e,← sectionBody p.good _ _ I,headForm,evaluateNested _ _ _ _ _ H]
  simp [lvl,root,one,view]

theorem localEntry {b c r : Nat} (l : Cuts b r) (s : Cuts c r)
    (p q : Spot) (d : Nat)
    (m : x.lev = level p.w) (t : x.tag = colour p.w)
    (n : y.lev = level q.w) (u : y.tag = colour q.w)
    (e : lvl p = x.base + d) (k : lvl q = y.base + d)
    (P : BM4Last.step b p) (Q : BM4Last.step c q)
    (I : col p ≤ r) (J : col q ≤ r) (eq : col p = col q)
    (same : l.cut (col p) = s.cut (col q))
    (X : l.cut (col p) ≤ x.cut) (Y : s.cut (col q) ≤ y.cut)
    (A : x.cut ≤ x.base) (B : y.cut ≤ y.base) :
    (BM4Supply.env l).tab.entry (BM4Supply.sym l p) (BM4Supply.sym s q)
      (argumentTable x y C d (l.cut (col p)) (root p) (root q)) =
    flatCmp x y C (root p) (root q) := by
  have Z := factor x y C d (l.cut (col p)) (root p) (root q) X (same ▸ Y) A B
  rw [rootSlice x p d m t e,rootSlice y q d n u k] at Z
  change (if col p = col q then reads (BM4Last.call _ _ p).head
    (BM4Last.call _ _ q).head _ else compare (col p) (col q)) = _
  rw [ite_eq_left eq,BM4Last.call,BM4Last.call,
    localExact p.good _ _ _ (show l.cut (col p) ≤ b from (BM4Supply.named l I).le) p.inside P,
    localExact q.good _ _ _ (show s.cut (col q) ≤ c from (BM4Supply.named s J).le) q.inside Q,← same]
  exact Z

-- A concrete linear order realising the entire argument table.
-- One key per cell prevents a prefix inside an old key from
-- consuming cells of the continuation.
def token (u : Nat → Nat) : Cell Nat → Key
  | .old d k => [d,0]::k
  | .slot d i => [[d,1],[u i]]
  | .node d m t => [[d,2],[m,t]]

def value (x : Side) (u : Nat → Nat) (k : Key) :=
  (placed x k).map (token u)

theorem tokenSign (u v : Nat → Nat) (a b : Cell Nat) :
    compare (token u a) (token v b) =
    sign (fun i j => compare (u i) (v j)) a b := by
  cases a <;> cases b <;>
    simp [token,sign,dep,payload,List.compare_cons_cons,Ordering.then_assoc] <;> rfl

theorem tokenList (u v : Nat → Nat) (xs ys : List (Cell Nat)) :
    compare (xs.map (token u)) (ys.map (token v)) =
    List.compareLex (sign (fun i j => compare (u i) (v j))) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys => rw [List.map_cons,List.map_cons,List.compare_cons_cons,tokenSign,ih,
        List.compareLex_cons_cons]

def rawKey (x : Side) (k : Key) := pack (mark x.base clear (unpack k))
def input (x : Side) (k : Key) := (rawKey x k).map (classify x.cut)

theorem rankedList (u v : Key → Nat) (xs ys : Body) :
    List.compareLex (sign C) (xs.map (change u)) (ys.map (change v)) =
    List.compareLex (sign (fun i j => C (u i) (v j))) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,ih,List.compareLex_cons_cons]
      cases a <;> cases b <;> rfl

theorem markGood (b : Nat) (w : Word) (h : Mask) : Good (mark b h w) := by
  induction w generalizing h with
  | nil => simp [Good,mark]
  | cons z w ih =>
    obtain ⟨d,m,t⟩ := z
    intro k hk
    rw [mark] at hk
    rcases List.mem_cons.mp hk with rfl|e
    · split
      · exact ⟨_,_,_,.inl rfl⟩
      · exact ⟨_,_,_,.inr rfl⟩
    · exact ih _ _ e

theorem nativeArgs (p q : Branch) :
    direct (input x (branchKey x p)) (input x (branchKey x q)) =
    compare (branchKey x p) (branchKey x q) := by
  unfold input rawKey
  rw [← finiteTable]
  refine Eq.trans (commonCut x.cut _ _) ?_
  rw [packSign _ _ (markGood _ _ _) (markGood _ _ _),equalBase]
  simp [branchKey,key,unpack,unflatFlat,flat,List.compare_cons_cons,Ordering.then_assoc]

theorem inSlice {a d : Nat} {f : Forest} {k : Key} :
    k ∈ names a (slice x d f) ↔
      ∃ p ∈ exits x d f, a ≤ x.lev p.1 ∧ branchKey x p = k := by
  suffices ∀ n, (∃ i j t, Raw.exit i j t ∈ emit n (view x.lev x.tag (x.base+d) f) ∧
      a ≤ j ∧ [j]::t = k) ↔ ∃ p ∈ exits x d f, a ≤ x.lev p.1 ∧ branchKey x p = k by
    rw [memNames]; exact this 0
  intro n
  induction f generalizing n with
  | nil => simp [emit,view,exits]
  | node i u t hu ht =>
    rw [exits,view]
    split
    · simp only [emit,original,List.singleton_append]
      rw [show (∃ p ∈ (i,u)::exits x d t, a ≤ x.lev p.1 ∧ branchKey x p = k) ↔
        (a ≤ x.lev i ∧ branchKey x (i,u) = k) ∨
        (∃ p ∈ exits x d t, a ≤ x.lev p.1 ∧ branchKey x p = k) by simp]
      rw [← ht n]
      simp only [branchKey,key,List.mem_cons,Raw.exit.injEq]
      simp only [or_and_right,exists_or]; simp [and_assoc]
    · simp only [emit,List.mem_cons,List.mem_append]
      specialize hu (n+1)
      specialize ht n
      grind

theorem subExits (d : Nat) (f : Forest) {p : Branch} (hp : p ∈ exits x d f) :
    ∀ q ∈ exits x 0 (one p), q ∈ exits x 0 f := by
  induction f with
  | nil => contradiction
  | node i u t hu ht =>
    rw [exits] at hp
    intro q hq
    rw [exits]
    rcases List.mem_append.mp hp with l|r
    · apply List.mem_append_left
      split at l
      · obtain rfl := List.mem_singleton.mp l
        simpa [one,exits] using hq
      · rename_i h
        rw [ite_eq_right (by omega)]
        exact hu l q hq
    · exact List.mem_append_right _ (ht r q hq)

def scope (x : Side) (f : Forest) := names x.cut (slice x 0 f)

theorem covered (d a : Nat) (f : Forest) {k : Key} (m : k ∈ names a (slice x d f)) :
    ∀ z ∈ args (input x k), z ∈ scope x f := by
  obtain ⟨p,h,_,rfl⟩ := (inSlice x).mp m
  have E : rawKey x (branchKey x p) = slice x 0 (one p) := by
    have H := packView x.lev x.tag x.base 0 (one p) [] (by intro i j m; contradiction)
    rw [List.append_nil,mark,pack,List.append_nil] at H
    have U : unpack (branchKey x p) = pre x.lev x.tag 0 (one p) := by
      simp [unpack,branchKey,key,unflatFlat,one,pre]
    rw [rawKey,U,H]; rfl
  intro z hz
  rw [input,E] at hz
  have Z : z ∈ scope x (one p) := (places_mem _ _).mpr hz
  obtain ⟨q,hq,l,k⟩ := (inSlice x).mp Z
  exact (inSlice x).mpr ⟨q,subExits x d f h q hq,l,k⟩

def goodRank (x : Side) (f : Forest) (u : Nat → Nat) :=
  ∀ i ∈ scope x f, ∀ j ∈ scope x f,
    compare (u (x.rank i)) (u (x.rank j)) = compare i j

theorem internal {d a : Nat} {f : Forest} {u : Nat → Nat}
    (H : goodRank x f u) {k l} (K : k ∈ names a (slice x d f)) (L : l ∈ names a (slice x d f)) :
    compare (value x u k) (value x u l) = compare k l := by
  rw [value,value,tokenList,placed,placed,rankedList]
  have N : direct (input x k) (input x l) = compare k l := by
    obtain ⟨p,_,_,rfl⟩ := (inSlice x).mp K
    obtain ⟨q,_,_,rfl⟩ := (inSlice x).mp L
    exact nativeArgs x p q
  refine Eq.trans ?_ N
  apply onLists
  exact fun i hi j hj => H i (covered x d a f K i hi) j (covered x d a f L j hj)

def points (x : Side) (d a : Nat) (f : Forest) (u : Nat → Nat) (i : Nat) :=
  value x u (atKey (names a (slice x d f)) i)

theorem indexMem {d a : Nat} {f : Forest} {i : Nat}
    (h : i < (names a (slice x d f)).length) :
    atKey (names a (slice x d f)) i ∈ names a (slice x d f) := by
  rw [atKey,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem pointOrder {d a : Nat} {f : Forest} {u : Nat → Nat} (H : goodRank x f u)
    {i j : Nat} (ij : i < j) (hj : j < (names a (slice x d f)).length) :
    compare (points x d a f u i) (points x d a f u j) = .lt := by
  have hi := Nat.lt_trans ij hj
  rw [points,points,internal x H (indexMem x hi) (indexMem x hj)]
  simp only [atKey,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
  exact increasing _ _ _ hi hj ij

theorem selfEntry {d a : Nat} {f : Forest} {u : Nat → Nat}
    (H : goodRank x f u) (G : goodRank x f id) {i j : Nat}
    (hi : i < (names a (slice x d f)).length) (hj : j < (names a (slice x d f)).length) :
    argSign x x compare (atKey (names a (slice x d f)) i) (atKey (names a (slice x d f)) j) =
    compare (points x d a f u i) (points x d a f u j) := by
  rw [points,points,internal x H (indexMem x hi) (indexMem x hj),
      ← internal x G (indexMem x hi) (indexMem x hj),value,value,tokenList]
  rfl

theorem realised {d a : Nat} {f g : Forest} {u v : Nat → Nat}
    (L : goodRank x f u) (R : goodRank y g v) (P : goodRank x f id) (Q : goodRank y g id) :
    let M := argumentTable x y (fun i j => compare (u i) (v j)) d a f g
    let W := Sum.elim (points x d a f u) (points y d a g v)
    ∀ i ∈ BM4Last.domain (names a (slice x d f)).length (names a (slice y d g)).length,
    ∀ j ∈ BM4Last.domain (names a (slice x d f)).length (names a (slice y d g)).length,
      M i j = compare (W i) (W j) := by
  intro M W i hi j hj
  cases i <;> cases j <;> simp [BM4Last.domain] at hi hj
  · exact selfEntry x L P hi hj
  · exact (tokenList u v _ _).symm
  · rw [Std.OrientedOrd.eq_swap]
    exact congrArg Ordering.swap (tokenList u v _ _).symm
  · exact selfEntry y R Q hi hj

def inside (x : Side) (f g : Forest) :=
  ∀ k ∈ scope x f, k ∈ scope x g

theorem shrink {f g : Forest} {u : Nat → Nat}
    (I : inside x f g) (H : goodRank x g u) : goodRank x f u :=
  fun i a j b => H i (I i a) j (I j b)

theorem rootRank (p : Spot) (a : Nat) (u : Nat → Nat)
    (H : BM4Last.inc (head p a).arity u) :
    goodRank (side p a) (root p) u := by
  have E : scope (side p a) (root p) = names a (actual p.w p.v) := by
    rw [scope,rootSlice _ p 0 rfl rfl rfl,exactBody p.good _ p.inside]
    rfl
  change BM4Last.inc (names a (body p.w p.v)).length u at H
  rw [← exactBody p.good _ p.inside] at H
  intro i hi j hj
  rw [E] at hi hj
  have U := List.idxOf_lt_length_iff.mpr hi
  have V := List.idxOf_lt_length_iff.mpr hj
  have Z := rankSign (args ((actual p.w p.v).map (classify a))) i j
    ((places_mem _ _).mp hi) ((places_mem _ _).mp hj)
  rw [← Z]
  let r := (names a (actual p.w p.v)).idxOf
  change compare (u (r i)) (u (r j)) = compare (r i) (r j)
  rcases Nat.lt_trichotomy (r i) (r j) with l|l|l
  · rw [Nat.compare_eq_lt.mpr l,Nat.compare_eq_lt.mpr (H _ _ l V)]
  · rw [l]; simp
  · rw [Nat.compare_eq_gt.mpr l,Nat.compare_eq_gt.mpr (H _ _ l U)]

def diagram (m n : Nat) (M : Matrix) :=
  ∃ W : Place → List Key,
    (∀ i ∈ BM4Last.domain m n, ∀ j ∈ BM4Last.domain m n,
      M i j = compare (W i) (W j)) ∧
    (∀ i j, i < j → j < m → compare (W (.inl i)) (W (.inl j)) = .lt) ∧
    (∀ i j, i < j → j < n → compare (W (.inr i)) (W (.inr j)) = .lt)

theorem jointDiagram (p q : Spot) (a b : Nat) {u v : Nat → Nat}
    (U : BM4Last.inc (head p a).arity u) (V : BM4Last.inc (head q b).arity v)
    (f g : Forest) (d k : Nat)
    (F : inside (side p a) f (root p)) (G : inside (side q b) g (root q)) :
    let x := side p a
    let y := side q b
    diagram (symbol k (slice x d f)).arity (symbol k (slice y d g)).arity
      (argumentTable x y (fun i j => compare (u i) (v j)) d k f g) := by
  have L := shrink _ F (rootRank p a u U)
  have R := shrink _ G (rootRank q b v V)
  have P := shrink _ F (rootRank p a id (fun _ _ h _ => h))
  have Q := shrink _ G (rootRank q b id (fun _ _ h _ => h))
  exact ⟨_,realised _ _ (d:=d) (a:=k) L R P Q,
    fun _ _ h t => pointOrder _ (d:=d) (a:=k) L h t,
    fun _ _ h t => pointOrder _ (d:=d) (a:=k) R h t⟩

-- The support premise is inherited by every recursive branch.
theorem insideBy {f g : Forest}
    (H : ∀ p ∈ exits x 0 f, p ∈ exits x 0 g) : inside x f g := by
  intro k m
  obtain ⟨p,h,l,rfl⟩ := (inSlice x).mp m
  exact (inSlice x).mpr ⟨p,H _ h,l,rfl⟩

inductive Reach (x : Side) (f : Forest) : Forest → Prop
  | start : Reach x f f
  | tail {i a t} : Reach x f (.node i a t) → Reach x f t
  | down {i a t} : Reach x f (.node i a t) → x.base ≤ x.lev i → Reach x f a
  | first {i a t} : Reach x f (.node i a t) → Reach x f (one (i,a))
  | back {g p d} : Reach x f g → p ∈ exits x d g → Reach x f (one p)

theorem support {f g : Forest} (H : Reach x g f) : inside x f g := by
  apply insideBy
  induction H with
  | start => exact fun _ h => h
  | tail _ ih =>
    intro p m
    apply ih
    rw [exits]
    exact List.mem_append_right _ m
  | down _ e ih =>
    intro p m
    apply ih
    rw [exits,ite_eq_right (by omega)]
    exact List.mem_append_left _ m
  | first _ ih =>
    intro p m
    apply ih
    rw [exits]
    exact List.mem_append_left _ (by simpa [one,exits] using m)
  | back _ h ih => exact fun q m => ih _ (subExits x _ _ h q m)

theorem simultaneous (p q : Spot) (a b : Nat) {u v : Nat → Nat}
    (U : BM4Last.inc (head p a).arity u) (V : BM4Last.inc (head q b).arity v)
    (A : a ≤ lvl p) (B : b ≤ lvl q)
    {f g : Forest} (F : Reach (side p a) (root p) f) (G : Reach (side q b) (root q) g)
    (d k : Nat) (L : k ≤ a) (R : k ≤ b) :
    let l := side p a
    let r := side q b
    let M := argumentTable l r (fun i j => compare (u i) (v j)) d k f g
    let s := symbol k (slice l d f)
    let t := symbol k (slice r d g)
    diagram s.arity t.arity M ∧
    reads s t M = run l r (max (size f) (size g)) 0
      (initial l r (fun i j => compare (u i) (v j))) f g := by
  refine ⟨jointDiagram p q a b U V f g d k (support _ F) (support _ G),?_⟩
  let C := fun i j => compare (u i) (v j)
  exact (factor _ _ C d k f g L R A B).trans
    (substitution _ _ C _ _ _ (baseTest _ _ _ _) f g
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)).symm

theorem recursiveGuard {r : Nat} {p : Spot} {c : Cuts (lvl p) r}
    {es s} (H : Built c p es) (m : s ∈ es.flatMap BM4Supply.used) (i : s.1 = r) :
    ∃ (v : Nat) (h : v < p.w.length),
      caller p.w v = some p.v ∧ s.2 = head (BM4Supply.point p.good h) (lvl p) ∧
      ∀ M, compareOpen (BM4Supply.point p.good h) p (lvl p) (lvl p) M = .lt := by
  obtain ⟨z,h,t⟩ := List.mem_flatMap.mp m
  obtain ⟨P,v,_,V,_,_,Q,E⟩ := BM4Supply.each (H.2.1 z h) t i
  refine ⟨v,V,Q,E,fun M => ?_⟩
  rw [allTables]
  change reads (nu p.w p.v v) (nu p.w p.v p.v) M = .lt
  rw [passes,beq_iff_eq,E] at P
  rw [independent] at P ⊢
  exact P

-- The larger slot occurs first. A shared point forces a second comparison.
def exampleSpot := BM4Supply.point BM4Supply.mixedReturn.1
  (v:=2) (by decide)
def doubled (i : Nat) := 2*i
def offset (i : Nat) := i+1

theorem overlap :
    (head exampleSpot 0).arity = 2 ∧
    compareOpen exampleSpot exampleSpot 0 0 (BM4Placement.mat doubled offset) = .lt ∧
    compareOpen exampleSpot exampleSpot 0 0 (BM4Placement.mat offset doubled) = .gt ∧
    compareOpen exampleSpot exampleSpot 0 0 (BM4Placement.mat doubled doubled) = .eq := by
  have E : head exampleSpot 0 = symbol 0 (actual BM4Supply.mixed 2) := by
    rw [exactBody BM4Supply.mixedReturn.1 2 (by decide)]
    rfl
  have B : actual BM4Supply.mixed 2 = [.node 0 0 0,.exit 1 1 [[1]],.exit 1 0 [[0]]] := by decide +kernel
  have N := BM4Supply.mixedReturn.2.2.1
  rw [localExact BM4Supply.mixedReturn.1 0 1 2 (by decide) (by decide) (by decide),
    ← exactBody BM4Supply.mixedReturn.1 2 (by decide)] at N
  change tuple ((actual BM4Supply.mixed 2).map (classify 0)) = _ at N
  simp only [allTables,E,symbol,abstractBody,N]
  rw [B]
  decide +kernel

-- Normalise independently advanced local calls back to a shared cut.
-- Recut uses only the supplied symbol and tuple on each side.
theorem atEarlier (z : Spot) (d : Nat)
    (m : x.lev = level z.w) (t : x.tag = colour z.w) (e : lvl z = x.base+d)
    {k j b : Nat} (h : k ≤ j) (l : j ≤ b) (P : BM4Last.step b z) :
    recut k (BM4Last.call j b z) =
      ⟨symbol k (slice x d (root z)), names k (slice x d (root z))⟩ := by
  rw [rootSlice x z d m t e,BM4Last.call,localExact z.good _ _ _ l z.inside P]
  simp only [recut,staged _ _ h,← splitTuple _ _ h]

theorem advanced (p q z w : Spot) (a b : Nat) {u v : Nat → Nat}
    (U : BM4Last.inc (head p a).arity u) (V : BM4Last.inc (head q b).arity v)
    (A : a ≤ lvl p) (B : b ≤ lvl q)
    (F : Reach (side p a) (root p) (root z)) (G : Reach (side q b) (root q) (root w))
    (W : p.w = z.w) (Z : q.w = w.w)
    (d k : Nat) (L : k ≤ a) (R : k ≤ b)
    (E : lvl z = lvl p+d) (T : lvl w = lvl q+d)
    {i j l r : Nat} (I : k ≤ i) (J : k ≤ j) (S : i ≤ l) (D : j ≤ r)
    (P : BM4Last.step l z) (Q : BM4Last.step r w) :
    let X := side p a
    let Y := side q b
    let left := recut k (BM4Last.call i l z)
    let right := recut k (BM4Last.call j r w)
    let M := tableFor X Y (fun m n => compare (u m) (v n)) left.values right.values
    diagram left.head.arity right.head.arity M ∧
      reads left.head right.head M = flatCmp X Y (fun m n => compare (u m) (v n))
        (root z) (root w) := by
  have H := atEarlier (side p a) z d (congrArg level W) (congrArg colour W) E I S P
  have K := atEarlier (side q b) w d (congrArg level Z) (congrArg colour Z) T J D Q
  dsimp only
  rw [H,K]
  exact ⟨jointDiagram p q a b U V _ _ d k (support _ F) (support _ G),
    factor (side p a) (side q b) _ d k _ _ L R A B⟩

#print axioms substitution
#print axioms allTables
#print axioms nativeLists
#print axioms localEntry
#print axioms simultaneous
#print axioms recursiveGuard
#print axioms overlap
#print axioms advanced
end BM4Joint
