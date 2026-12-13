import BM4Lead

/- Equal initial rises. After comparing two returns we
must resume at their siblings, even in the prefix case. -/
namespace BM4Tie
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Lead

variable {A X : Type} {n m : Nat}

def lastHead (K : Config) (n s : Nat) (x : Tree A (n+1) X) (xs : List X) :
    Head A (n+1) X := { wrapper K n x with tag := s, labels := xs }

def pushed (K : Config) (n s : Nat) (x : Tree A (n+1) X) (xs : List X) :
    Tree A (n+2) X := .inr (lastHead K n s x xs)

def scheme (K : Config) (s : Nat) (xs : List X) :=
  K.book s = riseWire :: (List.range xs.length).map wire

-- The two bodies and the arities in a decorated head
-- coincide with those of the undecorated unary rise.
theorem pushedOrder (K : Config) (e : Env A) (c : Cmp X) (n m s t : Nat)
    (x : Tree A (n+1) X) (y : Tree A (m+1) X) (xs ys : List X)
    (l : scheme K s xs) (k : scheme K t ys) (h : coherent K.rule e c x y) :
    cmp K.rule e (n+2) (m+2) c (pushed K n s x xs) (pushed K m t y ys) =
      (cmp K.rule e (n+1) (m+1) c x y).then (List.compareLex c xs ys) := by
  let w := BM4Placement.joint K.rule e c (lastHead K n s x xs) (lastHead K m t y ys)
  let v := pairRise K e c n m x y
  have E : BM4Last.expand K.book w false = raised false :: rowList false xs.length := by
    rw [BM4Last.expand,show (side w false).tag = s from rfl,l,List.map_cons,List.map_map]
    rfl
  have F : BM4Last.expand K.book w true = raised true :: rowList true ys.length := by
    rw [BM4Last.expand,show (side w true).tag = t from rfl,k,List.map_cons,List.map_map]
    rfl
  have P : order (family K.r w) (raised false) (raised true) =
      order (family K.r v) (raised false) (raised true) := by
    have D : riseMat K w = riseMat K v := by
      funext a b
      cases a <;> cases b <;> rename_i i j <;> cases i <;> cases j <;> rfl
    let readAt (p : Pair) :=
      let f := rank 1 1 (riseMat K p)
      lookup p.lr.bodies 0 0 (fun _ _ => .eq) (f ∘ Sum.inl) (f ∘ Sum.inr)
    change (compare K.r K.r).then (readAt w) = (compare K.r K.r).then (readAt v)
    unfold readAt
    rw [D]
    rfl
  have U : order (family K.r v) (raised false) (raised true) =
      cmp K.rule e (n+1) (m+1) c x y := by
    rw [← jumpOrder K e c n m x y h]
    unfold rise
    rw [cmp]
    change _ = signList (family K.r v) (BM4Last.expand K.book v false)
      (BM4Last.expand K.book v true)
    have S (a : Bool) : BM4Last.expand K.book v a = [raised a] := by
      rw [BM4Last.expand,show (side v a).tag = K.jump by cases a <;> rfl,K.jumpEq]
      rfl
    rw [S,S,signList,List.compareLex_cons_cons]
    cases order (family K.r v) (raised false) (raised true) <;> rfl
  unfold pushed
  rw [cmp]
  change signList (family K.r w) (BM4Last.expand K.book w false)
    (BM4Last.expand K.book w true) = _
  rw [E,F,signList,List.compareLex_cons_cons,P,U]
  exact congrArg (Ordering.then _) (rowOrder K.r w xs ys c rfl)

abbrev Cells := List (Cell Nat)
def L := Flat.lex Flat.slotCmp

theorem slot (i j : Nat) : Flat.slotCmp i j = compare i j := by
  simp only [Flat.slotCmp,List.compare_cons_cons,Std.compare_self]
  cases compare i j <;> rfl

theorem sym : totalSigns (sign Flat.slotCmp) := by
  constructor
  · intro a
    cases a <;> simp [sign,dep,payload,slot]
  · intro a b
    unfold sign
    rw [Ordering.swap_then,Std.OrientedOrd.eq_swap (a:=dep a) (b:=dep b)]
    congr 1
    cases a <;> cases b <;> simp only [payload,slot,Ordering.swap_then] <;> try rfl
    all_goals first | exact Std.OrientedOrd.eq_swap | congr 1 <;> exact Std.OrientedOrd.eq_swap

def exits (old : X → Key) (xs : List (X ⊕ Nat)) := xs.map (cell old)
def basic (r : Nat) (xs : Cells) : Cells := .node 0 0 r :: xs
def more (r : Nat) (x xs : Cells) : Cells :=
  .node 0 0 r :: .node 1 1 r :: (x.map bump ++ xs)

theorem exitOrder (c : Cmp X) (old : X → Key) (f : carries c compare old)
    (xs ys : List (X ⊕ Nat)) :
    L (exits old xs) (exits old ys) = List.compareLex (ext c) xs ys := by
  have E (i j : X ⊕ Nat) : sign Flat.slotCmp (cell old i) (cell old j) = ext c i j := by
    cases i <;> cases j <;> simp [sign,dep,payload,slot,cell,ext,sumCmp,f _ _]
  unfold L Flat.lex exits
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons i xs ih =>
    cases ys with
    | nil => rfl
    | cons j ys => rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,
        List.compareLex_cons_cons,E,ih]

theorem resume (old : X → Key) (x y : Cells) (xs ys : List (X ⊕ Nat)) :
    L (x.map bump ++ exits old xs) (y.map bump ++ exits old ys) =
      (L x y).then (L (exits old xs) (exits old ys)) := by
  have left (a : X ⊕ Nat) (b : Cell Nat) : sign Flat.slotCmp (cell old a) (bump b) = .lt := by
    have z (d : Nat) : compare 1 (d+2) = .lt := Nat.compare_eq_lt.mpr (by omega)
    cases a <;> cases b <;> simp [cell,bump,sign,dep,z]
  have right (a : Cell Nat) (b : X ⊕ Nat) : sign Flat.slotCmp (bump a) (cell old b) = .gt := by
    rw [sym.2,left]; rfl
  unfold L Flat.lex exits
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y =>
      cases xs with
      | nil => rfl
      | cons a xs => simp only [List.map_cons,List.map_nil,List.nil_append,List.cons_append,
          List.compareLex_cons_cons,left,List.compareLex_nil_cons,Ordering.lt_then]
  | cons a x ih =>
    cases y with
    | nil =>
      cases ys with
      | nil => rfl
      | cons b ys => simp only [List.map_cons,List.map_nil,List.nil_append,List.cons_append,
          List.compareLex_cons_cons,right,List.compareLex_cons_nil,Ordering.gt_then]
    | cons b y => simp only [List.map_cons,List.cons_append,List.compareLex_cons_cons,
        bumpSign,ih,Ordering.then_assoc]

inductive Rep (K : Config) (A : Type) (old : X → Key) :
    (n : Nat) → Tree A (n+1) (X ⊕ Nat) → Cells → Prop where
  | base (s : Nat) (xs : List (X ⊕ Nat)) (l : layout K.book s xs) :
      Rep K A old 0 (leaf A s xs) (basic K.r (exits old xs))
  | next {n : Nat} {x : Tree A (n+1) (X ⊕ Nat)} {z : Cells} (s : Nat)
      (xs : List (X ⊕ Nat)) (l : scheme K s xs) (prev : Rep K A old n x z) :
      Rep K A old (n+1) (pushed K n s x xs) (more K.r z (exits old xs))

theorem pushLeads (K : Config) (n s : Nat) (x : Tree A (n+1) X)
    (xs : List X) (l : scheme K s xs) :
    Leads K.book A (X:=X) (n:=n+2) (pushed K n s x xs) 1 :=
  .next (lastHead K n s x xs) 0 [.inr ⟨.inr 1,[]⟩] _ l
    (by simp [lastHead,wrapper]) (unitLeads K A n (.inr 0 : X ⊕ Nat))

theorem before (r : Nat) (old : X → Key) (xs : List (X ⊕ Nat)) (y ys : Cells) :
    L (basic r (exits old xs)) (more r y ys) = .lt ∧
    L (more r y ys) (basic r (exits old xs)) = .gt := by
  cases xs with
  | nil => simp [L,Flat.lex,basic,more,exits,List.compareLex_cons_cons,sym.1,List.compareLex_nil_cons,List.compareLex_cons_nil]
  | cons a xs =>
    cases a <;> simp [L,Flat.lex,basic,more,exits,cell,List.compareLex_cons_cons,sign,dep,payload]

theorem agrees (K : Config) (e : Env A) (c : Cmp X) (old : X → Key)
    (f : carries c compare old) (n m : Nat)
    {x : Tree A (n+1) (X ⊕ Nat)} {y : Tree A (m+1) (X ⊕ Nat)} {z t : Cells}
    (l : Rep K A old n x z) (k : Rep K A old m y t) :
    cmp K.rule e (n+1) (m+1) (ext c) x y = L z t := by
  cases l with
  | base s xs u =>
    cases k with
    | base b ys v =>
      erw [leafOrder K.r K.book e (ext c) _ _ _ _ u v]
      unfold basic L Flat.lex
      rw [List.compareLex_cons_cons,sym.1,Ordering.eq_then]
      exact (exitOrder c old f xs ys).symm
    | next b ys v h =>
      rw [(before K.r old xs _ _).1]
      exact separates K.r e (ext c) (towerLeads K A s xs u 0)
        (pushLeads K _ b _ ys v) (by decide)
  | @next i x z s xs u h =>
    cases k with
    | base b ys v =>
      rw [(before K.r old ys _ _).2]
      exact greater K.r e (ext c) (pushLeads K i s x xs u)
        (towerLeads K A b ys v 0) (by decide)
    | @next j y t b ys v g =>
      have H : coherent K.rule e (ext c) x y := by
        unfold coherent
        rw [agrees K e c old f i i h h,agrees K e c old f j j g g,
          agrees K e c old f j i g h,agrees K e c old f i j h g]
        exact ⟨lexRefl _ sym.1 _,lexRefl _ sym.1 _,lexSwap _ sym.2 _ _⟩
      rw [pushedOrder K e (ext c) i j s b x y xs ys u v H,
        agrees K e c old f i j h g,← exitOrder c old f xs ys]
      unfold more
      have drop (a : Cell Nat) (p q : Cells) : L (a::p) (a::q) = L p q := by
        unfold L Flat.lex
        rw [List.compareLex_cons_cons,sym.1,Ordering.eq_then]
      rw [drop,drop,resume]
termination_by max n m
decreasing_by all_goals omega


theorem tracks {K : Config} {old : X → Key} {x : Tree A (n+1) (X ⊕ Nat)} {z : Cells}
    (l : Rep K A old n x z) :
    Leads K.book A (X:=X ⊕ Nat) (n:=n+1) x (min n 1) ∧
    ∃ ys, Flat.shape ⟨0,z⟩ K.r (min n 1) ys := by
  cases l with
  | base s xs u =>
    refine ⟨towerLeads K A s xs u 0,exits old xs,rfl,?_⟩
    cases xs with
    | nil => trivial
    | cons a xs => cases a <;> rfl
  | @next i x z s xs u h =>
    rw [show min (i+1) 1 = 1 by omega]
    refine ⟨pushLeads K i s x xs u,z.map bump ++ exits old xs,rfl,?_⟩
    cases h <;> rfl

theorem suffix (K : Config) (e : Env A) (c : Cmp X) (old : X → Key)
    (f : carries c compare old) {x : Tree A (n+1) (X ⊕ Nat)}
    {y : Tree A (m+1) (X ⊕ Nat)} {z t xs ys : Cells} (i : Nat)
    (l : Rep K A old n x z) (k : Rep K A old m y t)
    (a : z = Flat.chain K.r 0 (i+1) xs) (b : t = Flat.chain K.r 0 (i+1) ys) :
    cmp K.rule e (n+1) (m+1) (ext c) x y = L xs ys := by
  rw [agrees K e c old f n m l k,a,b]
  exact Flat.cancel _ _ _ _ _ _

open BM4CutWitness BM4Scan

theorem scanOpening {w : Word} {strict : Bool} (good : accepted w strict = true)
    (u : Nat) (hu : u < w.length) (s : Symbol)
    (used : s ∈ support (level w) (colour w)
      (fun v => (BM4Rise.atCaller w u v).head) u (BM4Rise.children w u))
    (K : Config) (e : Env A) (c : Cmp X) (old : X → Key) (f : carries c compare old)
    (x : Tree A (n+1) (X ⊕ Nat)) (h : Head A (n+1) X)
    (l : Rep K A old n x s.code)
    (k : Rep K A old (n+1) (act id (n+2) Sum.inl (.inr h))
      (BM4Rise.atCaller w u u).head.code) :
    opening K.rule e c (n+1) x h := by
  have H := BM4Rise.allGuards good u hu s used
  rw [passes,beq_iff_eq] at H
  exact (agrees K e c old f _ _ l k).trans H

-- The two equal leading applications can have arbitrarily
-- different numbers of returns underneath them.
theorem depthLt (K : Config) (e : Env A) (c : Cmp X) (old : X → Key)
    (f : carries c compare old) {x : Tree A (n+1) (X ⊕ Nat)}
    {y : Tree A (m+1) (X ⊕ Nat)} {z t : Cells}
    (l : Rep K A old n x z) (k : Rep K A old m y t) (lt : n < m) :
    cmp K.rule e (n+1) (m+1) (ext c) x y = .lt := by
  induction n generalizing m z t with
  | zero =>
    exact separates K.r e (ext c) (tracks l).1 (tracks k).1 (by omega)
  | succ i ih =>
    cases l with
    | next s xs u h =>
      cases k with
      | base => omega
      | next b ys v g =>
        rw [agrees K e c old f _ _ (.next s xs u h) (.next b ys v g)]
        have D := ih h g (by omega)
        rw [agrees K e c old f _ _ h g] at D
        have drop (a : Cell Nat) (p q : Cells) : L (a::p) (a::q) = L p q := by
          unfold L Flat.lex
          rw [List.compareLex_cons_cons,sym.1,Ordering.eq_then]
        rw [more,more,drop,drop,resume,D]
        rfl


theorem pushOk (K : Config) (e : Env A) (c : Cmp X) (n s : Nat)
    (x : Tree A (n+1) X) (xs : List X) (l : scheme K s xs)
    (dec : xs.Pairwise (fun i j => c i j ≠ .lt)) :
    candidate K.rule e c (n+1) (lastHead K n s x xs) := by
  let z := lastHead K n s x xs
  let v := BM4Section.view e z (rectangle K.rule e c z z)
  let w := selfPair v
  apply (checks K.r K.book v).mpr
  rw [show v.tag = s from rfl,l]
  have F : BM4Last.expand K.book w false = raised false :: rowList false xs.length := by
    rw [BM4Last.expand,show (side w false).tag = s from rfl,l,List.map_cons,List.map_map]
    rfl
  rw [F]
  refine ⟨?_,?_,?_⟩
  · have E : ((List.range xs.length).map wire).flatMap refs =
        (List.range xs.length).map (fun i => (false,Sum.inr i)) := by
      generalize List.range xs.length = is
      induction is <;> simp_all [wire,refs]
    have no : v.old.length = 0 := rfl
    have na : v.arities = [1,0] := rfl
    have nx : v.own.ords.length = xs.length := by
      simp [v,BM4Section.view,rectangle,cross,grid,z,lastHead]
    simp [shape,E,no,na,nx,definedAt,riseWire,refs,refsArg,refsLow,List.range_succ]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · refine ⟨Nat.le_refl _,⟨rfl,by simp⟩,?_⟩
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨Nat.le_refl _,⟨rfl,.nil⟩,by simp [returnRef]⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact Nat.le_refl _
  · rw [List.pairwise_cons]
    constructor
    · intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact (by decide : Ordering.gt ≠ .lt)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    have u : i < xs.length := by simpa [rowList] using hi
    have t : j < xs.length := by simpa [rowList] using hj
    simp only [rowList,List.getElem_map,List.getElem_range]
    change (compare K.r K.r).then (lookup (grid c xs xs) i j .eq) ≠ .lt
    rw [Std.compare_self,Ordering.eq_then,gridLookup _ _ _ _ _ _ u t]
    exact List.pairwise_iff_getElem.mp dec i j u t ij

-- Require the exits at every head to be weakly decreasing.
-- The fresh singleton body is automatically sorted.
inductive Sorted (K : Config) (A : Type) (c : Cmp X) :
    (n : Nat) → Tree A (n+1) X → Prop where
  | base (s : Nat) (xs : List X) (l : layout K.book s xs)
      (dec : xs.Pairwise (fun i j => c i j ≠ .lt)) :
      Sorted K A c 0 (leaf A s xs)
  | next {n : Nat} {x : Tree A (n+1) X} (s : Nat) (xs : List X)
      (l : scheme K s xs) (dec : xs.Pairwise (fun i j => c i j ≠ .lt))
      (prev : Sorted K A c n x) : Sorted K A c (n+1) (pushed K n s x xs)

theorem liftRep (K : Config) (c : Cmp X) (old : X → Key)
    {x : Tree A (n+1) X} (h : Sorted K A c n x) :
    ∃ z, Rep K A old n (act id (n+1) Sum.inl x) z := by
  induction h with
  | base s xs l _ =>
    exact ⟨_,.base s (xs.map Sum.inl) (by simpa [layout] using l)⟩
  | @next i x s xs l _ _ ih =>
    obtain ⟨z,hz⟩ := ih
    have H : act id (i+2) Sum.inl (pushed K i s x xs) =
        pushed K i s (act id (i+1) (Sum.inl : X → X ⊕ Nat) x) (xs.map Sum.inl) := by
      unfold pushed lastHead wrapper
      rw [BM4Section.act,Sum.map_inr]
      simp only [frame,List.map_nil,List.map_cons,Prod.map,id_eq,retainComm]
      rfl
    rw [H]
    exact ⟨_,.next s _ (by simpa [scheme] using l) hz⟩

theorem admissible (K : Config) (e : Env A) (c : Cmp X) (old : X → Key)
    (f : carries c compare old) {x : Tree A (n+1) X} (h : Sorted K A c n x) :
    admitted K.rule e (n+1) c x := by
  induction h with
  | base s xs l dec => exact BM4Branch.leafAdmitted K.r K.book e c s xs l dec
  | @next i x s xs l dec prev ih =>
    refine ⟨?_,pushOk K e c i s x xs l dec,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|t
      · refine ⟨?_,unitAdmitted K e (ext c) i (.inr 0)⟩
        simp [fullBlock,covers,unitHead]
      · obtain rfl := List.mem_singleton.mp t
        exact ⟨retainedFull _ x,(admission K.rule (identical e) _
          (show carries c (ext c) Sum.inl from fun _ _ => rfl) x).mpr ih⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|t
      · exact opens K.r e c _ (lastHead K i s x xs)
          (unitLeads K A i (.inr 0 : X ⊕ Nat)) (pushLeads K i s x xs l) (by decide)
      · obtain rfl := List.mem_singleton.mp t
        obtain ⟨_,p⟩ := liftRep K c old prev
        obtain ⟨_,q⟩ := liftRep K c old (.next s xs l dec prev)
        exact depthLt K e c old f p q (Nat.lt_succ_self _)

namespace Trial
open BM4Rise

def book : Book
  | 0 => []
  | 1 => [wire 0]
  | 2 => [riseWire]
  | _ => [riseWire,wire 0]
def K : Config := ⟨1,book,2,1,rfl,rfl⟩
def e := BM4Section.Example.emptyEnv
def extra (i : Bool) (x : X) : List X := if i then [x] else []
def tag (i : Bool) := if i then 3 else 2
def label : Key := [[0],[0]]
def w (i j : Bool) : Word :=
  [(0,0,0),(1,1,1),(2,2,1),(3,1,1),(4,2,1),(5,1,1)] ++
    extra i (4,0,0) ++ extra j (2,0,0)

def bottom := leaf Unit 0 ([] : List Key)
def inner (i : Bool) := pushed K 0 (tag i) bottom (extra i label)
def head (i j : Bool) := lastHead K 1 (tag j) (inner i) (extra j label)
def top (i j : Bool) : Tree Unit 3 Key := .inr (head i j)
def atPos (i j : Bool) (p : Nat) := (atCaller (w i j) 1 p).head
def code1 (i : Bool) := more 1 (basic 1 []) (extra i (.old 1 label))
def code2 (i j : Bool) := more 1 (code1 i) (extra j (.old 1 label))

set_option maxHeartbeats 6000000 in
theorem checked (i j : Bool) :
    accepted (w i j) true = true ∧
    atPos i j 1 = ⟨0,code2 i j⟩ ∧ atPos i j 3 = ⟨0,code1 i⟩ ∧
    support (level (w i j)) (colour (w i j))
      (atPos i j) 1 (children (w i j) 1) =
      [⟨1,[.node 0 0 1,.slot 1 0]⟩,atPos i j 3] := by
  cases i <;> cases j <;> decide +kernel

theorem innerRep (i : Bool) :
    Rep K Unit (id : Key → Key) 1 (retained Unit 2 (inner i)) (code1 i) := by
  cases i
  · exact Rep.next (K:=K) (A:=Unit) (old:=@id Key) 2 [] rfl (Rep.base (K:=K) (A:=Unit) (old:=@id Key) 0 [] rfl)
  · exact Rep.next (K:=K) (A:=Unit) (old:=@id Key) 3 [.inl label] rfl (Rep.base (K:=K) (A:=Unit) (old:=@id Key) 0 [] rfl)

theorem topRep (i j : Bool) :
    Rep K Unit (id : Key → Key) 2 (retained Unit 3 (top i j)) (code2 i j) := by
  cases j
  · cases i <;> exact Rep.next (K:=K) (A:=Unit) (old:=@id Key) 2 [] rfl (innerRep _)
  · cases i <;> exact Rep.next (K:=K) (A:=Unit) (old:=@id Key) 3 [.inl label] rfl (innerRep _)

theorem viaScan (i j : Bool) :
    BM4Section.opening K.rule e compare 2 (retained Unit 2 (inner i)) (head i j) := by
  obtain ⟨ok,a,b,h⟩ := checked i j
  apply scanOpening ok 1 (by cases i <;> cases j <;> decide) (atPos i j 3) _
    K e compare id (fun _ _ => rfl)
  · rw [b]; exact innerRep i
  · change Rep K Unit id 2 _ (atPos i j 1).code
    rw [a]; exact topRep i j
  · rw [show (fun v => (atCaller (w i j) 1 v).head) = atPos i j from rfl,h]
    simp

theorem ok (i j : Bool) : admitted K.rule e 3 compare (top i j) := by
  apply admissible K e compare id (fun _ _ => rfl)
  have f : Sorted K Unit compare 1 (inner i) := by
    exact .next (tag i) (extra i label) (by cases i <;> rfl)
      (by cases i <;> simp [extra]) (.base 0 [] rfl (by simp))
  exact .next (tag j) (extra j label) (by cases j <;> rfl)
    (by cases j <;> simp [extra]) f



end Trial

-- The right symbol is closed at its own base. This removes
-- every slot comparison from the joint table.
theorem native {w z : Word} {mode strict : Bool}
    (good : accepted w strict = true) (other : accepted z mode = true)
    (u v : Nat) (hu : u < w.length) (hv : v < z.length) (eq : level w u = level z v)
    (K : Config) (e : Env A) (c : Cmp X) (old : X → Key) (f : carries c compare old)
    (x : Tree A (n+1) X) (y : Tree A (m+1) X)
    (l : Rep K A old n (retained A (n+1) x) (BM4Rise.atCaller w u u).head.code)
    (k : Rep K A old m (retained A (m+1) y) (BM4Rise.atCaller z v v).head.code) :
    cmp K.rule e (n+1) (m+1) c x y =
      compare (read w u false false) (read z v false false) := by
  have E := agrees K e c old f _ _ l k
  unfold retained at E
  rw [BM4Section.comparison K.rule (identical e) (n+1) (m+1)
    (show carries c (ext c) Sum.inl from fun _ _ => rfl)] at E
  rw [E,flatRead,flatRead,← equalBase (level w u) clear,eq,
    ← normRead z v,← eq,← normRead w u]
  have F := BM4Rise.assembledSign good other (level w u) (level w u) (level z v) u v
    (by omega) (by omega) hu hv (.inl rfl) (.inl rfl)
  rw [← F]
  have closed : args (BM4Rise.atCaller z v v).head.code = [] := by
    rw [(BM4Rise.callerExact other v v hv (by omega)).1]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have H := (full (inputs z v v) i).mp hi
    change i < (nu z v v).arity at H
    rw [noRight] at H
    omega
  unfold BM4Rise.atCaller at *
  rw [Nat.max_eq_left (show level w u - 1 ≤ level w u by omega),
    Nat.max_eq_left (show level z v - 1 ≤ level z v by omega),eq]
  rw [Nat.max_eq_left (show level z v - 1 ≤ level z v by omega)] at closed
  apply onLists
  intro i _ j hj
  rw [closed] at hj
  contradiction

namespace Trial

theorem allPairs (i j k l : Bool) :
    cmp K.rule e 3 3 compare (top i j) (top k l) =
      compare (read (w i j) 1 false false) (read (w k l) 1 false false) := by
  obtain ⟨a,b,_⟩ := checked i j
  obtain ⟨c,d,_⟩ := checked k l
  apply native a c 1 1 (by cases i <;> cases j <;> decide)
    (by cases k <;> cases l <;> decide) (by cases i <;> cases j <;> cases k <;> cases l <;> rfl)
    K e compare id (fun _ _ => rfl)
  · change Rep K Unit id 2 _ (atPos i j 1).code
    rw [b]; exact topRep i j
  · change Rep K Unit id 2 _ (atPos k l 1).code
    rw [d]; exact topRep k l

theorem siblings (i : Bool) :
    cmp K.rule e 3 3 compare (top i false) (top i true) = .lt := by
  rw [allPairs]
  cases i <;> decide +kernel
end Trial


namespace Decode
-- A row of exits is attached to each step and to the base.
-- Even tags select leaves, odd tags select rising lists.
inductive Rows where
  | endAt (xs : List Key)
  | wrap (xs : List Key) (inner : Rows)
  deriving DecidableEq, Repr

def book (s : Nat) : List Wire :=
  let tail := (List.range (s / 2)).map wire
  if s % 2 = 0 then tail else riseWire :: tail

theorem even (n : Nat) : book (2*n) = (List.range n).map wire := by simp [book]
theorem odd (n : Nat) : book (2*n+1) = riseWire :: (List.range n).map wire := by
  simp [book,show (2*n+1)/2=n by omega]

def config (r : Nat) : Config := ⟨r,book,1,2,rfl,rfl⟩
def Rows.depth : Rows → Nat
  | .endAt _ => 0
  | .wrap _ p => p.depth + 1

def Rows.tree (r : Nat) (A : Type) : (p : Rows) → Tree A (p.depth+1) Key
  | .endAt xs => leaf A (2*xs.length) xs
  | .wrap xs p => pushed (config r) p.depth (2*xs.length+1) (p.tree r A) xs

def rowCode (xs : List Key) := xs.map (Cell.old (A:=Nat) 1)
def Rows.cells (r : Nat) : Rows → Cells
  | .endAt xs => basic r (rowCode xs)
  | .wrap xs p => more r (p.cells r) (rowCode xs)

def descending (xs : List Key) := decide (xs.Pairwise (fun i j => compare i j ≠ .lt))
def Rows.check : Rows → Bool
  | .endAt xs => descending xs
  | .wrap xs p => descending xs && p.check

theorem represents (r : Nat) (A : Type) (p : Rows) :
    Rep (config r) A (id : Key → Key) p.depth (retained A (p.depth+1) (p.tree r A))
      (p.cells r) := by
  have E (xs : List Key) : rowCode xs = exits id (xs.map (Sum.inl : Key → Key ⊕ Nat)) := by
    simp [rowCode,exits,Function.comp_def,cell]
  induction p with
  | endAt xs =>
    rw [Rows.cells,E]
    exact Rep.base (K:=config r) (A:=A) (old:=@id Key) _ _ (by
      unfold layout; rw [List.length_map]; exact even xs.length)
  | wrap xs p ih =>
    rw [Rows.cells,E]
    have H : retained A (p.depth+2) ((Rows.wrap xs p).tree r A) =
        pushed (config r) p.depth (2*xs.length+1)
          (retained A (p.depth+1) (p.tree r A)) (xs.map Sum.inl) := by
      rw [Rows.tree]
      unfold pushed lastHead wrapper retained
      rw [BM4Section.act,Sum.map_inr]
      simp only [frame,List.map_nil,List.map_cons,Prod.map,id_eq]
      rw [compose,compose]
      rfl
    erw [H]
    exact .next _ _ (by unfold scheme; rw [List.length_map]; exact odd xs.length) ih

theorem wellFormed (r : Nat) (A : Type) (p : Rows) (h : p.check = true) :
    Sorted (config r) A compare p.depth (p.tree r A) := by
  induction p with
  | endAt xs =>
    exact .base (2*xs.length) xs (even _) (of_decide_eq_true h)
  | wrap xs p ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact .next (2*xs.length+1) xs (odd _) (of_decide_eq_true a) (ih b)


def getExit : Cell Nat → Option Key
  | .old 1 k => some k
  | _ => none

def lower : Cell Nat → Option (Cell Nat)
  | .old (d+2) k => some (.old d k)
  | .slot (d+2) k => some (.slot d k)
  | .node (d+2) b t => some (.node d b t)
  | _ => none

-- Only a proposal. Equality with the input is checked below.
def parse : Nat → Cells → Rows
  | 0, xs => .endAt (xs.filterMap getExit)
  | d+1, .node .. :: .node .. :: xs =>
    .wrap (xs.filterMap getExit) (parse d (xs.filterMap lower))
  | _+1, xs => .endAt (xs.filterMap getExit)

def decode (r : Nat) (xs : Cells) : Option Rows :=
  let p := parse xs.length xs
  if p.cells r = xs ∧ p.check = true then some p else none

theorem extract (xs : List Key) :
    (rowCode xs).filterMap getExit = xs ∧ (rowCode xs).filterMap lower = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    simp only [rowCode,List.map_cons,List.filterMap_cons,getExit,lower] at *
    exact ⟨congrArg (List.cons a) ih.1,ih.2⟩

theorem descend (xs : Cells) :
    (xs.map bump).filterMap getExit = [] ∧ (xs.map bump).filterMap lower = xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases a <;> simp only [List.map_cons,List.filterMap_cons,bump,getExit,lower,ih.1,ih.2]
    all_goals exact ⟨trivial,trivial⟩

theorem recover (r : Nat) (p : Rows) (d : Nat) (h : p.depth ≤ d) :
    parse d (p.cells r) = p := by
  induction p generalizing d with
  | endAt xs =>
    cases d with
    | zero => exact congrArg Rows.endAt (extract xs).1
    | succ d =>
      cases xs with
      | nil => rfl
      | cons a xs => exact congrArg Rows.endAt (extract (a::xs)).1
  | wrap xs p ih =>
    cases d with
    | zero => simp [Rows.depth] at h
    | succ d =>
      have u := descend (p.cells r)
      have v := extract xs
      rw [Rows.cells,more,parse,List.filterMap_append,List.filterMap_append,u.1,u.2,v.1,v.2,
        List.append_nil,List.nil_append,ih d (Nat.le_of_succ_le_succ h)]

theorem enough (r : Nat) (p : Rows) : p.depth ≤ (p.cells r).length := by
  induction p with
  | endAt => exact Nat.zero_le _
  | wrap xs p ih => simp only [Rows.depth,Rows.cells,more,List.length_cons,
      List.length_append,List.length_map]; omega

theorem decodeIff (r : Nat) (xs : Cells) (p : Rows) :
    decode r xs = some p ↔ p.cells r = xs ∧ p.check = true := by
  constructor
  · unfold decode
    simp only
    split
    · intro h; cases h; assumption
    · simp
  · rintro ⟨rfl,h⟩
    simp [decode,recover r p _ (enough r p),h]


def fromWord (r : Nat) (w : Word) (u : Nat) :=
  decode r (BM4Rise.atCaller w u u).head.code

theorem decoded {r : Nat} {w : Word} {u : Nat} {p : Rows}
    (e : Env A) (d : fromWord r w u = some p) :
    admitted (config r).rule e (p.depth+1) compare (p.tree r A) ∧
    Rep (config r) A (id : Key → Key) p.depth (retained A (p.depth+1) (p.tree r A))
      (BM4Rise.atCaller w u u).head.code := by
  obtain ⟨eq,h⟩ := (decodeIff _ _ _).mp d
  exact ⟨admissible (config r) e compare id (fun _ _ => rfl) (wellFormed r A p h),
    eq ▸ represents r A p⟩

theorem decodedOrder {w z : Word} {mode strict : Bool}
    (good : accepted w strict = true) (other : accepted z mode = true)
    (u v : Nat) (hu : u < w.length) (hv : v < z.length) (eq : level w u = level z v)
    {r : Nat} {p q : Rows} (e : Env A)
    (l : fromWord r w u = some p) (k : fromWord r z v = some q) :
    cmp (config r).rule e (p.depth+1) (q.depth+1) compare (p.tree r A) (q.tree r A) =
      compare (read w u false false) (read z v false false) :=
  native good other u v hu hv eq (config r) e compare id (fun _ _ => rfl)
    _ _ (decoded e l).2 (decoded e k).2

theorem fourWords (i j : Bool) : fromWord 1 (Trial.w i j) 1 =
    some (.wrap (Trial.extra j Trial.label)
      (.wrap (Trial.extra i Trial.label) (.endAt []))) := by
  unfold fromWord
  change decode 1 (Trial.atPos i j 1).code = _
  rw [(Trial.checked i j).2.1]
  cases i <;> cases j <;> decide +kernel

end Decode

#print axioms resume
#print axioms agrees
#print axioms tracks
#print axioms suffix
#print axioms scanOpening
#print axioms admissible
#print axioms native
#print axioms Trial.viaScan
#print axioms Trial.allPairs
#print axioms Trial.siblings
#print axioms Decode.decodeIff
#print axioms Decode.decoded
#print axioms Decode.decodedOrder
#print axioms Decode.fourWords
end BM4Tie

/- Recover the whole branching structure of an open code.
No shape or order test is imposed on the joint matrix. -/
namespace BM4Tie.Branching
open BM4Names BM4CutWitness BM4Rise BM4Scan

inductive Label where
  | old (k : Key)
  | slot (i : Nat)
  | node (l t : Nat)
  deriving DecidableEq, Repr

def markAt (d : Nat) : Label → Cell Nat
  | .old k => .old d k
  | .slot i => .slot d i
  | .node l t => .node d l t

def label : Cell Nat → Label
  | .old _ k => .old k
  | .slot _ i => .slot i
  | .node _ l t => .node l t

@[simp] theorem depthAt (d : Nat) (a : Label) : dep (markAt d a) = d := by cases a <;> rfl
@[simp] theorem labelAt (d : Nat) (a : Label) : label (markAt d a) = a := by cases a <;> rfl

inductive Grove where
  | nil
  | cons (a : Label) (cs rs : Grove)
  deriving DecidableEq, Repr

def code (d : Nat) : Grove → Cells
  | .nil => []
  | .cons a cs rs => markAt d a :: (code (d+1) cs ++ code d rs)

def earlier (d : Nat) : Cells → Prop
  | [] => True
  | a::_ => dep a < d

theorem continuation {d : Nat} {xs : Cells} (h : earlier d xs) (rs : Grove) :
    earlier (d+1) (code d rs ++ xs) := by
  cases rs with
  | nil => cases xs <;> simp [earlier,code] at * <;> omega
  | cons => simp [earlier,code]

-- Return the unconsumed suffix to the enclosing call.
def parse : Nat → Nat → Cells → Grove × Cells
  | 0, _, xs => (.nil,xs)
  | _+1, _, [] => (.nil,[])
  | n+1, d, x::xs =>
    if dep x = d then
      let (cs,tail) := parse n (d+1) xs
      let (rs,left) := parse n d tail
      (.cons (label x) cs rs,left)
    else (.nil,x::xs)

theorem roundTrip (x : Grove) (d n : Nat) (xs : Cells)
    (len : (code d x).length ≤ n) (h : earlier d xs) :
    parse n d (code d x ++ xs) = (x,xs) := by
  induction x generalizing n d xs with
  | nil =>
    cases n with
    | zero => rfl
    | succ n =>
      cases xs with
      | nil => rfl
      | cons a xs =>
        simp only [earlier] at h
        simp [code,parse,Nat.ne_of_lt h]
  | cons a cs rs hc hr =>
    simp only [code,List.length_cons,List.length_append] at len
    cases n with
    | zero => omega
    | succ n =>
      simp only [code,List.cons_append,List.append_assoc,parse,depthAt,ite_true,labelAt,
        hc (d+1) n _ (by omega) (continuation h rs),hr d n xs (by omega) h]

def decode (xs : Cells) := (parse xs.length 0 xs).1

@[simp] theorem recover (x : Grove) : decode (code 0 x) = x := by
  have H := roundTrip x 0 _ [] (Nat.le_refl _) trivial
  rw [List.append_nil] at H
  exact congrArg Prod.fst H

def treeCmp (f : Nat → Nat → Ordering) : Grove → Grove → Ordering
  | .nil,.nil => .eq
  | .nil,.cons .. => .lt
  | .cons ..,.nil => .gt
  | .cons a cs rs,.cons b ds ss =>
    (payload f (markAt 0 a) (markAt 0 b)).then ((treeCmp f cs ds).then (treeCmp f rs ss))

theorem sameDepth (f : Nat → Nat → Ordering) (d : Nat) (a b : Label) :
    sign f (markAt d a) (markAt d b) = payload f (markAt 0 a) (markAt 0 b) := by
  simp only [sign,depthAt,Std.compare_self,Ordering.eq_then]
  cases a <;> cases b <;> rfl

-- At a proper prefix the next sibling or ancestor wins
-- solely by its depth. Ties resume at both suffixes.
theorem compareTail (f : Nat → Nat → Ordering) (x y : Grove) (d : Nat) (xs ys : Cells)
    (h : earlier d xs) (k : earlier d ys) :
    List.compareLex (sign f) (code d x ++ xs) (code d y ++ ys) =
      (treeCmp f x y).then (List.compareLex (sign f) xs ys) := by
  induction x generalizing y d xs ys with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ds ss =>
      cases xs with
      | nil => rfl
      | cons i xs =>
        simp only [earlier] at h
        simp [code,treeCmp,List.compareLex_cons_cons,sign,Nat.compare_eq_lt.mpr h]
  | cons a cs rs hc hr =>
    cases y with
    | nil =>
      cases ys with
      | nil => rfl
      | cons j ys =>
        simp only [earlier] at k
        simp [code,treeCmp,List.compareLex_cons_cons,sign,Nat.compare_eq_gt.mpr k]
    | cons b ds ss =>
      simp only [code,List.cons_append,List.append_assoc,List.compareLex_cons_cons,
        sameDepth,treeCmp,hc ds _ _ _ (continuation h rs) (continuation k ss),
        hr ss d xs ys h k,Ordering.then_assoc]

theorem compareCode (f : Nat → Nat → Ordering) (x y : Grove) :
    List.compareLex (sign f) (code 0 x) (code 0 y) = treeCmp f x y := by
  have H := compareTail f x y 0 [] [] trivial trivial
  rw [List.append_nil,List.append_nil] at H
  rw [H]
  cases treeCmp f x y <;> rfl

-- Compute the branching view directly on the section before
-- flattening. Stops are opaque. In particular a slot has no
-- children even when its argument has grandchildren.
def viewTree (b : Nat) (rank : Key → Nat) : Form → Grove
  | .nil => .nil
  | .stop a t arg rs =>
    let k := [a] :: [t] :: flat (unfoldAt a 1 arg)
    .cons (if a < b then .old k else .slot (rank k)) .nil (viewTree b rank rs)
  | .showAt l t cs rs => .cons (.node l t) (viewTree b rank cs) (viewTree b rank rs)

theorem serial (b : Nat) (rank : Key → Nat) (d : Nat) (x : Form) :
    code d (viewTree b rank x) = ((emit d x).map (classify b)).map (change rank) := by
  induction x generalizing d with
  | nil => rfl
  | stop a t arg rs _ ih =>
    by_cases h : a < b <;>
      simp only [viewTree,h,ite_true,ite_false,code,markAt,List.nil_append,emit,
        List.map_cons,classify,change,ih]
  | showAt l t cs rs hc hr =>
    simp only [viewTree,code,markAt,emit,List.map_cons,List.map_append,classify,change,hc,hr]

variable {w z : Word} {strict mode : Bool}

def branchAt (w : Word) (a v : Nat) : Grove :=
  viewTree a (names a (actual w v)).idxOf (headForm w v (children w v))

theorem atCode (good : accepted w strict = true) (a b v : Nat) (le : a ≤ b)
    (hv : v < w.length) (step : level w v = b ∨ level w v = b+1) :
    code 0 (branchAt w a v) = (localCall w a b v).head.code := by
  rw [localExact good a b v le hv step,← exactBody good v hv,branchAt,serial]
  rfl

theorem callerCode (good : accepted w strict = true) (u v : Nat)
    (hv : v < w.length) (le : level w u ≤ level w v) :
    code 0 (branchAt w (level w u) v) = (atCaller w u v).head.code :=
  atCode good _ _ _ (by omega) hv (by omega)

theorem decodeCaller (good : accepted w strict = true) (u v : Nat)
    (hv : v < w.length) (le : level w u ≤ level w v) :
    decode (atCaller w u v).head.code = branchAt w (level w u) v := by
  rw [← callerCode good u v hv le,recover]

def cross (M : Matrix) (i j : Nat) := M (.inl i) (.inr j)

theorem nativeBranches (good : accepted w strict = true) (other : accepted z mode = true)
    (a b c v j : Nat) (h : a ≤ b) (k : a ≤ c)
    (hv : v < w.length) (hj : j < z.length)
    (l : level w v = b ∨ level w v = b+1)
    (r : level z j = c ∨ level z j = c+1) :
    treeCmp (cross (joint (atKey (localCall w a b v).values)
        (atKey (localCall z a c j).values))) (branchAt w a v) (branchAt z a j) =
      compare (read w v true false) (read z j true false) := by
  rw [← compareCode,atCode good a b v h hv l,atCode other a c j k hj r]
  exact assembledSign good other a b c v j h k hv hj l r

-- Uniform in the joint table, since the right side is closed.
theorem guarded (good : accepted w strict = true) (u : Nat) (hu : u < w.length)
    (s : Symbol) (used : s ∈ support (level w) (colour w)
      (fun v => (atCaller w u v).head) u (children w u)) (M : Matrix) :
    treeCmp (cross M) (decode s.code) (decode (atCaller w u u).head.code) = .lt := by
  have g := allGuards good u hu s used
  rw [passes,beq_iff_eq] at g
  have a := complete good u hu
  obtain ⟨v,hv,rfl⟩ := (intervalSupport _ _ _ _ a.shape a.fits s).mp used
  have lt := Nat.lt_of_lt_of_le hv.2.1 a.fits
  have le := selectedLevel w v u hv.2.2.2
  rw [decodeCaller good u v lt le,decodeCaller good u u hu (by omega),← compareCode,
    callerCode good u v lt le,callerCode good u u hu (by omega)]
  change reads (atCaller w u v).head (atCaller w u u).head M = .lt
  rw [(callerExact good u v lt le).1,(callerExact good u u hu (by omega)).1] at g ⊢
  rw [independent] at g ⊢
  exact g

#print axioms roundTrip
#print axioms compareTail
#print axioms decodeCaller
#print axioms nativeBranches
#print axioms guarded
end BM4Tie.Branching

namespace BM4Tie.Branching
open BM4Names BM4CutWitness BM4Rise
variable {w z : Word} {strict mode : Bool}

-- Pull both calls into the same context using only the two
-- records and a common cut. Old names promoted at this cut
-- go before every existing slot. Do not recover the word.
def recut (a : Nat) (x : Call) : Call :=
  ⟨extend a x.head, BM4Rise.earlier a x.head ++ x.values⟩

def record (w : Word) (b v : Nat) : Call :=
  ⟨symbol b (actual w v),names b (actual w v)⟩

theorem recutRecord (w : Word) (a b v : Nat) (h : a ≤ b) :
    recut a (record w b v) = record w a v := by
  unfold recut record
  simp only [staged a b h,← splitTuple a b h]

theorem recordAt (good : accepted w strict = true) (u v : Nat)
    (hv : v < w.length) (le : level w u ≤ level w v) :
    atCaller w u v = record w (level w u) v := by
  unfold atCaller record
  rw [localExact good _ _ _ (by omega) hv (by omega),exactBody good _ hv]

theorem recutTwice (w : Word) (a b c v : Nat) (h : a ≤ b) (k : b ≤ c) :
    recut a (recut b (record w c v)) = recut a (record w c v) := by
  rw [recutRecord _ _ _ _ k,recutRecord _ _ _ _ h,recutRecord _ _ _ _ (Nat.le_trans h k)]

def test (x y : Call) :=
  treeCmp (cross (joint (atKey x.values) (atKey y.values)))
    (decode x.head.code) (decode y.head.code)

theorem readRecord (w : Word) (b v : Nat) :
    code 0 (branchAt w b v) = (record w b v).head.code := by
  rw [branchAt,serial]; rfl

theorem sameCut (good : accepted w strict = true) (other : accepted z mode = true)
    (a v j : Nat) (hv : v < w.length) (hj : j < z.length) :
    test (record w a v) (record z a j) =
      compare (read w v true false) (read z j true false) := by
  unfold test
  rw [← readRecord,← readRecord,recover,recover,← compareCode,readRecord,readRecord]
  rw [← pairSign good other a v j hv hj,nameAt,nameAt,finiteTable,← table]
  rfl

theorem mixed (good : accepted w strict = true) (other : accepted z mode = true)
    (a u v i j : Nat) (hv : v < w.length) (hj : j < z.length)
    (h : a ≤ level w u) (k : a ≤ level z i)
    (l : level w u ≤ level w v) (r : level z i ≤ level z j) :
    test (recut a (atCaller w u v)) (recut a (atCaller z i j)) =
      compare (read w v true false) (read z j true false) := by
  rw [recordAt good u v hv l,recordAt other i j hj r,recutRecord _ _ _ _ h,
    recutRecord _ _ _ _ k,sameCut good other _ _ _ hv hj]

theorem native (good : accepted w strict = true) (other : accepted z mode = true)
    (u v i j : Nat) (hv : v < w.length) (hj : j < z.length)
    (l : level w u ≤ level w v) (r : level z i ≤ level z j)
    (eq : level w v = level z j) :
    test (recut (min (level w u) (level z i)) (atCaller w u v))
         (recut (min (level w u) (level z i)) (atCaller z i j)) =
      compare (read w v false false) (read z j false false) := by
  rw [mixed good other _ _ _ _ _ hv hj (Nat.min_le_left _ _) (Nat.min_le_right _ _) l r,
    normRead,normRead,eq,equalBase,flatRead,flatRead]

namespace Witness
def x : Word := [(0,0,0),(1,1,1),(2,0,0),(3,1,1)]
def y : Word := x.take 3

set_option maxHeartbeats 3000000 in
theorem reversal :
    accepted x true = true ∧ accepted y true = true ∧
    compare (read x 1 false false) (read y 1 false false) = .gt ∧
    test (atCaller x 1 1) (atCaller y 0 1) = .lt ∧
    test (recut 0 (atCaller x 1 1)) (recut 0 (atCaller y 0 1)) = .gt := by
  decide +kernel
end Witness

#print axioms recutTwice
#print axioms mixed
#print axioms native
#print axioms Witness.reversal
end BM4Tie.Branching

namespace BM4Tie.Branching
open BM4Names BM4CutWitness BM4Rise BM4Scan
variable {w : Word} {strict : Bool}

-- Before lowering the cut, the caller has no free slot.
-- Afterwards its newly exposed arguments must participate
-- in the same joint comparison as those of the component.
theorem guardAfter (good : accepted w strict = true) (u v a : Nat)
    (hu : u < w.length) (h : a ≤ level w u)
    (seen : reports w u (children w u) v) :
    test (recut a (atCaller w u v)) (recut a (atCaller w u u)) = .lt := by
  have ok := complete good u hu
  have hv := Nat.lt_of_lt_of_le seen.2.1 ok.fits
  have le := selectedLevel w v u seen.2.2.2
  have used := (intervalSupport (fun j => (atCaller w u j).head)
    w u _ ok.shape ok.fits (atCaller w u v).head).mpr ⟨v,seen,rfl⟩
  have g := allGuards good u hu _ used
  rw [passes,beq_iff_eq,(callerExact good u v hv le).1,
    (callerExact good u u hu (by omega)).1,independent] at g
  rw [mixed good good _ _ _ _ _ hv hu h h le (by omega)]
  exact g

#print axioms guardAfter
end BM4Tie.Branching

namespace BM4Tie.Branching
open BM4Names BM4CutWitness BM4Rise BM4Scan
variable {w : Word} {strict : Bool}

-- A finite table on the two recut codes suffices.
-- Only cross entries at places actually used matter.
def compatible (x y : Call) (M : Matrix) :=
  ∀ i ∈ args x.head.code, ∀ j ∈ args y.head.code,
    cross M i j = compare (atKey x.values i) (atKey y.values j)

def byTable (x y : Call) (M : Matrix) :=
  treeCmp (cross M) (decode x.head.code) (decode y.head.code)

theorem coherentGuard (good : accepted w strict = true) (u v a : Nat)
    (hu : u < w.length) (h : a ≤ level w u)
    (seen : reports w u (children w u) v) (M : Matrix)
    (ok : compatible (recut a (atCaller w u v)) (recut a (atCaller w u u)) M) :
    byTable (recut a (atCaller w u v)) (recut a (atCaller w u u)) M = .lt := by
  have g := guardAfter good u v a hu h seen
  have hv := Nat.lt_of_lt_of_le seen.2.1 (complete good u hu).fits
  have le := selectedLevel w v u seen.2.2.2
  rw [recordAt good u v hv le,recordAt good u u hu (by omega),
    recutRecord _ _ _ _ h,recutRecord _ _ _ _ h] at ok g ⊢
  unfold test at g
  unfold byTable
  rw [← readRecord,← readRecord,recover,recover,← compareCode,readRecord,readRecord] at g ⊢
  exact (onLists _ _ _ _ ok).trans g

theorem finiteGuard (good : accepted w strict = true) (u v a : Nat)
    (hu : u < w.length) (h : a ≤ level w u)
    (seen : reports w u (children w u) v) :
    byTable (recut a (atCaller w u v)) (recut a (atCaller w u u))
      (compressed (inst w a v) (inst w a u)) = .lt := by
  apply coherentGuard good u v a hu h seen
  have hv := Nat.lt_of_lt_of_le seen.2.1 (complete good u hu).fits
  rw [recordAt good u v hv (selectedLevel w v u seen.2.2.2),recordAt good u u hu (by omega),
    recutRecord _ _ _ _ h,recutRecord _ _ _ _ h]
  intro i hi j hj
  exact matrix (inst w a v) (inst w a u) (.inl i) (.inr j)
    ((full _ _).mp hi) ((full _ _).mp hj)

namespace Witness
def sample : Word := [(0,0,0),(1,1,1),(2,2,2),(3,0,0),(4,1,1),
  (2,2,1),(3,3,2),(4,0,0),(4,0,0)]
def left := recut 0 (atCaller sample 1 5)
def right := recut 0 (atCaller sample 1 1)
def separated := joint (fun i => [[i+2]]) (fun j => [[j]])

set_option maxHeartbeats 6000000 in
theorem lostOverlap :
    accepted sample true = true ∧
    caller sample 5 = some 1 ∧ colour sample 5 = colour sample 1 ∧
    left.values = [[[0],[0]]] ∧
    right.values = [[[0],[0]],[[0],[0],[1,0,1,1]]] ∧
    test left right = .lt ∧ byTable left right separated = .gt := by
  have g : accepted sample true = true := by decide +kernel
  have z (v : Nat) (hv : v < sample.length) (h : level sample 1 ≤ level sample v) :
      recut 0 (atCaller sample 1 v) = record sample 0 v := by
    rw [recordAt g _ _ hv h,recutRecord _ _ _ _ (Nat.zero_le _)]
  unfold left right
  rw [z 5 (by decide) (by decide),z 1 (by decide) (by decide)]
  let e : Key := [[0],[0]]
  let t : Key := [[0],[0],[1,0,1,1]]
  have keys : places (args ((actual sample 1).map (classify 0))) = [e,t] := by
    apply sortedAs _ _ (by decide +kernel) (by decide +kernel)
    intro a
    have raw : args ((actual sample 1).map (classify 0)) = [t,e,e] := by decide +kernel
    rw [raw]; simp only [List.mem_cons,List.not_mem_nil]; grind
  unfold record symbol abstractBody names tuple
  rw [keys]
  exact ⟨g,by decide +kernel,by decide,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

theorem reported : reports sample 1 (children sample 1) 5 := by
  unfold reports
  decide +kernel

end Witness
#print axioms coherentGuard
#print axioms finiteGuard
#print axioms Witness.lostOverlap
#print axioms Witness.reported
end BM4Tie.Branching

/- A rising child can have arbitrarily many returns, each
with a list of exits of its own. Number the distinct returns
once. Keep repeated occurrences in the body. -/
namespace BM4Tie.Forks
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Branch
open BM4Branch.Reverse BM4Tie.Branching
variable {A : Type}

abbrev Row := List Key
abbrev Item := Key ⊕ Row
abbrev Items := List Item

-- Internal comparison keys for whole return rows. The
-- empty list marks the end of one exit, even an empty exit.
def packRow : Row → Key
  | [] => []
  | k::ks => [] :: (k.map (1 :: ·) ++ packRow ks)

theorem compareExit (k l : Key) (xs ys : Row) :
    compare (k.map (1 :: ·) ++ packRow xs) (l.map (1 :: ·) ++ packRow ys) =
      (compare k l).then (compare (packRow xs) (packRow ys)) := by
  induction k generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons => cases xs <;> rfl
  | cons i k ih =>
    cases l with
    | nil => cases ys <;> rfl
    | cons j l =>
      simp only [List.map_cons,List.cons_append,List.compare_cons_cons,
        Std.compare_self,Ordering.eq_then,ih,Ordering.then_assoc]

theorem packOrder (xs ys : Row) : compare (packRow xs) (packRow ys) = compare xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons i xs ih =>
    cases ys with
    | nil => rfl
    | cons j ys =>
      rw [packRow,packRow,List.compare_cons_cons,Std.compare_self,Ordering.eq_then,
        compareExit,ih,List.compare_cons_cons]

def asCell : Item → Cell Key
  | .inl x => .old 1 x
  | .inr row => .slot 1 (packRow row)

def raw (r : Nat) (xs : Items) : Body := .node 0 0 r :: xs.map asCell
def keys (xs : Items) := places (args (xs.map asCell))

def fetch (k : Key) : Items → Row
  | [] => []
  | .inl _ :: xs => fetch k xs
  | .inr row :: xs => if packRow row = k then row else fetch k xs

theorem found (xs : Items) (k : Key) (h : k ∈ keys xs) :
    Sum.inr (fetch k xs) ∈ xs ∧ packRow (fetch k xs) = k := by
  rw [keys,places_mem] at h
  induction xs with
  | nil => simp [args] at h
  | cons a xs ih =>
    cases a with
    | inl x =>
      obtain ⟨m,e⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ m,e⟩
    | inr row =>
      rw [fetch]; split
      · exact ⟨List.mem_cons_self,by assumption⟩
      · rename_i ne
        change k ∈ packRow row :: args (xs.map asCell) at h
        obtain ⟨m,e⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))
        exact ⟨List.mem_cons_of_mem _ m,e⟩

def addrAt (xs : Items) : Item → Key ⊕ Nat
  | .inl x => .inl x
  | .inr row => .inr ((keys xs).idxOf (packRow row))

def bodyAt (xs : Items) := xs.map (addrAt xs)

theorem symCode (r : Nat) (xs : Items) :
    BM4Placement.code r (keys xs).length id (bodyAt xs) = abstractBody (raw r xs) := by
  unfold BM4Placement.code bodyAt abstractBody raw
  simp only [List.map_map,List.map_cons]
  congr 3
  funext a; cases a <;> rfl

theorem inKeys {xs : Items} {row : Row} (h : Sum.inr row ∈ xs) :
    packRow row ∈ args (xs.map asCell) :=
  (memArg _ _).mpr ⟨1,List.mem_map.mpr ⟨_,h,rfl⟩⟩

theorem scope (xs : Items) (i : Nat) :
    Sum.inr i ∈ bodyAt xs ↔ i < (keys xs).length := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    cases a with
    | inl => contradiction
    | inr row =>
      cases eq
      exact List.idxOf_lt_length_iff.mpr ((places_mem _ _).mpr (inKeys ha))
  · intro hi
    have H := found xs _ (List.getElem_mem hi)
    apply List.mem_map.mpr
    refine ⟨_,H.1,?_⟩
    rw [addrAt,H.2]
    exact congrArg Sum.inr ((places_nd _).idxOf_getElem i hi)

def ok (xs : Items) :=
  xs.Pairwise (fun i j => sumCmp compare compare i j ≠ .lt) ∧
  ∀ row : Row, Sum.inr row ∈ xs → row.Pairwise (fun i j => compare i j ≠ .lt)

theorem decreasing (xs : Items) (h : ok xs) :
    (bodyAt xs).Pairwise (fun i j => ext compare i j ≠ .lt) := by
  rw [bodyAt,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ h.1
  intro a b ha hb ne
  cases a <;> cases b <;> try exact ne
  change compare ((keys xs).idxOf _) ((keys xs).idxOf _) ≠ .lt
  rw [keys,rankSign _ _ _ (inKeys ha) (inKeys hb),packOrder]
  exact ne

def rowLeaf (A : Type) (xs : Row) := leaf A (2*xs.length) xs
theorem rowLayout (xs : List X) : layout book (2*xs.length) xs := by simp [layout,book]

def build (A : Type) (r : Nat) (xs : Items) : Branch A Key 1 :=
  ⟨2*(keys xs).length+1,leaf A (2*(bodyAt xs).length) (bodyAt xs),
    abstractBody (raw r xs),(keys xs).map fun k => (rowLeaf A (fetch k xs),k)⟩

theorem buildKeys (A : Type) (r : Nat) (xs : Items) :
    (build A r xs).keys = keys xs := by simp [Branch.keys,build,Function.comp_def]

theorem buildSigns (e : Env A) (r : Nat) (xs ys : Items) :
    signs (rules r book) e compare (build A r xs) (build A r ys) := by
  intro p hp q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (leafOrder r book e compare _ _ _ _ (rowLayout _) (rowLayout _)).trans
    (by rw [← List.compare_eq_compareLex,← packOrder,(found xs i hi).2,(found ys j hj).2])

theorem valid (A : Type) (r : Nat) (xs : Items) : Valid book (build A r xs) := by
  constructor
  · simp [build,book,show ∀ n : Nat, (2*n+1)/2=n by intro n; omega]
  · rw [buildKeys]
    refine ⟨rfl,?_⟩
    rw [List.pairwise_iff_getElem]
    exact increasing _
  · intro i hi
    exact (full (raw r xs) i).mp hi

theorem admits (e : Env A) (r : Nat) (xs : Items) (h : ok xs) :
    admitted (rules r book) e 2 compare (build A r xs).term := by
  let x := build A r xs
  have v := valid A r xs
  refine ⟨?_,candidateOk r book e compare x v (buildSigns e r xs xs),?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hs
    · refine ⟨?_,leafAdmitted r book e (ext compare) _ _ (rowLayout _) (decreasing xs h)⟩
      change fullBlock 1 ((keys xs).map _).length (leaf A _ (bodyAt xs))
      rw [List.length_map]
      constructor
      · refine ⟨by simp,?_,by simp⟩
        intro a ha
        cases a with
        | inl => trivial
        | inr i => exact (scope xs i).mp ha
      · intro i hi bad
        exact bad.2.1 (.inr i) ((scope xs i).mpr hi) rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      have u := leafAdmitted r book e compare _ _ (rowLayout _) (h.2 _ (found xs i hi).1)
      exact ⟨BM4Lead.retainedFull 1 (rowLeaf A (fetch i xs)),(admission (rules r book) (identical e) _
        (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl) _).mpr u⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hs
    · exact exitsOpen r book e compare x v _ _ (rowLayout _)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact exitsOpen r book e compare x v _ ((fetch i xs).map Sum.inl)
        (by simpa [layout] using rowLayout (fetch i xs))

theorem order (e : Env A) (r : Nat) (xs ys : Items) :
    cmp (rules r book) e 2 2 compare (build A r xs).term (build A r ys).term =
      List.compareLex (sumCmp compare compare) xs ys := by
  have body : correct (rules r book) e compare (build A r xs).body (build A r ys).body
      (build A r xs).name (build A r ys).name := by
    have H := leafCorrect r (keys xs).length (keys ys).length book e compare id
      (fun _ _ => rfl) _ _ (bodyAt xs) (bodyAt ys) (rowLayout _) (rowLayout _)
    rw [symCode,symCode] at H
    exact H
  rw [branchOrder r book e compare _ _ (valid A r xs) (valid A r ys)
    ⟨buildSigns e r xs xs,buildSigns e r xs ys,buildSigns e r ys xs,buildSigns e r ys ys⟩ body]
  unfold Branch.call
  rw [buildKeys,buildKeys]
  change reads (abstractBody (raw r xs)) (abstractBody (raw r ys))
    (BM4Names.joint (atKey (BM4Names.tuple (raw r xs))) (atKey (BM4Names.tuple (raw r ys)))) = _
  rw [table,direct,raw,raw,List.compareLex_cons_cons]
  have self : sign (compare (α:=Key)) (.node 0 0 r) (.node 0 0 r) = .eq := by
    simp [sign,dep,payload]
  rw [self,Ordering.eq_then]
  have single (a b : Item) : sign compare (asCell a) (asCell b) = sumCmp compare compare a b := by
    cases a <;> cases b <;> simp [sign,dep,payload,asCell,sumCmp,packOrder]
  clear body
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,List.compareLex_cons_cons,
        single,ih]

-- Read the occurrences in the order in which the caller
-- sees them, before collecting equal rows into a single key.
def oldList : Row → Grove
  | [] => .nil
  | k::ks => .cons (.old k) .nil (oldList ks)

def children (r : Nat) : Items → Grove
  | [] => .nil
  | .inl x :: xs => .cons (.old x) .nil (children r xs)
  | .inr row :: xs => .cons (.node 0 r) (oldList row) (children r xs)

def shapeOf (r : Nat) (xs : Items) : Grove :=
  .cons (.node 0 r) (.cons (.node 1 r) (children r xs) .nil) .nil

theorem oldCmp (f : Nat → Nat → Ordering) (xs ys : Row) :
    treeCmp f (oldList xs) (oldList ys) = compare xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys => rw [oldList,oldList,treeCmp,ih,List.compare_cons_cons]; rfl

theorem childCmp (r : Nat) (f : Nat → Nat → Ordering) (xs ys : Items) :
    treeCmp f (children r xs) (children r ys) = List.compareLex (sumCmp compare compare) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons a => cases a <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => cases a <;> rfl
    | cons b ys =>
      cases a <;> cases b <;>
        simp [children,treeCmp,markAt,payload,oldCmp,ih,List.compareLex_cons_cons,sumCmp]

theorem agrees (e : Env A) (r : Nat) (f : Nat → Nat → Ordering) (xs ys : Items) :
    cmp (rules r book) e 2 2 compare (build A r xs).term (build A r ys).term =
      treeCmp f (shapeOf r xs) (shapeOf r ys) := by
  rw [order,← childCmp r f xs ys]
  have z (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  simp [shapeOf,treeCmp,markAt,payload,z]

def oldRead : Grove → Row
  | .cons (.old k) .nil rs => k :: oldRead rs
  | _ => []

def collect : Grove → Items
  | .nil => []
  | .cons (.old k) _ rs => .inl k :: collect rs
  | .cons _ cs rs => .inr (oldRead cs) :: collect rs

def inspect : Grove → Items
  | .cons _ (.cons _ cs _) _ => collect cs
  | _ => []

theorem back (r : Nat) (xs : Items) : inspect (shapeOf r xs) = xs := by
  have E (ys : Row) : oldRead (oldList ys) = ys := by
    induction ys <;> simp [oldRead,oldList, *]
  change collect (children r xs) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [children,collect,E,ih]

def goodRow : Item → Bool
  | .inl _ => true
  | .inr xs => decide (xs.Pairwise (fun i j => compare i j ≠ .lt))

def check (xs : Items) :=
  decide (xs.Pairwise (fun i j => sumCmp compare compare i j ≠ .lt)) && xs.all goodRow

theorem checkIff (xs : Items) : check xs = true ↔ ok xs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,ok]
  constructor
  · intro h
    exact ⟨h.1,fun row hr => of_decide_eq_true (h.2 _ hr)⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro a ha
    cases a with
    | inl => rfl
    | inr row => exact decide_eq_true (h.2 row ha)

def readRows (r : Nat) (cs : Cells) : Option Items :=
  let xs := inspect (Branching.decode cs)
  if check xs && decide (Branching.code 0 (shapeOf r xs) = cs) then some xs else none

theorem readIff (r : Nat) (cs : Cells) (xs : Items) :
    readRows r cs = some xs ↔ Branching.code 0 (shapeOf r xs) = cs ∧ ok xs := by
  constructor
  · unfold readRows
    simp only [Bool.and_eq_true,decide_eq_true_eq,checkIff]
    split
    · rename_i ht; intro h; cases h
      simp only [Bool.and_eq_true,decide_eq_true_eq,checkIff] at ht
      exact And.symm ht
    · simp
  · rintro ⟨rfl,h⟩
    simp [readRows,Branching.recover,back,checkIff,h]

open BM4CutWitness BM4Rise

def fromWord (r : Nat) (w : Word) (u : Nat) :=
  readRows r (atCaller w u u).head.code

theorem admissionOf {xs : Items} {r : Nat} {w : Word} {u : Nat}
    (e : Env A) (h : fromWord r w u = some xs) :
    admitted (rules r book) e 2 compare (build A r xs).term :=
  admits e r xs ((readIff _ _ _).mp h).2

theorem nativeOrder {w z : Word} {strict mode : Bool}
    (g : accepted w strict = true) (h : accepted z mode = true)
    (u v : Nat) (hu : u < w.length) (hv : v < z.length) (eq : level w u = level z v)
    {r : Nat} {xs ys : Items} (e : Env A)
    (l : fromWord r w u = some xs) (k : fromWord r z v = some ys) :
    cmp (rules r book) e 2 2 compare (build A r xs).term (build A r ys).term =
      compare (read w u false false) (read z v false false) := by
  have S := sameCut g h (level w u) u v hu hv
  have Y := ((readIff _ _ _).mp k).1
  have X := ((readIff _ _ _).mp l).1
  rw [recordAt g u u hu (by omega)] at X
  rw [recordAt h v v hv (by omega),← eq] at Y
  unfold Branching.test at S
  rw [← X,← Y,Branching.recover,Branching.recover,normRead,normRead,eq,equalBase,
    ← flatRead,← flatRead] at S
  exact (agrees e r _ xs ys).trans S

namespace Trial
def w : Word := [(0,0,0),(1,1,1),(2,2,1),
  (3,1,1),(4,0,0),(4,0,0),(3,1,1),(4,0,0),(3,1,1),(4,0,0),(3,1,1),(3,0,0)]
def k : Key := [[0],[0]]
def xs : Items := [.inr [k,k],.inr [k],.inr [k],.inr [],.inl k]

set_option maxHeartbeats 6000000 in
theorem repeated : accepted w true = true ∧ fromWord 1 w 1 = some xs := by
  decide +kernel

end Trial
#print axioms admits
#print axioms order
#print axioms readIff
#print axioms admissionOf
#print axioms nativeOrder
#print axioms Trial.repeated
end BM4Tie.Forks

namespace BM4Tie.Forks
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Branch
open BM4Branch.Reverse
variable {A X : Type}

theorem leafNecessary (e : Env A) (c : Cmp X) (r : Nat) (xs : List X)
    (h : admitted (rules r book) e 1 c (leaf A (2*xs.length) xs)) :
    xs.Pairwise (fun i j => c i j ≠ .lt) := by
  let z : Head A 0 X := ⟨2*xs.length,[],xs,[]⟩
  let v := BM4Section.view e z (rectangle (rules r book) e c z z)
  let w := selfPair v
  have H := ((checks r book v).mp h.2.1).2.2
  rw [ordinalLayout book w false xs.length (rowLayout xs),List.pairwise_iff_getElem] at H
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  have u := H i j (by simpa [rowList] using hi) (by simpa [rowList] using hj) ij
  simp only [rowList,List.getElem_map,List.getElem_range] at u
  change (compare r r).then (lookup (grid c xs xs) i j .eq) ≠ .lt at u
  rwa [Std.compare_self,Ordering.eq_then,gridLookup _ _ _ _ _ _ hi hj] at u

theorem packedLookup (xs : Items) (row : Row) (h : Sum.inr row ∈ xs) :
    fetch (packRow row) xs = row := by
  have f := (found xs (packRow row) ((places_mem _ _).mpr (inKeys h))).2
  apply Std.LawfulEqOrd.compare_eq_iff_eq.mp
  rw [← packOrder,f,Std.compare_self]

theorem necessary (e : Env A) (r : Nat) (xs : Items)
    (h : admitted (rules r book) e 2 compare (build A r xs).term) : ok xs := by
  constructor
  · have H := leafNecessary e (ext compare) r (bodyAt xs)
      (h.1 ((build A r xs).sons.length,(build A r xs).body) List.mem_cons_self).2
    rw [bodyAt,List.pairwise_map] at H
    apply List.Pairwise.imp_of_mem _ H
    intro a b ha hb ne
    cases a <;> cases b <;> try exact ne
    change compare ((keys xs).idxOf _) ((keys xs).idxOf _) ≠ .lt at ne
    rwa [keys,rankSign _ _ _ (inKeys ha) (inKeys hb),packOrder] at ne
  · intro row hr
    have H : (rowLeaf A row,packRow row) ∈ (build A r xs).sons := by
      exact List.mem_map.mpr ⟨_,(places_mem _ _).mpr (inKeys hr),
        by rw [packedLookup xs row hr]⟩
    have K : (0,retained A 1 (rowLeaf A row)) ∈ (build A r xs).head.kids :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,H,rfl⟩)
    have hd := (admission (rules r book) (identical e) 1
      (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl)
        (rowLeaf A row)).mp (h.1 _ K).2
    exact leafNecessary e compare r row hd

theorem exactAdmission (e : Env A) (r : Nat) (xs : Items) :
    admitted (rules r book) e 2 compare (build A r xs).term ↔ check xs = true :=
  ⟨fun h => (checkIff xs).mpr (necessary e r xs h),
   fun h => admits e r xs ((checkIff xs).mp h)⟩

#print axioms exactAdmission
end BM4Tie.Forks

namespace BM4Tie.Forks
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Branch BM4Lead
open BM4Branch.Reverse BM4Rise
variable {A : Type} {n m : Nat}

-- A comparison key for a term beginning with a rise.
-- Every exit row has a smaller key.
def ceilingKey : Key := [[1]]
theorem belowTop (xs : Row) : compare (packRow xs) ceilingKey = .lt := by
  cases xs <;> rfl

def capBody (r : Nat) : Body := [.node 0 0 r,.slot 1 ceilingKey]

def cap (r : Nat) (x : Tree A (n+1) Key) : Branch A Key (n+1) :=
  ⟨3,unitHead (cfg r) A n (.inr 0),abstractBody (capBody r),[(x,ceilingKey)]⟩

theorem capValid (r : Nat) (x : Tree A (n+1) Key) : Valid book (cap r x) := by
  refine ⟨by simp [cap,book],⟨?_,by simp [Branch.keys,cap]⟩,?_⟩
  · change 1 = (places [ceilingKey]).length
    simp [places,unique]
  exact fun i hi => (full (capBody r) i).mp hi

theorem startsAt (A : Type) (r : Nat) (xs : Items) :
    Leads book A (n:=2) (X:=Key) (build A r xs).term 1 := by
  let x := build A r xs
  refine .next x.head 0 ((List.range x.sons.length).map fun i => .inr ⟨.inr (i+1),[]⟩)
    [] (valid A r xs).tag (by simp [Branch.head]) ?_
  exact towerLeads (cfg r) A _ (bodyAt xs) (rowLayout _) 0

def bare (A : Type) (n s : Nat) (xs : List (Key ⊕ Nat)) : Tree A (n+1) (Key ⊕ Nat) :=
  .inr ⟨s,[],xs,[]⟩

theorem bareCorrect (r a b s t : Nat) (e : Env A) (xs ys : List (Key ⊕ Nat))
    (l : layout book s xs) (k : layout book t ys) :
    correct (rules r book) e compare (bare A n s xs) (bare A m t ys)
      (code r a id xs) (code r b id ys) := by
  intro u v _ _
  rw [leafReads _ _ _ id compare (fun _ _ => rfl)]
  let i : Head A n (Key ⊕ Nat) := ⟨s,[],xs.map (place u),[]⟩
  let j : Head A m (Key ⊕ Nat) := ⟨t,[],ys.map (place v),[]⟩
  let w := BM4Placement.joint (rules r book) e (ext compare) i j
  unfold bodySign bare
  rw [BM4Section.act,BM4Section.act,Sum.map_inr,Sum.map_inr,cmp]
  change signList (family r w) (BM4Last.expand book w false)
    (BM4Last.expand book w true) = _
  rw [ordinalLayout book w false (xs.map (place u)).length (by rw [List.length_map]; exact l),
    ordinalLayout book w true (ys.map (place v)).length (by rw [List.length_map]; exact k)]
  exact rowOrder r w _ _ _ rfl

theorem squareTop (r : Nat) (e : Env A) (xs : Items) (y : Tree A (n+1) Key)
    (lead : Leads book A (n:=n+1) (X:=Key) y 1)
    (self : cmp (rules r book) e (n+1) (n+1) compare y y = .eq) :
    Square (rules r book) e compare (build A r xs) (cap r y) := by
  refine ⟨buildSigns e r xs xs,?_,?_,?_⟩
  · intro p hp q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain rfl := List.mem_singleton.mp hq
    have H := separates r e compare
      (towerLeads (cfg r) A _ (fetch i xs) (rowLayout _) 0) lead (by decide)
    exact H.trans (by change .lt = compare i ceilingKey; rw [← (found xs i hi).2,belowTop])
  · intro p hp q hq
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have H := greater r e compare lead
      (towerLeads (cfg r) A _ (fetch i xs) (rowLayout _) 0) (by decide)
    exact H.trans (by
      change .gt = compare ceilingKey i
      rw [Std.OrientedOrd.eq_swap,← (found xs i hi).2,belowTop]; rfl)
  · intro p hp q hq
    obtain rfl := List.mem_singleton.mp hp
    obtain rfl := List.mem_singleton.mp hq
    exact self.trans Std.compare_self.symm

theorem topCode (r : Nat) :
    code r 1 id [.inr 0] = abstractBody (capBody r) := by
  have E : BM4Names.tuple (capBody r) = [ceilingKey] := by
    change places [ceilingKey] = _
    simp [places,unique]
  rw [abstractBody,E]
  rfl

theorem topSign (r : Nat) (xs : Items) :
    direct (raw r xs) (capBody r) = .lt ∧ direct (capBody r) (raw r xs) = .gt := by
  have S (i : Item) : sign compare (asCell i) (.slot 1 ceilingKey) = .lt ∧
      sign compare (.slot 1 ceilingKey) (asCell i) = .gt := by
    cases i with
    | inl => exact ⟨rfl,rfl⟩
    | inr row =>
      have rev : compare ceilingKey (packRow row) = .gt := by
        rw [Std.OrientedOrd.eq_swap,belowTop]; rfl
      simp [sign,dep,payload,asCell,belowTop,rev]
  have E : sign (compare (α:=Key)) (.node 0 0 r) (.node 0 0 r) = .eq := by
    simp [sign,dep,payload]
  cases xs with
  | nil => simp only [direct,raw,capBody,List.compareLex_cons_cons,E,List.map_nil,
      List.compareLex_nil_cons,List.compareLex_cons_nil,Ordering.eq_then,and_self]
  | cons i xs =>
    simp only [direct,raw,capBody,List.compareLex_cons_cons,E,List.map_cons,
      (S i).1,(S i).2,Ordering.eq_then,Ordering.lt_then,Ordering.gt_then,and_self]

theorem againstCap (r : Nat) (e : Env A) (xs : Items) (y : Tree A (n+1) Key)
    (lead : Leads book A (n:=n+1) (X:=Key) y 1)
    (self : cmp (rules r book) e (n+1) (n+1) compare y y = .eq) :
    cmp (rules r book) e 2 (n+2) compare (build A r xs).term (rise (cfg r) n y) = .lt ∧
    cmp (rules r book) e (n+2) 2 compare (rise (cfg r) n y) (build A r xs).term = .gt := by
  have H := squareTop r e xs y lead self
  have l := bareCorrect (n:=0) (m:=n) r (keys xs).length 1 _ 2 e
    (bodyAt xs) [.inr 0] (rowLayout _) (by simp [layout,book])
  have k := bareCorrect (n:=n) (m:=0) r 1 (keys xs).length 2 _ e
    [.inr 0] (bodyAt xs) (by simp [layout,book]) (rowLayout _)
  rw [symCode,topCode] at l k
  have X := branchOrder r book e compare (build A r xs) (cap r y)
    (valid _ _ _) (capValid _ _) H l
  have Y := branchOrder r book e compare (cap r y) (build A r xs)
    (capValid _ _) (valid _ _ _) ⟨H.rr,H.rl,H.lr,H.ll⟩ k
  have E : (cap r y).keys = BM4Names.tuple (capBody r) := by
    change [ceilingKey] = places [ceilingKey]
    simp [places,unique]
  unfold Branch.call at X Y
  rw [buildKeys,E] at X Y
  exact ⟨X.trans ((table (raw r xs) (capBody r)).trans (topSign r xs).1),
    Y.trans ((table (capBody r) (raw r xs)).trans (topSign r xs).2)⟩

def stack (A : Type) (r : Nat) (xs : Items) : (i : Nat) → Tree A (i+2) Key
  | 0 => (build A r xs).term
  | i+1 => rise (cfg r) (i+1) (stack A r xs i)

theorem oneLead (A : Type) (r : Nat) (xs : Items) (i : Nat) :
    Leads book A (n:=i+2) (X:=Key) (stack A r xs i) 1 := by
  cases i with
  | zero => exact startsAt _ _ _
  | succ i => exact jumpLeads (cfg r) (i+1) (stack A r xs i)

def itemCmp : Cmp Item := sumCmp compare compare
theorem itemSigns : totalSigns itemCmp := by
  constructor
  · intro x; cases x <;> exact Std.compare_self
  · intro x y
    cases x <;> cases y <;> first | rfl | exact Std.OrientedOrd.eq_swap

theorem reflex (e : Env A) (r : Nat) (xs : Items) (i : Nat) :
    cmp (rules r book) e (i+2) (i+2) compare (stack A r xs i) (stack A r xs i) = .eq := by
  induction i with
  | zero => exact (order e r xs xs).trans (lexRefl itemCmp itemSigns.1 xs)
  | succ i ih =>
    exact (jumpOrder (cfg r) e compare (i+1) (i+1) (stack A r xs i) (stack A r xs i)
      ⟨ih,ih,by change cmp (rules r book) e _ _ compare _ _ = _; simp [Config.rule,cfg,ih]⟩).trans ih

theorem stackOrder (e : Env A) (r : Nat) (xs ys : Items) (i j : Nat) :
    cmp (rules r book) e (i+2) (j+2) compare (stack A r xs i) (stack A r ys j) =
      (compare i j).then (List.compareLex itemCmp xs ys) := by
  match i,j with
  | 0,0 => exact order e r xs ys
  | 0,j+1 =>
    exact (againstCap r e xs (stack A r ys j) (oneLead A r ys j) (reflex e r ys j)).1
  | i+1,0 =>
    exact (againstCap r e ys (stack A r xs i) (oneLead A r xs i) (reflex e r xs i)).2
  | i+1,j+1 =>
    have H : coherent (rules r book) e compare (stack A r xs i) (stack A r ys j) := by
      refine ⟨reflex e r xs i,reflex e r ys j,?_⟩
      rw [stackOrder e r ys xs j i,stackOrder e r xs ys i j,Ordering.swap_then,
        lexSwap itemCmp itemSigns.2 ys xs,Std.OrientedOrd.eq_swap (a:=j) (b:=i)]
    exact (jumpOrder (cfg r) e compare (i+1) (j+1) (stack A r xs i) (stack A r ys j) H).trans
      ((stackOrder e r xs ys i j).trans (by
        rcases Nat.lt_trichotomy i j with h|rfl|h
        · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]
        · simp
        · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]))

termination_by i+j
decreasing_by all_goals omega

theorem stackAdmission (e : Env A) (r : Nat) (xs : Items) (i : Nat) :
    admitted (rules r book) e (i+2) compare (stack A r xs i) ↔ check xs = true := by
  induction i with
  | zero => exact exactAdmission e r xs
  | succ i ih =>
    constructor
    · intro h
      have u := (h.1 (0,retained A (i+2) (stack A r xs i)) (by simp [wrapper])).2
      exact ih.mp ((admission (rules r book) (identical e) (i+2)
        (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl)
        (stack A r xs i)).mp u)
    · intro h
      exact jumpAdmitted (cfg r) e compare (i+1) (stack A r xs i) (ih.mpr h)
        (reflex e r xs i) ((stackOrder e r xs xs i (i+1)).trans
          (by rw [Nat.compare_eq_lt.mpr (Nat.lt_succ_self i)]; rfl))

#print axioms againstCap
#print axioms stackOrder
#print axioms stackAdmission
end BM4Tie.Forks

namespace BM4Tie.Forks
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Branch
open BM4Branch.Reverse BM4Rise BM4CutWitness BM4Tie.Branching
variable {A : Type}

def crown (r : Nat) (cs : Grove) :=
  Grove.cons (.node 0 r) (.cons (.node 1 r) cs .nil) .nil

def formAt (r : Nat) (xs : Items) : Nat → Grove
  | 0 => shapeOf r xs
  | i+1 => crown r (formAt r xs i)

theorem crownCmp (r : Nat) (f : Nat → Nat → Ordering) (xs ys : Grove) :
    treeCmp f (crown r xs) (crown r ys) = treeCmp f xs ys := by
  have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  simp [crown,treeCmp,markAt,payload,E]

theorem short (r : Nat) (f : Nat → Nat → Ordering) (xs : Items) (g : Grove) :
    treeCmp f (children r xs) (crown r g) = .lt ∧
    treeCmp f (crown r g) (children r xs) = .gt := by
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs =>
    cases a with
    | inl => exact ⟨rfl,rfl⟩
    | inr row =>
      cases row <;> simp [crown,treeCmp,children,oldList,markAt,payload]

theorem flatOrder (r : Nat) (f : Nat → Nat → Ordering) (xs ys : Items) (i j : Nat) :
    treeCmp f (formAt r xs i) (formAt r ys j) =
      (compare i j).then (List.compareLex itemCmp xs ys) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (crownCmp r f (children r xs) (children r ys)).trans (childCmp r f xs ys)
    | succ j =>
      apply (crownCmp r f (children r xs) (formAt r ys j)).trans
      cases j with
      | zero => exact (short r f xs (children r ys)).1
      | succ j => exact (short r f xs (formAt r ys j)).1
  | succ i ih =>
    cases j with
    | zero =>
      apply (crownCmp r f (formAt r xs i) (children r ys)).trans
      cases i with
      | zero => exact (short r f ys (children r xs)).2
      | succ i => exact (short r f ys (formAt r xs i)).2
    | succ j =>
      rw [formAt,formAt,crownCmp,ih]
      rcases Nat.lt_trichotomy i j with h|rfl|h
      · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]
      · simp
      · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]

-- Peel a further wrapper only when the next row contains
-- another rise. An empty exit list is a genuine return.
def peel : Grove → Nat × Items
  | .cons _ (.cons _ (.cons a (.cons (.node l t) cs .nil) .nil) .nil) .nil =>
    let p := peel (.cons a (.cons (.node l t) cs .nil) .nil)
    (p.1+1,p.2)
  | g => (0,inspect g)
termination_by g => sizeOf g
decreasing_by simp_wf; omega

theorem peelCrown (r : Nat) (g : Grove) :
    peel (crown r (crown r g)) = ((peel (crown r g)).1+1,(peel (crown r g)).2) := by
  unfold crown; rw [peel]

theorem peelShape (r : Nat) (xs : Items) : peel (shapeOf r xs) = (0,xs) := by
  have h : peel (shapeOf r xs) = (0,inspect (shapeOf r xs)) := by
    cases xs with
    | nil => rw [shapeOf,children,peel] <;> simp
    | cons a xs =>
      cases a with
      | inl => rw [shapeOf,children,peel] <;> simp
      | inr row => cases row <;> rw [shapeOf,children,oldList,peel] <;> simp
  rw [h,back]

theorem peelForm (r : Nat) (xs : Items) (i : Nat) : peel (formAt r xs i) = (i,xs) := by
  induction i with
  | zero => exact peelShape r xs
  | succ i ih =>
    have H : ∃ g, formAt r xs i = crown r g := by
      cases i <;> exact ⟨_,rfl⟩
    obtain ⟨g,hg⟩ := H
    rw [formAt,hg,peelCrown,← hg,ih]

def decodeStack (r : Nat) (cs : Cells) : Option (Nat × Items) :=
  let p := peel (Branching.decode cs)
  if check p.2 && decide (Branching.code 0 (formAt r p.2 p.1) = cs) then some p else none

theorem stackIff (e : Env A) (r : Nat) (cs : Cells) (i : Nat) (xs : Items) :
    decodeStack r cs = some (i,xs) ↔
      Branching.code 0 (formAt r xs i) = cs ∧
      admitted (rules r book) e (i+2) compare (stack A r xs i) := by
  rw [stackAdmission]
  constructor
  · intro h
    unfold decodeStack at h
    simp only at h
    split at h
    · rename_i ht
      rw [Option.some.inj h] at ht
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
      exact ht.symm
    · contradiction
  · rintro ⟨rfl,h⟩
    simp [decodeStack,Branching.recover,peelForm,h]

def scan (r : Nat) (w : Word) (u : Nat) :=
  decodeStack r (atCaller w u u).head.code

theorem stackNative {w z : Word} {strict mode : Bool}
    (g : accepted w strict = true) (h : accepted z mode = true)
    (u v : Nat) (hu : u < w.length) (hv : v < z.length) (eq : level w u = level z v)
    {r i j : Nat} {xs ys : Items} (e : Env A)
    (l : scan r w u = some (i,xs)) (k : scan r z v = some (j,ys)) :
    cmp (rules r book) e (i+2) (j+2) compare (stack A r xs i) (stack A r ys j) =
      compare (read w u false false) (read z v false false) := by
  have S := sameCut g h (level w u) u v hu hv
  have Y := ((stackIff e _ _ _ _).mp k).1
  have X := ((stackIff e _ _ _ _).mp l).1
  rw [recordAt g u u hu (by omega)] at X
  rw [recordAt h v v hv (by omega),← eq] at Y
  unfold Branching.test at S
  rw [← X,← Y,Branching.recover,Branching.recover,flatOrder,normRead,normRead,eq,equalBase,
    ← flatRead,← flatRead] at S
  exact (stackOrder e r xs ys i j).trans S

namespace Trial
def wrapped : Word := [(0,0,0),(1,1,1),(2,2,1),(3,1,1),(4,2,1),
  (5,1,1),(6,0,0),(6,0,0),(5,1,1),(6,0,0),(5,1,1),(6,0,0),(5,1,1),(5,0,0)]

set_option maxHeartbeats 6000000 in
theorem coded :
    accepted wrapped true = true ∧
    Branching.code 0 (formAt 1 xs 1) = (atCaller wrapped 1 1).head.code := by
  decide +kernel

theorem both (e : Env A) :
    scan 1 w 1 = some (0,xs) ∧ scan 1 wrapped 1 = some (1,xs) ∧
    admitted (rules 1 book) e 3 compare (stack A 1 xs 1) ∧
    compare (read w 1 false false) (read wrapped 1 false false) = .lt := by
  have a := (readIff _ _ _).mp repeated.2
  have b := (stackAdmission e 1 xs 1).mpr ((checkIff xs).mpr a.2)
  have l : scan 1 w 1 = some (0,xs) :=
    (stackIff e _ _ _ _).mpr ⟨a.1,admissionOf e repeated.2⟩
  have k : scan 1 wrapped 1 = some (1,xs) := (stackIff e _ _ _ _).mpr ⟨coded.2,b⟩
  refine ⟨l,k,b,?_⟩
  rw [← stackNative repeated.1 coded.1 1 1 (by decide) (by decide) rfl e l k,stackOrder]
  rfl
end Trial
#print axioms flatOrder
#print axioms stackIff
#print axioms stackNative
#print axioms Trial.both
end BM4Tie.Forks

/- Each rise can have independently branching returns.
Height is a bound. A terminal row may occur at any height. -/
namespace BM4Tie.Nested
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Branch BM4Lead
open BM4Branch.Reverse BM4Tie.Forks
variable {A : Type} {n m : Nat}

def tag : Item → Key
  | .inl k => [] :: k
  | .inr p => [1] :: packRow p

def terminal (xs : Row) : Row := [] :: xs
def raisedKey (xs : Items) : Row := [[1]] :: xs.map tag

theorem tagSign (a b : Item) : compare (tag a) (tag b) = itemCmp a b := by
  cases a <;> cases b <;>
    simp [tag,itemCmp,sumCmp,List.compare_cons_cons,packOrder]

theorem raisedSign (xs ys : Items) :
    compare (raisedKey xs) (raisedKey ys) = List.compareLex itemCmp xs ys := by
  rw [raisedKey,raisedKey,List.compare_cons_cons,Std.compare_self,Ordering.eq_then,
    List.compare_eq_compareLex]
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys => rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,
        List.compareLex_cons_cons,tagSign,ih]

def down (xs : Items) := xs.Pairwise (fun i j => itemCmp i j ≠ .lt)

-- A key lies below any rising node whose first argument
-- is at least that key. The rest of the list is irrelevant.
def bounded (p : Row) := ∀ q : Row, compare q p ≠ .lt →
  ∀ tail : Items, compare p (raisedKey (.inr q :: tail)) = .lt

theorem trans {p q t : Row} (h : compare p q = .lt) (k : compare t q ≠ .lt) :
    compare p t = .lt := by
  have a : (compare q t).isLE := by
    rw [Std.OrientedOrd.eq_swap (a:=q)]
    cases e : compare t q <;> simp_all
  have b := Std.TransOrd.isLE_trans (Ordering.isLE_of_eq_lt h) a
  rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp b with c|c
  · exact c
  · obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp c
    contradiction

theorem belowNode (xs : Items) (h : down xs) (p : Row)
    (hp : Sum.inr p ∈ xs) (b : bounded p) : compare p (raisedKey xs) = .lt := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    have H := (List.pairwise_cons.mp h).1
    rcases List.mem_cons.mp hp with rfl|t
    · exact b p (by simp) xs
    · specialize H _ t
      cases a with
      | inl => exact False.elim (H rfl)
      | inr q => exact b q H xs

theorem boundNode (xs : Items) (h : down xs)
    (ok : ∀ p : Row, Sum.inr p ∈ xs → bounded p) : bounded (raisedKey xs) := by
  intro q hq tail
  rw [raisedSign]
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases a with
    | inl => rfl
    | inr p =>
      have lt := trans (belowNode _ h p List.mem_cons_self (ok _ List.mem_cons_self)) hq
      rw [List.compareLex_cons_cons]
      change (compare p q).then _ = .lt
      rw [lt]; rfl

-- Each child is stored once at the key of its full return.
-- The open body still contains every occurrence.
def layer (r : Nat) (xs : Items) (f : Row → Tree A (n+1) Key) : Branch A Key (n+1) :=
  ⟨2*(keys xs).length+1,bare A n (2*(bodyAt xs).length) (bodyAt xs),
    abstractBody (raw r xs),(keys xs).map fun k => (f (fetch k xs),k)⟩

theorem layerKeys (r : Nat) (xs : Items) (f : Row → Tree A (n+1) Key) :
    (layer r xs f).keys = keys xs := by simp [Branch.keys,layer,Function.comp_def]

theorem good (r : Nat) (xs : Items) (f : Row → Tree A (n+1) Key) :
    Valid book (layer r xs f) := by
  constructor
  · simp [layer,book,show ∀ n : Nat, (2*n+1)/2=n by intro n; omega]
  · rw [layerKeys]
    refine ⟨rfl,?_⟩
    rw [List.pairwise_iff_getElem]
    exact increasing _
  · intro i hi
    exact (full (raw r xs) i).mp hi

def endAt (A : Type) (n : Nat) (xs : Row) : Tree A (n+1) Key :=
  .inr ⟨2*xs.length,[],xs,[]⟩

-- Structural evidence links terms to their full keys.
-- No comparisons or admissions are assumed here.
inductive Real (A : Type) (r : Nat) :
    (n : Nat) → Tree A (n+1) Key → Row → Prop where
  | last (n : Nat) (xs : Row) : Real A r n (endAt A n xs) (terminal xs)
  | rise (n : Nat) (xs : Items) (f : Row → Tree A (n+1) Key)
      (children : ∀ p : Row, Sum.inr p ∈ xs → Real A r n (f p) p) :
      Real A r (n+1) (layer r xs f).term (raisedKey xs)

theorem stops (A X : Type) (n : Nat) (xs : List X) :
    Leads book A (n:=n+1) (X:=X) (.inr ⟨2*xs.length,[],xs,[]⟩) 0 := by
  refine .stop _ ?_
  change Stop (book (2*xs.length))
  rw [rowLayout xs]
  cases List.range xs.length with
  | nil => exact .empty
  | cons => exact .exit _ _

theorem starts (r : Nat) (xs : Items) (f : Row → Tree A (n+1) Key) :
    Leads book A (n:=n+2) (X:=Key) (layer r xs f).term 1 := by
  let x := layer r xs f
  refine .next x.head 0 ((List.range x.sons.length).map fun i => .inr ⟨.inr (i+1),[]⟩)
    [] (good r xs f).tag (by simp [Branch.head]) ?_
  exact stops A _ n (bodyAt xs)

theorem lastOrder (e : Env A) (r n m : Nat) (xs ys : Row) :
    cmp (rules r book) e (n+1) (m+1) compare (endAt A n xs) (endAt A m ys) =
      compare (terminal xs) (terminal ys) := by
  let i : Head A n Key := ⟨2*xs.length,[],xs,[]⟩
  let j : Head A m Key := ⟨2*ys.length,[],ys,[]⟩
  let w := BM4Placement.joint (rules r book) e compare i j
  unfold endAt
  rw [cmp,terminal,terminal,List.compare_cons_cons,Std.compare_self,Ordering.eq_then]
  change signList (family r w) (BM4Last.expand book w false)
    (BM4Last.expand book w true) = _
  rw [ordinalLayout book w false xs.length (rowLayout xs),
    ordinalLayout book w true ys.length (rowLayout ys)]
  exact rowOrder r w xs ys compare rfl

theorem layerSigns (e : Env A) (r : Nat) (xs ys : Items)
    (f : Row → Tree A (n+1) Key) (g : Row → Tree A (m+1) Key)
    (s : ∀ p : Row, Sum.inr p ∈ xs → ∀ q : Row, Sum.inr q ∈ ys →
      cmp (rules r book) e (n+1) (m+1) compare (f p) (g q) = compare p q) :
    signs (rules r book) e compare (layer r xs f) (layer r ys g) := by
  intro p hp q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (s _ (found xs i hi).1 _ (found ys j hj).1).trans
    (by rw [← packOrder,(found xs i hi).2,(found ys j hj).2])

theorem layerOrder (e : Env A) (r : Nat) (xs ys : Items)
    (f : Row → Tree A (n+1) Key) (g : Row → Tree A (m+1) Key)
    (h : Square (rules r book) e compare (layer r xs f) (layer r ys g)) :
    cmp (rules r book) e (n+2) (m+2) compare (layer r xs f).term (layer r ys g).term =
      compare (raisedKey xs) (raisedKey ys) := by
  have H := bareCorrect (n:=n) (m:=m) r (keys xs).length (keys ys).length _ _ e
    (bodyAt xs) (bodyAt ys) (rowLayout _) (rowLayout _)
  rw [symCode,symCode] at H
  have S := branchOrder r book e compare _ _ (good r xs f) (good r ys g) h H
  unfold Branch.call at S
  rw [layerKeys,layerKeys] at S
  rw [raisedSign,itemCmp,← Forks.order e r xs ys]
  have B := bareCorrect (n:=0) (m:=0) r (keys xs).length (keys ys).length _ _ e
    (bodyAt xs) (bodyAt ys) (rowLayout _) (rowLayout _)
  rw [symCode,symCode] at B
  have T := branchOrder r book e compare _ _ (Forks.valid A r xs) (Forks.valid A r ys)
    ⟨buildSigns e r xs xs,buildSigns e r xs ys,buildSigns e r ys xs,buildSigns e r ys ys⟩ B
  unfold Branch.call at T
  rw [buildKeys,buildKeys] at T
  exact S.trans T.symm

variable {r : Nat} {x : Tree A (n+1) Key} {y : Tree A (m+1) Key} {p q : Row}

theorem orderAt (e : Env A) (d : Nat) (l : Real A r n x p) (k : Real A r m y q)
    (hn : n ≤ d) (hm : m ≤ d) :
    cmp (rules r book) e (n+1) (m+1) compare x y = compare p q := by
  induction d generalizing n m x y p q with
  | zero =>
    cases l with
    | last _ xs =>
      cases k with
      | last _ ys => exact lastOrder e r _ _ xs ys
      | rise => omega
    | rise => omega
  | succ d ih =>
    cases l with
    | last a xs =>
      cases k with
      | last b ys => exact lastOrder e r _ _ xs ys
      | rise b ys g _ =>
        exact separates r e compare (stops A Key _ xs) (starts r ys g) (by decide)
    | rise a xs f lf =>
      cases k with
      | last b ys => exact greater r e compare (starts r xs f) (stops A Key _ ys) (by decide)
      | rise b ys g kg =>
        apply layerOrder e r xs ys f g
        exact ⟨layerSigns e r xs xs f f (fun p hp q hq =>
                 ih (lf p hp) (lf q hq) (by omega) (by omega)),
               layerSigns e r xs ys f g (fun p hp q hq =>
                 ih (lf p hp) (kg q hq) (by omega) (by omega)),
               layerSigns e r ys xs g f (fun p hp q hq =>
                 ih (kg p hp) (lf q hq) (by omega) (by omega)),
               layerSigns e r ys ys g g (fun p hp q hq =>
                 ih (kg p hp) (kg q hq) (by omega) (by omega))⟩

theorem compareReal (e : Env A) (l : Real A r n x p) (k : Real A r m y q) :
    cmp (rules r book) e (n+1) (m+1) compare x y = compare p q :=
  orderAt e (max n m) l k (Nat.le_max_left _ _) (Nat.le_max_right _ _)

-- A terminal list does not inspect the height below it.
theorem bareIff {X : Type} (e : Env A) (c : Cmp X) (r n : Nat) (xs : List X) :
    admitted (rules r book) e (n+1) c
      (.inr ⟨2*xs.length,[],xs,[]⟩) ↔ xs.Pairwise (fun i j => c i j ≠ .lt) := by
  constructor
  · intro h
    apply leafNecessary e c r xs
    refine ⟨by simp,?_,by simp⟩
    exact h.2.1
  · intro h
    refine ⟨by simp,?_,by simp⟩
    exact (leafAdmitted r book e c _ xs (rowLayout xs) h).2.1

theorem relabelDown (xs : Items) :
    (bodyAt xs).Pairwise (fun a b => ext compare a b ≠ .lt) ↔ down xs := by
  have E (a b : Item) (ha : a ∈ xs) (hb : b ∈ xs) :
      ext compare (addrAt xs a) (addrAt xs b) = itemCmp a b := by
    cases a <;> cases b <;> try rfl
    change compare ((keys xs).idxOf _) ((keys xs).idxOf _) = _
    rw [keys,rankSign _ _ _ (inKeys ha) (inKeys hb),packOrder]; rfl
  rw [bodyAt,List.pairwise_map,down]
  exact ⟨fun h => h.imp_of_mem (fun ha hb ne => by rwa [← E _ _ ha hb]),
    fun h => h.imp_of_mem (fun ha hb ne => by rwa [E _ _ ha hb])⟩

theorem layerAdmission (e : Env A) (xs : Items) (f : Row → Tree A (n+1) Key)
    (lf : ∀ p : Row, Sum.inr p ∈ xs → Real A r n (f p) p)
    (h : down xs)
    (kids : ∀ p : Row, Sum.inr p ∈ xs →
      admitted (rules r book) e (n+1) compare (f p) ∧ bounded p) :
    admitted (rules r book) e (n+2) compare (layer r xs f).term ∧ bounded (raisedKey xs) := by
  have S := layerSigns e r xs xs f f (fun p hp q hq => compareReal e (lf p hp) (lf q hq))
  refine ⟨⟨?_,candidateOk r book e compare _ (good r xs f) S,?_⟩,
    boundNode xs h (fun p hp => (kids p hp).2)⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hs
    · refine ⟨?_,(bareIff e (ext compare) r n _).mpr ((relabelDown xs).mpr h)⟩
      change fullBlock (n+1) ((keys xs).map _).length (bare A n _ (bodyAt xs))
      rw [List.length_map]
      constructor
      · refine ⟨by simp,?_,by simp⟩
        intro a ha
        cases a with
        | inl => trivial
        | inr i => exact (scope xs i).mp ha
      · intro i hi bad
        exact bad.2.1 (.inr i) ((scope xs i).mpr hi) rfl
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact ⟨retainedFull (n+1) (f (fetch i xs)),(admission (rules r book) (identical e) _
        (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl) _).mpr
          (kids _ (found xs i hi).1).1⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hs
    · exact opens r e compare _ (layer r xs f).head
        (stops A (Key ⊕ Nat) n (bodyAt xs)) (starts r xs f) (by decide)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      have m := (found xs i hi).1
      have lt := belowNode xs h _ m (kids _ m).2
      have s := compareReal e (lf _ m) (.rise n xs f lf)
      exact (comparison (rules r book) (identical e) (n+1) (n+2)
        (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl)
        (f (fetch i xs)) (layer r xs f).term).trans (s.trans lt)

theorem layerNecessary (e : Env A) (xs : Items) (f : Row → Tree A (n+1) Key)
    (h : admitted (rules r book) e (n+2) compare (layer r xs f).term) :
    down xs ∧ ∀ p : Row, Sum.inr p ∈ xs → admitted (rules r book) e (n+1) compare (f p) := by
  constructor
  · exact (relabelDown xs).mp ((bareIff e (ext compare) r n _).mp
      (h.1 ((layer r xs f).sons.length,(layer r xs f).body) List.mem_cons_self).2)
  · intro row hr
    have H : (f row,packRow row) ∈ (layer r xs f).sons :=
      List.mem_map.mpr ⟨_,(places_mem _ _).mpr (inKeys hr),by rw [packedLookup xs row hr]⟩
    have K : (0,retained A (n+1) (f row)) ∈ (layer r xs f).head.kids :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,H,rfl⟩)
    exact (admission (rules r book) (identical e) (n+1)
      (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl)
      (f row)).mp (h.1 _ K).2

-- Concrete syntax. At each fork one rise is followed by
-- an arbitrary interleaving of old exits and new returns.
def Plan : Nat → Type
  | 0 => Row
  | n+1 => Row ⊕ List (Key ⊕ Plan n)

def empty : (n : Nat) → Plan n
  | 0 => []
  | _+1 => .inl []

def name : (n : Nat) → Plan n → Row
  | 0,xs => terminal xs
  | _+1,.inl xs => terminal xs
  | n+1,.inr xs => raisedKey (xs.map (Sum.map id (name n)))

def labelList (xs : List (Key ⊕ Plan n)) := xs.map (Sum.map id (name n))

theorem injTag (i j : Item) (h : tag i = tag j) : i = j := by
  have E := (tagSign i j).symm.trans (by rw [h,Std.compare_self])
  cases i <;> cases j <;> simp [itemCmp,sumCmp] at E ⊢ <;> exact E

theorem injName (n : Nat) (i j : Plan n) (h : name n i = name n j) : i = j := by
  induction n with
  | zero =>
    exact List.cons.inj h |>.2
  | succ n ih =>
    cases i <;> cases j <;> simp [name,terminal,raisedKey] at h ⊢
    · exact congrArg Sum.inl h
    · have inj (a b : Key ⊕ Plan n) (u : Sum.map id (name n) a = Sum.map id (name n) b) :
          a = b := by
        cases a <;> cases b <;> simp at u ⊢
        · exact u
        · exact ih _ _ u
      apply congrArg Sum.inr; exact (List.map_inj_right (f:=tag ∘ Sum.map id (name n))
        (fun a b eq => inj a b (injTag _ _ eq))).mp h

def lookupPlan (p : Row) : List (Key ⊕ Plan n) → Plan n
  | [] => empty n
  | .inl _ :: xs => lookupPlan p xs
  | .inr y :: xs => if name n y = p then y else lookupPlan p xs

theorem lookupExact {xs : List (Key ⊕ Plan n)} {y : Plan n} (h : Sum.inr y ∈ xs) :
    lookupPlan (name n y) xs = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases a with
    | inl => exact ih ((List.mem_cons.mp h).resolve_left (by simp))
    | inr z =>
      rw [lookupPlan]; split
      · exact injName n _ _ (by assumption)
      · apply ih
        rcases List.mem_cons.mp h with e|e
        · cases e; contradiction
        · exact e

theorem occurs (xs : List (Key ⊕ Plan n)) (p : Row) :
    Sum.inr p ∈ labelList xs ↔ ∃ y : Plan n, Sum.inr y ∈ xs ∧ name n y = p := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    cases a with
    | inl => contradiction
    | inr y => exact ⟨y,ha,Sum.inr.inj eq⟩
  · rintro ⟨y,hy,rfl⟩
    exact List.mem_map.mpr ⟨_,hy,rfl⟩

def compile (A : Type) (r : Nat) : (n : Nat) → Plan n → Tree A (n+1) Key
  | 0,xs => endAt A 0 xs
  | n+1,.inl xs => endAt A (n+1) xs
  | n+1,.inr xs => (layer r (labelList xs)
      (fun p => compile A r n (lookupPlan p xs))).term

theorem real (A : Type) (r n : Nat) (t : Plan n) :
    Real A r n (compile A r n t) (name n t) := by
  induction n with
  | zero => exact .last _ _
  | succ n ih =>
    cases t with
    | inl => exact .last _ _
    | inr xs =>
      apply Real.rise
      intro p hp
      obtain ⟨y,hy,rfl⟩ := (occurs xs p).mp hp
      rw [lookupExact hy]
      exact ih y

def sortedPlan : (n : Nat) → Plan n → Prop
  | 0,xs => List.Pairwise (fun i j => compare i j ≠ .lt) (show Row from xs)
  | _+1,.inl xs => xs.Pairwise (fun i j => compare i j ≠ .lt)
  | n+1,.inr xs => down (labelList xs) ∧ ∀ y : Plan n, Sum.inr y ∈ xs → sortedPlan n y

theorem sound (e : Env A) (r n : Nat) (t : Plan n) (h : sortedPlan n t) :
    admitted (rules r book) e (n+1) compare (compile A r n t) ∧ bounded (name n t) := by
  induction n with
  | zero => exact ⟨(bareIff e compare r 0 _).mpr h, fun _ _ _ => rfl⟩
  | succ n ih =>
    cases t with
    | inl xs => exact ⟨(bareIff e compare r _ xs).mpr h,fun _ _ _ => rfl⟩
    | inr xs =>
      rw [sortedPlan] at h
      rw [compile,name]
      apply layerAdmission e (labelList xs) _ _ h.1
      · intro p hp
        obtain ⟨y,hy,rfl⟩ := (occurs xs p).mp hp
        rw [lookupExact hy]
        exact ih y (h.2 y hy)
      · intro p hp
        obtain ⟨y,hy,rfl⟩ := (occurs xs p).mp hp
        rw [lookupExact hy]
        exact real A r n y

theorem exact (e : Env A) (r n : Nat) (t : Plan n) :
    admitted (rules r book) e (n+1) compare (compile A r n t) ↔ sortedPlan n t := by
  refine ⟨?_,fun h => (sound e r n t h).1⟩
  induction n with
  | zero => exact (bareIff e compare r 0 _).mp
  | succ n ih =>
    cases t with
    | inl xs => exact (bareIff e compare r _ xs).mp
    | inr xs =>
      intro h
      rw [compile] at h
      have H := layerNecessary e _ _ h
      rw [sortedPlan]
      refine ⟨H.1,?_⟩
      intro y hy
      have C := H.2 _ ((occurs xs _).mpr ⟨_,hy,rfl⟩)
      rw [lookupExact hy] at C
      exact ih y C

#print axioms compareReal
#print axioms real
#print axioms exact

open BM4Tie.Branching BM4CutWitness BM4Rise

-- The expansion keeps occurrences distinct even when equal
-- subtrees are stored just once in a section.
def emitItems (r : Nat) (f : X → Grove) : List (Key ⊕ X) → Grove
  | [] => .nil
  | .inl k :: xs => .cons (.old k) .nil (emitItems r f xs)
  | .inr p :: xs => .cons (.node 0 r) (f p) (emitItems r f xs)

def body (r : Nat) : (n : Nat) → Plan n → Grove
  | 0,xs => oldList xs
  | _+1,.inl xs => oldList xs
  | n+1,.inr xs => .cons (.node 1 r) (emitItems r (body r n) xs) .nil

def expandPlan (r n : Nat) (t : Plan n) : Grove := .cons (.node 0 r) (body r n t) .nil

theorem emitSign (r : Nat) (f : Nat → Nat → Ordering)
    (xs : List (Key ⊕ Plan n)) (ys : List (Key ⊕ Plan m))
    (ih : ∀ a : Plan n, ∀ b : Plan m,
      treeCmp f (body r n a) (body r m b) = compare (name n a) (name m b)) :
    treeCmp f (emitItems r (body r n) xs) (emitItems r (body r m) ys) =
      List.compareLex itemCmp (labelList xs) (labelList ys) := by
  unfold labelList
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons a => cases a <;> rfl
  | cons a xs hr =>
    cases ys with
    | nil => cases a <;> rfl
    | cons b ys =>
      cases a <;> cases b <;>
        simp [List.compareLex_cons_cons,emitItems,treeCmp,payload,markAt,ih,hr,itemCmp,sumCmp]

theorem bodyOrder (r : Nat) (f : Nat → Nat → Ordering)
    (n m : Nat) (a : Plan n) (b : Plan m) :
    treeCmp f (body r n a) (body r m b) = compare (name n a) (name m b) := by
  have E (xs ys : Row) : treeCmp f (oldList xs) (oldList ys) =
      compare (terminal xs) (terminal ys) := by
    rw [oldCmp,terminal,terminal,List.compare_cons_cons,Std.compare_self,Ordering.eq_then]
  have L (xs : Row) (g : Grove) : treeCmp f (oldList xs) (.cons (.node 1 r) g .nil) = .lt := by
    cases xs <;> rfl
  have R (xs : Row) (g : Grove) : treeCmp f (.cons (.node 1 r) g .nil) (oldList xs) = .gt := by
    cases xs <;> rfl
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact E a b
    | succ m => cases b with
      | inl ys => exact E a ys
      | inr ys => exact L a (emitItems r (body r m) ys)
  | succ n ih =>
    cases m with
    | zero => cases a with
      | inl xs => exact E xs b
      | inr xs => exact R b (emitItems r (body r n) xs)
    | succ m =>
      cases a with
      | inl xs => cases b with
        | inl ys => exact E xs ys
        | inr ys => exact L xs (emitItems r (body r m) ys)
      | inr xs => cases b with
        | inl ys => exact R ys (emitItems r (body r n) xs)
        | inr ys =>
          have z (o : Ordering) : o.then .eq = o := by cases o <;> rfl
          rw [body,body,name,name,raisedSign]
          simp only [treeCmp,markAt,payload,Std.compare_self,Ordering.eq_then,z]
          exact emitSign r f xs ys (ih m)

theorem agree (e : Env A) (r : Nat) (f : Nat → Nat → Ordering)
    (n m : Nat) (a : Plan n) (b : Plan m) :
    cmp (rules r book) e (n+1) (m+1) compare (compile A r n a) (compile A r m b) =
      treeCmp f (expandPlan r n a) (expandPlan r m b) := by
  have z (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  rw [compareReal e (real _ _ _ _) (real _ _ _ _)]
  simp [expandPlan,treeCmp,markAt,payload,bodyOrder,z]

def readItems (f : Grove → X) : Grove → List (Key ⊕ X)
  | .nil => []
  | .cons (.old k) _ rs => .inl k :: readItems f rs
  | .cons _ cs rs => .inr (f cs) :: readItems f rs

def inspectBody : (n : Nat) → Grove → Plan n
  | 0,g => oldRead g
  | n+1,.cons (.node _ _) cs _ => .inr (readItems (inspectBody n) cs)
  | _+1,g => .inl (oldRead g)

def inspectRoot (n : Nat) : Grove → Plan n
  | .cons _ cs _ => inspectBody n cs
  | .nil => empty n

theorem inspectCorrect (r n : Nat) (t : Plan n) :
    inspectBody n (body r n t) = t := by
  have E (xs : Row) : oldRead (oldList xs) = xs := by
    induction xs <;> simp [oldRead,oldList, *]
  induction n with
  | zero => exact E t
  | succ n ih =>
    cases t with
    | inl xs =>
      cases xs with
      | nil => rfl
      | cons a xs =>
        change Sum.inl (oldRead (oldList (a::xs))) = _
        rw [E]
    | inr xs =>
      change Sum.inr (readItems (inspectBody n) (emitItems r (body r n) xs)) = _
      apply congrArg Sum.inr
      induction xs with
      | nil => rfl
      | cons a xs hr => cases a <;> simp [readItems,emitItems,hr,ih]

def checkPlan : (n : Nat) → Plan n → Bool
  | 0,xs => decide (List.Pairwise (fun i j => compare i j ≠ .lt) (show Row from xs))
  | _+1,.inl xs => decide (xs.Pairwise (fun i j => compare i j ≠ .lt))
  | n+1,.inr xs =>
      decide ((labelList xs).Pairwise (fun i j => itemCmp i j ≠ .lt)) &&
        xs.all (Sum.elim (fun _ => true) (checkPlan n))

theorem checkPlanIff (n : Nat) (t : Plan n) : checkPlan n t = true ↔ sortedPlan n t := by
  induction n with
  | zero => simp [checkPlan,sortedPlan]
  | succ n ih =>
    cases t with
    | inl xs => simp [checkPlan,sortedPlan]
    | inr xs =>
      simp only [checkPlan,sortedPlan,down,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      refine and_congr_right (fun _ => ⟨?_,?_⟩)
      · exact fun h y hy => (ih y).mp (h _ hy)
      · intro h a ha
        cases a with
        | inl => rfl
        | inr y => exact (ih y).mpr (h y ha)

def readPlan (r n : Nat) (cs : Cells) : Option (Plan n) :=
  let t := inspectRoot n (Branching.decode cs)
  if checkPlan n t && decide (Branching.code 0 (expandPlan r n t) = cs) then some t else none

theorem readPlanIff (e : Env A) (r n : Nat) (cs : Cells) (t : Plan n) :
    readPlan r n cs = some t ↔
      Branching.code 0 (expandPlan r n t) = cs ∧
      admitted (rules r book) e (n+1) compare (compile A r n t) := by
  rw [exact,← checkPlanIff]
  constructor
  · intro h
    unfold readPlan at h
    simp only at h
    split at h
    · rename_i ht
      rw [Option.some.inj h] at ht
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
      exact ht.symm
    · contradiction
  · rintro ⟨rfl,h⟩
    simp [readPlan,Branching.recover,expandPlan,inspectRoot,inspectCorrect,h]

def scan (r n : Nat) (w : Word) (u : Nat) := readPlan r n (atCaller w u u).head.code

theorem native {w z : Word} {strict mode : Bool}
    (g : accepted w strict = true) (h : accepted z mode = true)
    (u v : Nat) (hu : u < w.length) (hv : v < z.length) (eq : level w u = level z v)
    {a : Plan n} {b : Plan m} (e : Env A)
    (l : scan r n w u = some a) (k : scan r m z v = some b) :
    cmp (rules r book) e (n+1) (m+1) compare (compile A r n a) (compile A r m b) =
      compare (read w u false false) (read z v false false) := by
  have S := sameCut g h (level w u) u v hu hv
  have Y := ((readPlanIff e _ _ _ _).mp k).1
  have X := ((readPlanIff e _ _ _ _).mp l).1
  rw [recordAt g u u hu (by omega)] at X
  rw [recordAt h v v hv (by omega),← eq] at Y
  unfold Branching.test at S
  rw [← X,← Y,Branching.recover,Branching.recover,normRead,normRead,eq,equalBase,
    ← flatRead,← flatRead] at S
  exact (agree e r _ n m a b).trans S

#print axioms agree
#print axioms readPlanIff
#print axioms native

instance planDec (n : Nat) : DecidableEq (Plan n) := fun x y =>
  if h : name n x = name n y then isTrue (injName n x y h)
  else isFalse (fun u => h (congrArg (name n) u))

namespace Trial
def e0 : Key := [[0],[0]]
def first (b : Bool) : Plan 1 :=
  .inr ([.inr [e0],.inr []] ++ if b then [.inr []] else [])
def second : Plan 1 := .inr [.inr [],.inr []]
def tree (b : Bool) : Plan 2 := .inr [.inr (first b),.inr second]
def word (b : Bool) : Word :=
  [(0,0,0),(1,1,1),(2,2,1),(3,1,1),(4,2,1),(5,1,1),(6,0,0),(5,1,1)] ++
    (if b then [(5,1,1)] else []) ++ [(3,1,1),(4,2,1),(5,1,1),(5,1,1)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked (b : Bool) :
    accepted (word b) true = true ∧ scan 1 2 (word b) 1 = some (tree b) := by
  cases b <;> decide +kernel

theorem strict (e : Env A) :
    admitted (rules 1 book) e 3 compare (compile A 1 2 (tree false)) ∧
    admitted (rules 1 book) e 3 compare (compile A 1 2 (tree true)) ∧
    cmp (rules 1 book) e 3 3 compare (compile A 1 2 (tree false))
      (compile A 1 2 (tree true)) = .lt := by
  refine ⟨((readPlanIff e _ _ _ _).mp (checked false).2).2,
          ((readPlanIff e _ _ _ _).mp (checked true).2).2,?_⟩
  rw [native (checked false).1 (checked true).1 1 1 (by decide) (by decide)
    rfl e (checked false).2 (checked true).2]
  decide +kernel
end Trial
#print axioms Trial.strict
end BM4Tie.Nested


namespace BM4Tie.Profile
open BM4Transport
open BM4Tie.Nested BM4Tie.Forks BM4Tie.Branching BM4Names BM4Last BM4Section
open BM4Branch.Reverse BM4CutWitness BM4Rise
variable {A X Y : Type}

abbrev Scheme := Nat → Nat × Nat
def shift (s : Scheme) : Scheme := fun i => s (i+1)
def mark (s : Scheme) := Label.node (s 0).1 (s 0).2

-- The bound counts available generations, including exits.
def Forest : Nat → Type
  | 0 => Unit
  | n+1 => List (Key ⊕ Forest n)

instance forestDec : (n : Nat) → DecidableEq (Forest n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI := forestDec n
    inferInstanceAs (DecidableEq (List (Key ⊕ Forest n)))

def wrap (x y : Grove) : Grove :=
  match x with
  | .nil => y
  | .cons a cs _ => .cons a cs y

def one (s : Scheme) (f : X → Grove) : Key ⊕ X → Grove
  | .inl k => .cons (.old k) .nil .nil
  | .inr x => .cons (mark s) (f x) .nil

def forest (s : Scheme) (f : X → Grove) : List (Key ⊕ X) → Grove
  | [] => .nil
  | i::is => wrap (one s f i) (forest s f is)

def showAt (s : Scheme) : (n : Nat) → Forest n → Grove
  | 0,_ => .nil
  | n+1,xs => forest s (showAt (shift s) n) xs

def root (s : Scheme) (n : Nat) (x : Forest n) :=
  Grove.cons (mark s) (showAt (shift s) n x) .nil

def encode : (n : Nat) → Forest n → Plan (n+1)
  | 0,_ => .inr []
  | n+1,xs => .inr (xs.map (Sum.map id (encode n)))

def labelOf (n : Nat) (x : Forest n) := name (n+1) (encode n x)

def flatten (n : Nat) (xs : List (Key ⊕ Forest n)) :=
  xs.map (Sum.map id (labelOf n))

theorem labelStep (n : Nat) (xs : List (Key ⊕ Forest n)) :
    labelOf (n+1) xs = raisedKey (flatten n xs) := by
  simp [labelOf,encode,name,flatten,List.map_map,Function.comp_def]
  rfl

theorem listSign (s : Scheme) (f : Nat → Nat → Ordering)
    (g : X → Grove) (h : Y → Grove) (p : X → Row) (q : Y → Row)
    (ih : ∀ a b, treeCmp f (g a) (h b) = compare (p a) (q b))
    (xs : List (Key ⊕ X)) (ys : List (Key ⊕ Y)) :
    treeCmp f (forest s g xs) (forest s h ys) =
      List.compareLex itemCmp (xs.map (Sum.map id p)) (ys.map (Sum.map id q)) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons a => cases a <;> rfl
  | cons a xs hr =>
    cases ys with
    | nil => cases a <;> rfl
    | cons b ys =>
      cases a <;> cases b <;>
        simp [forest,wrap,one,mark,treeCmp,payload,markAt,ih,hr,itemCmp,sumCmp,List.compareLex_cons_cons]

theorem sign (s : Scheme) (f : Nat → Nat → Ordering)
    (n m : Nat) (x : Forest n) (y : Forest m) :
    treeCmp f (showAt s n x) (showAt s m y) = compare (labelOf n x) (labelOf m y) := by
  induction n generalizing m s with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [labelStep m y,show (labelOf 0 x) = raisedKey [] from rfl,raisedSign]
      change List (Key ⊕ Forest m) at y
      cases y with
      | nil => rfl
      | cons a => cases a <;> rfl
  | succ n ih =>
    cases m with
    | zero =>
      rw [labelStep n x,show (labelOf 0 y) = raisedKey [] from rfl,raisedSign]
      change List (Key ⊕ Forest n) at x
      cases x with
      | nil => rfl
      | cons a => cases a <;> rfl
    | succ m =>
      rw [labelStep n x,labelStep m y,raisedSign]
      exact listSign s f _ _ _ _ (ih (shift s) m) x y

def child (s : Scheme) (n : Nat) := one s (showAt (shift s) n)
def ordered (s : Scheme) : (n : Nat) → Forest n → Prop
  | 0,_ => True
  | n+1,xs =>
    xs.Pairwise (fun i j => treeCmp (fun _ _ => .eq) (child s n i) (child s n j) ≠ .lt) ∧
    ∀ x : Forest n, Sum.inr x ∈ (show List (Key ⊕ Forest n) from xs) → ordered (shift s) n x

theorem childSign (s : Scheme) (n : Nat) (i j : Key ⊕ Forest n) :
    treeCmp (fun _ _ => .eq) (child s n i) (child s n j) =
    itemCmp (Sum.map id (labelOf n) i) (Sum.map id (labelOf n) j) := by
  have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  cases i <;> cases j <;>
    simp [child,one,treeCmp,payload,mark,markAt,itemCmp,sumCmp,sign,E]

theorem sorted (s : Scheme) (n : Nat) (x : Forest n) :
    sortedPlan (n+1) (encode n x) ↔ ordered s n x := by
  induction n generalizing s with
  | zero => simp [encode,sortedPlan,down,labelList,ordered]
  | succ n ih =>
    change List (Key ⊕ Forest n) at x
    simp only [encode,sortedPlan,ordered]
    apply and_congr
    · have h : labelList (x.map (Sum.map id (encode n))) = flatten n x := by
        simp [labelList,flatten,List.map_map,Function.comp_def]; intros; rfl
      rw [h,down,flatten,List.pairwise_map]
      simp only [childSign]
    · constructor
      · intro H y hy
        exact (ih (shift s) y).mp (H _ (List.mem_map.mpr ⟨.inr y,hy,rfl⟩))
      · intro H y hy
        obtain ⟨i,hi,e⟩ := List.mem_map.mp hy
        cases i with
        | inl => contradiction
        | inr z =>
          have E := Sum.inr.inj e
          subst y
          exact (ih (shift s) z).mpr (H z hi)

def term (A : Type) (r n : Nat) (x : Forest n) := compile A r (n+1) (encode n x)

theorem admissionIff (s : Scheme) (e : Env A) (r n : Nat) (x : Forest n) :
    admitted (rules r book) e (n+2) compare (term A r n x) ↔ ordered (shift s) n x :=
  (Nested.exact e r _ _).trans (sorted (shift s) n x)

theorem order (s : Scheme) (e : Env A) (r n m : Nat) (x : Forest n) (y : Forest m)
    (f : Nat → Nat → Ordering) :
    cmp (rules r book) e (n+2) (m+2) compare (term A r n x) (term A r m y) =
      treeCmp f (root s n x) (root s m y) := by
  have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  rw [term,term,compareReal e (real _ _ _ _) (real _ _ _ _)]
  simp [root,treeCmp,mark,markAt,payload,sign,E,labelOf]

def inspect : (n : Nat) → Grove → Forest n
  | 0,_ => ()
  | n+1,g => readItems (inspect n) g

theorem inverse (s : Scheme) (n : Nat) (x : Forest n) :
    inspect n (showAt s n x) = x := by
  induction n generalizing s with
  | zero => change Unit at x; cases x; rfl
  | succ n ih =>
    change List (Key ⊕ Forest n) at x
    change readItems (inspect n) (forest s (showAt (shift s) n) x) = x
    induction x with
    | nil => rfl
    | cons a xs hr => cases a <;> simp [forest,wrap,one,mark,readItems,hr,ih]

def strip : Grove → Grove
  | .nil => .nil
  | .cons _ cs _ => cs

def parseAt (s : Scheme) (n : Nat) (cs : Cells) : Option (Forest n) :=
  let t := inspect n (strip (Branching.decode cs))
  if decide (Branching.code 0 (root s n t) = cs) && checkPlan (n+1) (encode n t)
    then some t else none

theorem parseIff (s : Scheme) (n : Nat) (cs : Cells) (x : Forest n) :
    parseAt s n cs = some x ↔ Branching.code 0 (root s n x) = cs ∧ ordered (shift s) n x := by
  constructor
  · intro h
    unfold parseAt at h
    simp only at h
    split at h
    · rename_i ht
      rw [Option.some.inj h] at ht
      simpa only [Bool.and_eq_true,decide_eq_true_eq,checkPlanIff,sorted (shift s)] using ht
    · contradiction
  · rintro ⟨rfl,h⟩
    simp [parseAt,Branching.recover,root,strip,inverse,checkPlanIff,sorted (shift s),h]

def scan (s : Scheme) (n : Nat) (w : Word) (u : Nat) :=
  parseAt s n (atCaller w u u).head.code

variable {s : Scheme} {n m : Nat}
theorem admittedScan (e : Env A) (r : Nat) {w : Word} {u : Nat} {x : Forest n}
    (h : scan s n w u = some x) :
    admitted (rules r book) e (n+2) compare (term A r n x) :=
  (admissionIff s e r n x).mpr ((parseIff s n _ x).mp h).2

theorem native {w z : Word} {strict mode : Bool}
    (g : accepted w strict = true) (h : accepted z mode = true)
    (u v : Nat) (hu : u < w.length) (hv : v < z.length) (eq : level w u = level z v)
    {x : Forest n} {y : Forest m} (e : Env A) (r : Nat)
    (l : scan s n w u = some x) (k : scan s m z v = some y) :
    cmp (rules r book) e (n+2) (m+2) compare (term A r n x) (term A r m y) =
      compare (read w u false false) (read z v false false) := by
  have S := sameCut g h (level w u) u v hu hv
  have Y := ((parseIff s m _ _).mp k).1
  have X := ((parseIff s n _ _).mp l).1
  rw [recordAt g u u hu (by omega)] at X
  rw [recordAt h v v hv (by omega),← eq] at Y
  unfold Branching.test at S
  rw [← X,← Y,Branching.recover,Branching.recover,normRead,normRead,eq,equalBase,
    ← flatRead,← flatRead] at S
  exact (order s e r n m x y _).trans S

#print axioms admissionIff
#print axioms native

namespace Trial
def w (b : Bool) : Word :=
  [(0,0,0),(1,1,1),(2,2,1),(3,1,1),(2,2,1)] ++ if b then [(3,1,1)] else []
def s0 : Scheme := fun i => (i%2,1)
def a : Word := [(0,0,0),(1,1,1),(2,2,1)]
def b : Word := [(0,0,0),(1,1,1),(2,1,1),(3,1,1)]
def pair (t : Bool) : Forest 2 :=
  [Sum.inr [Sum.inr ()],Sum.inr (if t then [Sum.inr ()] else [])]

theorem checked (t : Bool) :
    accepted (w t) true = true ∧ scan s0 2 (w t) 1 = some (pair t) := by
  cases t <;> decide +kernel

theorem strict (e : Env A) :
    cmp (rules 1 book) e 4 4 compare (term A 1 2 (pair false)) (term A 1 2 (pair true)) =
      .lt := by
  rw [native (checked false).1 (checked true).1 1 1 (by decide) (by decide) rfl e 1
    (checked false).2 (checked true).2]
  decide +kernel

def flat : Scheme := fun _ => (0,1)
def leaf : Forest 2 := [Sum.inr []]
def chain : Forest 2 := [Sum.inr [Sum.inr ()]]

theorem reversed (e : Env A) :
    accepted a true = true ∧ accepted b true = true ∧
    scan s0 2 a 1 = some leaf ∧ scan flat 2 b 1 = some chain ∧
    compare (read a 1 false false) (read b 1 false false) = .gt ∧
    cmp (rules 1 book) e 4 4 compare (term A 1 2 leaf) (term A 1 2 chain) = .lt := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide +kernel | skip
  rw [order s0 e 1 2 2 leaf chain (fun _ _ => .eq)]
  decide +kernel
end Trial
#print axioms Trial.reversed
end BM4Tie.Profile

namespace BM4Tie.Header
open BM4Tie.Nested BM4Tie.Forks BM4Tie.Branching BM4Names BM4Last BM4Section
open BM4Branch.Reverse BM4CutWitness BM4Rise BM4Transport
variable {A : Type} {n : Nat}
abbrev Lab := Nat × Nat

def up (x : Plan n) : Plan (n+1) := .inr [.inr x]
def head0 (a : Lab) : Plan 2 :=
  .inr (.inr (show Plan 1 from .inr (List.replicate (a.1+1) (.inr []))) ::
    List.replicate a.2 (.inr (.inr [])))

def ht : Nat → Nat
  | 0 => 2
  | i+1 => ht i + 2
def header : (i : Nat) → Lab → Plan (ht i)
  | 0,a => head0 a
  | i+1,a => up (up (header i a))

def key (i : Nat) (a : Lab) := name (ht i) (header i a)
def U (p : Row) := raisedKey [.inr p]
theorem uSign (x y : Row) : compare (U x) (U y) = compare x y := by
  rw [U,U,raisedSign,List.compareLex_cons_cons]
  change (compare x y).then .eq = _
  cases compare x y <;> rfl

theorem repeated (x : Item) (i j : Nat) :
    List.compareLex itemCmp (List.replicate i x) (List.replicate j x) = compare i j := by
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.replicate_succ,List.replicate_succ,List.compareLex_cons_cons,
        itemSigns.1,Ordering.eq_then,ih]; simp [Nat.compare_eq_ite_lt]

def zeroKey := raisedKey []
def numer (i : Nat) := raisedKey (List.replicate (i+1) (.inr (terminal [])))
theorem base (a : Lab) :
    key 0 a = raisedKey (.inr (numer a.1) :: List.replicate a.2 (.inr zeroKey)) := by
  simp [key,ht,header,head0,name,List.map_replicate,numer,zeroKey]
  change raisedKey (.inr (raisedKey ((List.replicate (a.1+1) (Sum.inr (show Plan 0 from []))).map (Sum.map (id : Key → Key) (name 0)))) :: List.replicate a.2 (.inr zeroKey)) = _
  rw [List.map_replicate]; rfl

theorem headerSign (i : Nat) (a b : Lab) :
    compare (key i a) (key i b) = (compare a.1 b.1).then (compare a.2 b.2) := by
  induction i with
  | zero =>
    rw [base,base,raisedSign,List.compareLex_cons_cons,repeated]
    change (compare (numer a.1) (numer b.1)).then _ = _
    rw [numer,numer,raisedSign,repeated]; simp [Nat.compare_eq_ite_lt]
  | succ i ih =>
    change compare (U (U (key i a))) (U (U (key i b))) = _
    rw [uSign,uSign,ih]

theorem dominates (i : Nat) (a b : Lab) : compare (U (key i a)) (key i b) = .gt := by
  induction i with
  | zero =>
    rw [base,base,U,raisedSign,List.compareLex_cons_cons]
    change (compare (raisedKey _) (numer b.1)).then _ = _
    rw [numer,numer,List.replicate_succ,List.replicate_succ,raisedSign,List.compareLex_cons_cons]
    rfl
  | succ i ih =>
    change compare (U (U (U (key i a)))) (U (U (key i b))) = _
    rw [uSign,uSign,ih]

theorem upSorted (x : Plan n) (h : sortedPlan n x) : sortedPlan (n+1) (up x) := by
  simp [up,sortedPlan,down,labelList,h]

theorem headerSorted (i : Nat) (a : Lab) : sortedPlan (ht i) (header i a) := by
  induction i with
  | succ i ih => exact upSorted _ (upSorted _ ih)
  | zero =>
    simp [ht,header,head0,sortedPlan,labelList,down,List.map_replicate,
      List.pairwise_replicate,itemSigns.1,List.mem_replicate]
    constructor
    · intro _
      change compare (raisedKey _) (raisedKey []) ≠ .lt
      rw [raisedSign,List.map_replicate,List.replicate_succ]; intro h; contradiction
    · intro y h
      rcases h with h | ⟨_,h⟩ <;> cases h <;>
        simp [sortedPlan,labelList,down,List.map_replicate,List.pairwise_replicate,
          itemSigns.1,List.mem_replicate]
      intro z hz; cases hz; exact List.Pairwise.nil

def pad : (n : Nat) → Plan n → Plan (n+1)
  | 0,x => .inl x
  | _+1,.inl x => .inl x
  | n+1,.inr xs => .inr (xs.map (Sum.map id (pad n)))

theorem padName (n : Nat) (x : Plan n) : name (n+1) (pad n x) = name n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr xs =>
      simp [pad,name,List.map_map,Function.comp_def,ih]
      rfl

theorem padOk (n : Nat) (x : Plan n) :
    sortedPlan (n+1) (pad n x) ↔ sortedPlan n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr xs =>
      simp only [pad,sortedPlan,labelList,List.map_map,Function.comp_def]
      apply and_congr
      · simp [Function.comp_def,padName]; rfl
      · constructor
        · intro H y hy
          exact (ih y).mp (H _ (List.mem_map.mpr ⟨.inr y,hy,rfl⟩))
        · intro H y hy
          obtain ⟨i,hi,e⟩ := List.mem_map.mp hy
          cases i with
          | inl => contradiction
          | inr z =>
            have E := Sum.inr.inj e
            subst y
            exact (ih z).mpr (H z hi)

def Kids : Nat → Type
  | 0 => Unit
  | n+1 => List (Key ⊕ (Lab × Kids n))
abbrev D (n : Nat) := Lab × Kids n
def put (i : Nat) (a : Lab) (xs : List (Key ⊕ Plan (ht i))) : Plan (ht i+1) :=
  .inr (.inr (header i a) :: xs)

def enc : (i : Nat) → D i → Plan (ht i+1)
  | 0,x => put 0 x.1 []
  | i+1,x => put (i+1) x.1 (x.2.map (Sum.map id (fun y => pad _ (enc i y))))

def value (i : Nat) (x : D i) := name (ht i+1) (enc i x)
def entries : (i : Nat) → Kids i → Items
  | 0,_ => []
  | i+1,xs => xs.map (Sum.map id (value i))

theorem mapped (i : Nat) (xs : List (Key ⊕ D i)) :
        (xs.map (Sum.map id (fun y => pad _ (enc i y)))).map (Sum.map id (name (ht i+2))) =
          xs.map (Sum.map id (value i)) := by
      rw [List.map_map]; apply List.map_congr_left; intro y _; cases y with
      | inl => rfl
      | inr z => exact congrArg Sum.inr (padName _ (enc i z))

theorem valueEq (i : Nat) (x : D i) :
    value i x = raisedKey (.inr (key i x.1) :: entries i x.2) := by
  cases i with
  | zero => rfl
  | succ i =>
    exact congrArg (fun t => raisedKey (.inr (key (i+1) x.1) :: t)) (mapped i x.2)

theorem higher (i : Nat) (a : Lab) (x : D i) :
    compare (key (i+1) a) (value i x) = .gt := by
  change compare (U (U (key i a))) (value i x) = _
  rw [valueEq,U,raisedSign,List.compareLex_cons_cons]
  change (compare (U (key i a)) (key i x.1)).then _ = _
  rw [dominates]; rfl

def node (l : Lab) := Label.node l.1 l.2

def emit (f : X → Grove) : List (Key ⊕ X) → Grove
  | [] => .nil
  | .inl k :: xs => .cons (.old k) .nil (emit f xs)
  | .inr y :: xs =>
    match f y with
    | .cons a cs _ => .cons a cs (emit f xs)
    | .nil => .nil

def tree : (i : Nat) → D i → Grove
  | 0,x => .cons (node x.1) .nil .nil
  | i+1,x => .cons (node x.1) (emit (tree i) x.2) .nil

def contents : (i : Nat) → Kids i → Grove
  | 0,_ => .nil
  | i+1,xs => emit (tree i) xs

theorem form (i : Nat) (x : D i) :
    tree i x = .cons (node x.1) (contents i x.2) .nil := by cases i <;> rfl

theorem emitSign (i : Nat) (f : Nat → Nat → Ordering)
    (ih : ∀ a b, treeCmp f (tree i a) (tree i b) = compare (value i a) (value i b))
    (xs ys : List (Key ⊕ D i)) :
    treeCmp f (emit (tree i) xs) (emit (tree i) ys) =
      List.compareLex itemCmp (xs.map (Sum.map id (value i))) (ys.map (Sum.map id (value i))) := by
  have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  have W (u v w : Ordering) : (u.then v).then w = u.then (v.then w) := by cases u <;> rfl
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons a => cases a <;> simp [emit,form,treeCmp] <;> rfl
  | cons a xs hr =>
    cases ys with
    | nil => cases a <;> simp [emit,form,treeCmp] <;> rfl
    | cons b ys =>
      cases a <;> cases b <;>
        simp [emit,form,treeCmp,markAt,node,payload,hr,itemCmp,sumCmp,List.compareLex_cons_cons]
      rename_i a b
      rw [← ih a b,form,form]
      simp [treeCmp,markAt,node,payload,E,W]

theorem sign (i : Nat) (f : Nat → Nat → Ordering) (x y : D i) :
    treeCmp f (tree i x) (tree i y) = compare (value i x) (value i y) := by
  induction i with
  | zero =>
    rw [form,form,valueEq,valueEq,raisedSign,List.compareLex_cons_cons]
    change _ = (compare (key 0 x.1) (key 0 y.1)).then .eq
    rw [headerSign]; rfl
  | succ i ih =>
    have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
    rw [form,form,valueEq,valueEq,raisedSign,List.compareLex_cons_cons]
    change _ = (compare (key (i+1) x.1) (key (i+1) y.1)).then _
    rw [headerSign,treeCmp,treeCmp,E]
    exact congrArg (Ordering.then ((compare x.1.1 y.1.1).then (compare x.1.2 y.1.2)))
      (emitSign i f ih x.2 y.2)

def childCmp (i : Nat) : Cmp (Key ⊕ D i) :=
  sumCmp compare (fun x y => treeCmp (fun _ _ => .eq) (tree i x) (tree i y))

def sorted : (i : Nat) → D i → Prop
  | 0,_ => True
  | i+1,x =>
    x.2.Pairwise (fun a b => childCmp i a b ≠ .lt) ∧
    ∀ y : D i, Sum.inr y ∈ (show List (Key ⊕ D i) from x.2) → sorted i y

theorem front (i : Nat) (a : Lab) (xs : List (Key ⊕ D i)) :
    down (.inr (key (i+1) a) :: xs.map (Sum.map id (value i))) ↔
      xs.Pairwise (fun x y => childCmp i x y ≠ .lt) := by
  rw [down,List.pairwise_cons,List.pairwise_map]
  have L (p : Item) (hp : p ∈ xs.map (Sum.map id (value i))) :
      itemCmp (.inr (key (i+1) a)) p ≠ .lt := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    cases y with
    | inl => intro h; contradiction
    | inr z =>
      change compare (key (i+1) a) (value i z) ≠ .lt
      rw [higher]; decide
  have E (x y : Key ⊕ D i) :
      itemCmp (Sum.map id (value i) x) (Sum.map id (value i) y) = childCmp i x y := by
    cases x <;> cases y <;> first | rfl | exact (sign i _ _ _).symm
  simp only [E,and_iff_right L]

theorem ok (i : Nat) (x : D i) :
    sortedPlan (ht i+1) (enc i x) ↔ sorted i x := by
  induction i with
  | zero =>
    simp [enc,put,sortedPlan,down,labelList,sorted,headerSorted]
  | succ i ih =>
    let xs : List (Key ⊕ D i) := x.2
    let ys := xs.map (Sum.map id (fun y => pad _ (enc i y)))
    change sortedPlan (ht (i+1)+1) (put (i+1) x.1 ys) ↔ _
    unfold put; rw [sortedPlan,sorted]
    apply and_congr
    · have h : labelList (.inr (header (i+1) x.1) :: ys) =
          .inr (key (i+1) x.1) :: xs.map (Sum.map id (value i)) :=
        congrArg (List.cons (α:=Item) (.inr (key (i+1) x.1))) (mapped i xs)
      rw [h]; exact front i x.1 xs
    · constructor
      · intro H y hy
        exact (ih y).mp ((padOk _ _).mp (H _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨.inr y,hy,rfl⟩))))
      · intro H y hy
        rcases List.mem_cons.mp hy with h|h
        · cases h; exact headerSorted _ _
        · obtain ⟨z,hz,g⟩ := List.mem_map.mp h
          cases z with
          | inl => contradiction
          | inr t =>
            have u := Sum.inr.inj g
            subst y
            exact (padOk _ _).mpr ((ih t).mpr (H t hz))

def term (A : Type) (r i : Nat) (x : D i) := compile A r _ (enc i x)

theorem admissionIff (e : Env A) (r i : Nat) (x : D i) :
    admitted (rules r book) e (ht i+2) compare (term A r i x) ↔ sorted i x :=
  (Nested.exact e r _ _).trans (ok i x)

def lab : Grove → Lab
  | .cons (.node l t) _ _ => (l,t)
  | _ => (0,0)

def gather (f : Grove → X) : Grove → List (Key ⊕ X)
  | .nil => []
  | .cons (.old k) _ rs => .inl k :: gather f rs
  | .cons a cs rs => .inr (f (.cons a cs .nil)) :: gather f rs

def inspect : (i : Nat) → Grove → D i
  | 0,g => (lab g,())
  | i+1,g => (lab g,gather (inspect i) (match g with
      | .nil => .nil
      | .cons _ cs _ => cs))

theorem inverse (i : Nat) (x : D i) : inspect i (tree i x) = x := by
  induction i with
  | zero => obtain ⟨a,u⟩ := x; change Unit at u; cases u; rfl
  | succ i ih =>
    have H (xs : List (Key ⊕ D i)) : gather (inspect i) (emit (tree i) xs) = xs := by
      induction xs with
      | nil => rfl
      | cons a xs hr =>
        cases a with
        | inl => simp [emit,gather,hr]
        | inr y =>
          have G := ih y
          rw [form] at G
          simp [emit,form,node,gather,hr] at G ⊢
          exact G
    exact congrArg (Prod.mk x.1) (H x.2)

def parseAt (i : Nat) (cs : Cells) : Option (D i) :=
  let t := inspect i (Branching.decode cs)
  if decide (Branching.code 0 (tree i t) = cs) && checkPlan _ (enc i t) then some t else none

theorem parseIff (i : Nat) (cs : Cells) (x : D i) :
    parseAt i cs = some x ↔ Branching.code 0 (tree i x) = cs ∧ sorted i x := by
  constructor
  · intro h
    unfold parseAt at h
    simp only at h
    split at h
    · rename_i ht'
      rw [Option.some.inj h] at ht'
      simpa only [Bool.and_eq_true,decide_eq_true_eq,checkPlanIff,ok] using ht'
    · contradiction
  · rintro ⟨rfl,h⟩
    simp [parseAt,Branching.recover,inverse,checkPlanIff,ok,h]

def scan (i : Nat) (w : Word) (u : Nat) :=
  parseAt i (atCaller w u u).head.code

theorem admittedScan (e : Env A) (r : Nat) {w : Word} {u : Nat} {x : D n}
    (h : scan n w u = some x) :
    admitted (rules r book) e (ht n+2) compare (term A r n x) :=
  (admissionIff e r n x).mpr ((parseIff n _ x).mp h).2

theorem native {w z : Word} {strict mode : Bool}
    (g : accepted w strict = true) (h : accepted z mode = true)
    (u v : Nat) (hu : u < w.length) (hv : v < z.length) (eq : level w u = level z v)
    {x y : D n} (e : Env A) (r : Nat)
    (l : scan n w u = some x) (k : scan n z v = some y) :
    cmp (rules r book) e (ht n+2) (ht n+2) compare (term A r n x) (term A r n y) =
      compare (read w u false false) (read z v false false) := by
  have S := sameCut g h (level w u) u v hu hv
  have Y := ((parseIff n _ _).mp k).1
  have X := ((parseIff n _ _).mp l).1
  rw [recordAt g u u hu (by omega)] at X
  rw [recordAt h v v hv (by omega),← eq] at Y
  unfold Branching.test at S
  rw [← X,← Y,Branching.recover,Branching.recover,normRead,normRead,eq,equalBase,
    ← flatRead,← flatRead] at S
  rw [term,term,compareReal e (real _ _ _ _) (real _ _ _ _)]
  exact (sign n _ x y).symm.trans S

#print axioms admissionIff
#print axioms native

-- The bound cannot simply be picked independently for each input.
theorem drift (e : Env A) (r i : Nat) (x : D i) (y : D (i+1)) :
    cmp (rules r book) e (ht i+2) (ht (i+1)+2) compare (term A r i x) (term A r (i+1) y) = .lt := by
  rw [term,term,compareReal e (real _ _ _ _) (real _ _ _ _)]
  change compare (value i x) (value (i+1) y) = _
  rw [valueEq,valueEq,raisedSign,List.compareLex_cons_cons]
  change (compare (key i x.1) (U (U (key i y.1)))).then _ = _
  have lt : compare (key i x.1) (U (key i y.1)) = .lt := by
    rw [Std.OrientedOrd.eq_swap,dominates]; rfl
  have gt : compare (U (U (key i y.1))) (U (key i y.1)) = .gt := by
    rw [uSign,dominates]
  rw [Nested.trans lt (show compare (U (U (key i y.1))) (U (key i y.1)) ≠ .lt by rw [gt]; decide)]
  rfl

namespace Trial
def a : Word := [(0,0,0),(1,1,1),(2,2,1)]
def b : Word := [(0,0,0),(1,1,1),(2,1,1),(3,1,1)]
def c : Word := a ++ [(2,1,1),(3,1,1)]
def high : D 1 := ((1,1),[])
def low : D 1 := ((0,1),[Sum.inr ((0,1),())])
def leaf : D 2 := ((0,1),[Sum.inr high])
def chain : D 2 := ((0,1),[Sum.inr low])
def both : D 2 := ((0,1),[Sum.inr high,Sum.inr low])

set_option maxHeartbeats 4000000 in
theorem checked :
    accepted a true = true ∧ accepted b true = true ∧ accepted c true = true ∧
    scan 2 a 1 = some leaf ∧ scan 2 b 1 = some chain ∧ scan 2 c 1 = some both := by
  unfold scan
  rw [parseIff,parseIff,parseIff,← ok,← ok,← ok,← checkPlanIff,← checkPlanIff,← checkPlanIff]
  decide +kernel

theorem repaired (e : Env A) :
    admitted (rules 1 book) e (ht 2+2) compare (term A 1 2 both) ∧
    cmp (rules 1 book) e (ht 2+2) (ht 2+2) compare (term A 1 2 leaf) (term A 1 2 chain) = .gt := by
  obtain ⟨g,h,_,l,k,j⟩ := checked
  refine ⟨admittedScan e 1 j,?_⟩
  rw [native g h 1 1 (by decide) (by decide) rfl e 1 l k]
  decide +kernel
end Trial
#print axioms drift
#print axioms Trial.repaired
end BM4Tie.Header

namespace BM4Tie.Obstruction
open BM4Tie.Branching BM4Names BM4CutWitness

def chain : Nat → Grove
  | 0 => .cons (.node 1 1) .nil .nil
  | n+1 => .cons (.node 0 1) (chain n) .nil

def root (n : Nat) : Grove := .cons (.node 0 1) (chain n) .nil

open BM4Tie.Header

def path : (n : Nat) → D n
  | 0 => ((1,1),())
  | n+1 => ((0,1),[Sum.inr (path n)])

theorem realized (n : Nat) : tree n (path n) = chain n ∧ Header.sorted n (path n) := by
  induction n with
  | zero => exact ⟨rfl,trivial⟩
  | succ n ih =>
    constructor
    · change tree (n+1) ((0,1),[Sum.inr (path n)]) = _
      rw [tree,chain,← ih.1]; simp [emit,form,node]
    · rw [Header.sorted]
      refine ⟨by exact List.pairwise_singleton _ _,?_⟩
      intro y h
      change Sum.inr y ∈ ([Sum.inr (path n)] : List (Key ⊕ D n)) at h
      have e := Sum.inr.inj (List.mem_singleton.mp h)
      exact e.symm ▸ ih.2

theorem sortedRoot (n : Nat) : tree (n+1) (path (n+1)) = root n ∧ Header.sorted (n+1) (path (n+1)) :=
  realized (n+1)

theorem descent (n : Nat) (f : Nat → Nat → Ordering) :
    treeCmp f (root (n+1)) (root n) = .lt := by
  have H (i : Nat) : treeCmp f (chain (i+1)) (chain i) = .lt := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (treeCmp f (chain (i+1)) (chain i)).then .eq = .lt
      rw [ih]; rfl
  change (treeCmp f (chain (n+1)) (chain n)).then .eq = .lt
  rw [H]; rfl

theorem impossible {X : Type} {lt : X → X → Prop} (wf : WellFounded lt)
    (g : Grove → X) (f : Nat → Nat → Ordering)
    (pres : ∀ i j, treeCmp f (root i) (root j) = .lt → lt (g (root i)) (g (root j))) :
    False := by
  have H (x : X) (h : Acc lt x) : ∀ i, g (root i) ≠ x := by
    induction h with
    | intro x _ ih =>
      intro i e
      subst x
      exact ih _ (pres _ _ (descent i f)) (i+1) rfl
  exact H _ (wf.apply _) 0 rfl

def bad : Word := [(0,0,0),(1,1,1),(2,1,1),(3,2,1)]
theorem rejected :
    accepted bad true = false ∧ checkAt bad true 2 = false ∧
    (minima (level bad) true (level bad 2) (bottom bad 2)).head? = some 1 ∧
    level bad 1 = level bad 2 ∧ guard bad 2 1 false = false ∧
    compare (read bad 2 false false) (read bad 1 false false) = .gt := by
  decide +kernel
#print axioms impossible
#print axioms rejected
end BM4Tie.Obstruction

namespace BM4Tie.Unary
open BM4Tie.Nested BM4Tie.Forks BM4Section BM4Transport BM4Last BM4Branch.Reverse
open BM4CutWitness BM4Names BM4Rise
variable {A : Type}
def Path : Nat → Type
  | 0 => Unit
  | n+1 => List (Path n)

def join (f : X → List Nat) (b : Nat) : List X → List Nat
  | [] => []
  | x :: xs => b :: (f x ++ join f b xs)

def spell (b : Nat) : (n : Nat) → Path n → List Nat
  | 0,_ => []
  | n+1,xs => join (spell (b+1) n) b xs

def plan : (n : Nat) → Path n → Plan (n+1)
  | 0,_ => .inr []
  | n+1,xs => .inr (xs.map (fun x => .inr (plan n x)))

def key (n : Nat) (x : Path n) := name (n+1) (plan n x)
def row (n : Nat) (xs : List (Path n)) : Items :=
  xs.map (fun x => .inr (key n x))

theorem step (n : Nat) (xs : List (Path n)) :
    key (n+1) xs = raisedKey (row n xs) := by
  simp [key,plan,name,row,List.map_map,Function.comp_def]

def low (b : Nat) : List Nat → Prop
  | [] => True
  | a::_ => a < b

theorem before (b : Nat) (xs : List Nat) (h : low b xs) (ys : List Nat) :
    compare xs (b::ys) = .lt := by
  cases xs with
  | nil => rfl
  | cons a xs => rw [List.compare_cons_cons,Nat.compare_eq_lt.mpr h]; rfl

theorem afterLow (b : Nat) (xs : List Nat) (h : low b xs) (ys : List Nat) :
    compare (b::ys) xs = .gt := by
  rw [Std.OrientedOrd.eq_swap,before b xs h]; rfl

theorem nextLow (b n : Nat) (xs : List (Path n)) {t : List Nat} (h : low b t) :
    low (b+1) (spell b (n+1) xs ++ t) := by
  cases xs with
  | nil => cases t with
    | nil => trivial
    | cons a => exact Nat.lt_succ_of_lt h
  | cons => exact Nat.lt_succ_self _

theorem compareTail (b n m : Nat) (x : Path n) (y : Path m)
    (s t : List Nat) (hs : low b s) (ht : low b t) :
    compare (spell b n x ++ s) (spell b m y ++ t) =
      (compare (key n x) (key m y)).then (compare s t) := by
  induction n generalizing m b y s t with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      change List (Path m) at y
      rw [step m y,show key 0 x = raisedKey [] from rfl,raisedSign]
      cases y with
      | nil => rfl
      | cons => exact before b s hs _
  | succ n ih =>
    change List (Path n) at x
    cases m with
    | zero =>
      rw [step n x,show key 0 y = raisedKey [] from rfl,raisedSign]
      cases x with
      | nil => rfl
      | cons => exact afterLow b t ht _
    | succ m =>
      change List (Path m) at y
      rw [step n x,step m y,raisedSign]
      induction x generalizing y with
      | nil => cases y with
        | nil => rfl
        | cons => exact before b s hs _
      | cons a xs hr =>
        cases y with
        | nil => exact afterLow b t ht _
        | cons c ys =>
          have l := nextLow b n xs hs
          have k := nextLow b m ys ht
          have H := ih (b+1) m a c _ _ l k
          rw [hr] at H
          simp only [spell,join,List.cons_append,List.append_assoc,List.compare_cons_cons,
            Std.compare_self,Ordering.eq_then,row,List.map_cons,List.compareLex_cons_cons]
          rw [Ordering.then_assoc]
          exact H

theorem exactCmp (b n m : Nat) (x : Path n) (y : Path m) :
    compare (spell b n x) (spell b m y) = compare (key n x) (key m y) := by
  have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  simpa only [List.append_nil,Std.compare_self,E] using
    compareTail b n m x y [] [] trivial trivial

theorem floor (b n : Nat) (x : Path n) :
    ∀ a ∈ spell b n x, b ≤ a := by
  induction n generalizing b with
  | zero => simp [spell]
  | succ n ih =>
    change List (Path n) at x
    induction x with
    | nil => simp [spell,join]
    | cons a xs hr =>
      intro j hj
      simp only [spell,join,List.mem_cons,List.mem_append] at hj
      rcases hj with rfl|h|h
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih _ _ j h)
      · exact hr j h

-- A tie is tested against the previous occurrence after
-- deleting only strictly higher intervening levels.
def Safe (l : List Nat) := ∀ (p : List Nat) (b : Nat) (d t : List Nat),
  l = p ++ b :: (d ++ b :: t) → (∀ a ∈ d, b < a) →
  compare (b::t) (b::(d ++ b::t)) = .lt

theorem dropSafe {p l : List Nat} (h : Safe (p ++ l)) : Safe l := by
  intro q b d t e r
  exact h (p++q) b d t (by rw [e,List.append_assoc]) r

theorem stepBound (b n : Nat) (x y : Path n) (xs : List (Path n)) (s : List Nat)
    (hs : low b s) (h : Safe (spell b (n+1) (x::y::xs) ++ s)) :
    compare (key n x) (key n y) ≠ .lt := by
  let d := spell (b+1) n x
  let t := spell (b+1) n y ++ (spell b (n+1) xs ++ s)
  have G := h [] b d t (by simp [spell,join,d,t]) (floor _ _ _)
  rw [List.compare_cons_cons,Std.compare_self,Ordering.eq_then] at G
  have F := compareTail (b+1) n n y x _ (b::t) (nextLow b n xs hs) (Nat.lt_succ_self _)
  change compare t (d ++ b::t) = _ at F
  intro bad
  rw [F,Std.OrientedOrd.eq_swap (a:=key n y),bad] at G
  contradiction

def localOrder (n : Nat) (x y : Path n) := compare (key n x) (key n y) ≠ .lt

theorem siblings (b n : Nat) (xs : List (Path n)) (s : List Nat)
    (hs : low b s) (h : Safe (spell b (n+1) xs ++ s)) : xs.Pairwise (localOrder n) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have H : Safe ((b :: spell (b+1) n x) ++ (spell b (n+1) xs ++ s)) := by
      simpa only [spell,join,List.cons_append,List.append_assoc] using h
    have tail := ih (dropSafe H)
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      have B := stepBound b n x y ys s hs h
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact B
      have C := (List.pairwise_cons.mp tail).1 _ hz
      intro l
      exact B (Nested.trans l C)

theorem safeSorted (b n : Nat) (x : Path n) (s : List Nat)
    (hs : low b s) (h : Safe (spell b n x ++ s)) : sortedPlan (n+1) (plan n x) := by
  induction n generalizing b s with
  | zero => simp [plan,sortedPlan,down,labelList]
  | succ n ih =>
    change List (Path n) at x
    simp only [plan,sortedPlan]
    constructor
    · simp only [labelList,down,List.pairwise_map]
      exact siblings b n x s hs h
    · intro y hy
      obtain ⟨z,hz,g⟩ := List.mem_map.mp hy
      cases g
      induction x with
      | nil => contradiction
      | cons a xs hr =>
        have H : Safe ((b :: spell (b+1) n a) ++ (spell b (n+1) xs ++ s)) := by
          simpa only [spell,join,List.cons_append,List.append_assoc] using h
        rcases List.mem_cons.mp hz with rfl|hz
        · apply ih (b+1) _ _ (nextLow b n xs hs)
          exact dropSafe (p:=[b]) (by simpa only [List.cons_append,List.nil_append] using H)
        · exact hr (dropSafe H) hz (List.mem_map.mpr ⟨_,hz,rfl⟩)

def stamp (c d : Nat) : List Nat → Key
  | [] => []
  | a::xs => [d,0,a,c] :: stamp c (d+1) xs

theorem stampSign (c d : Nat) (xs ys : List Nat) :
    compare (stamp c d xs) (stamp c d ys) = compare xs ys := by
  induction xs generalizing d ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
      simp only [stamp,List.compare_cons_cons,Std.compare_self,Ordering.eq_then,ih,E]

variable {w : Word} {mode : Bool} {c v : Nat}
def endsBefore (d : Nat) : Key → Prop
  | [] => True
  | (a::_)::_ => a < d
  | _ => False

def Begins (c : Nat) (xs : List Nat) (t : Key) :=
  ∃ rest, t = stamp c 0 xs ++ rest ∧ endsBefore xs.length rest

theorem whole {xs : List Nat} {t : Key} (h : t = stamp c 0 xs) : Begins c xs t :=
  ⟨[],by rw [List.append_nil,h],trivial⟩

theorem firstLess (d : Nat) (xs ys : List Nat) (s t : Key)
    (hs : endsBefore (d+xs.length) s) (h : compare xs ys = .lt) :
    compare (stamp c d xs ++ s) (stamp c d ys ++ t) = .lt := by
  induction xs generalizing d ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      cases s with
      | nil => rfl
      | cons a s =>
        cases a with
        | nil => contradiction
        | cons i l =>
          have lt : i < d := hs
          simp [stamp,List.compare_cons_cons,Nat.compare_eq_lt.mpr lt]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [List.compare_cons_cons] at h
      simp only [stamp,List.cons_append,List.compare_cons_cons,Std.compare_self,Ordering.eq_then]
      cases e : compare a b with
      | lt => rfl
      | eq =>
        rw [e,Ordering.eq_then] at h
        have K := ih (d+1) ys (by rw [List.length_cons] at hs; rwa [show d+1+xs.length =
          d+(xs.length+1) by omega]) h
        simpa using K
      | gt => rw [e] at h; contradiction

theorem project {xs ys : List Nat} {s t : Key} (l : Begins c xs s) (r : Begins c ys t)
    (h : compare xs ys = .lt) : compare s t = .lt := by
  obtain ⟨u,rfl,k⟩ := l
  obtain ⟨v,rfl,_⟩ := r
  exact firstLess _ _ _ _ _ (by simpa using k) h

def Along (w : Word) (c : Nat) (v : Nat) : List Nat → Prop
  | [] => True
  | a::xs => v < w.length ∧ level w v = a ∧
    Begins c (a::xs) (read w v false false) ∧
    (xs ≠ [] → bottom w (v+1) = v :: bottom w v) ∧ Along w c (v+1) xs

def line (v : Nat) : List Nat → BM4Scan.Forest
  | [] => .nil
  | _::xs => .node v (line (v+1) xs) .nil

def labels (w : Word) (c v : Nat) : List Nat → Prop
  | [] => True
  | a::xs => level w v = a ∧ colour w v = c ∧ labels w c (v+1) xs

theorem stamped (d : Nat) {xs : List Nat} (h : labels w c v xs) :
    flat (pre (level w) (colour w) d (line v xs)) = stamp c d xs := by
  induction xs generalizing v d with
  | nil => rfl
  | cons a xs ih =>
    rcases h with ⟨l,k,t⟩
    simp [line,pre,flat,l,k,stamp,ih (v:=v+1) (d:=d+1) t]

theorem along {a : Nat} {xs : List Nat}
    (h : Complete w v (line (v+1) xs)) (l : labels w c v (a::xs)) :
    Along w c v (a::xs) := by
  induction xs generalizing v a with
  | nil =>
    have H := h.fits
    exact ⟨by omega,l.1,whole ((originalRead (v,_) h).trans (stamped 0 l)),by simp,trivial⟩
  | cons b bs ih =>
    have H := h.fits
    refine ⟨by omega,l.1,whole ((originalRead (v,_) h).trans (stamped 0 l)),?_,?_⟩
    · intro _
      have s := h.shape.2.1
      change BM4Scan.before (depth w) (v+1) (depth w (v+1)) = _
      rw [s,startAt]
    · apply ih _ l.2.2
      have S := h.shape
      have L := h.last
      simp only [line,BM4Scan.numbered,BM4Scan.size,Nat.add_zero,← Nat.add_assoc] at H S L
      exact ⟨by rw [S.2.1]; exact S.2.2.1,by omega,by intro q; specialize L q; omega⟩

def scanAt (w : Word) (b v : Nat) := (minima (level w) true b (bottom w v)).head?

theorem hit (b : Nat) (d t : List Nat) (h : Along w c v (b::(d ++ b::t)))
    (high : ∀ a ∈ d, b < a) :
    ∃ j, Along w c j (b::t) ∧ scanAt w b j = some v := by
  have K : scanAt w b (v+1) = some v := by
    simp [scanAt,h.2.2.2.1 (by simp),minima,h.2.1]
  have J := h.2.2.2.2
  generalize v+1 = i at K J
  clear h
  induction d generalizing i with
  | nil => exact ⟨i,J,K⟩
  | cons a ds ih =>
    have H := high a List.mem_cons_self
    have B : scanAt w b (i+1) = some v := by
      unfold scanAt at K ⊢
      rw [J.2.2.2.1 (by simp),minima,ite_eq_right _]
      · exact K
      · simp [J.2.1,Nat.not_lt_of_ge (Nat.le_of_lt H),Nat.ne_of_gt H]
    exact ih (fun x hx => high x (List.mem_cons_of_mem _ hx)) _ B J.2.2.2.2

theorem safe (g : accepted w mode = true) {xs : List Nat} (h : Along w c v xs) :
    Safe xs := by
  intro p b d t e high
  subst xs
  have I : ∃ i, Along w c i (b :: (d ++ b :: t)) := by
    induction p generalizing v with
    | nil => exact ⟨v,h⟩
    | cons a p ih => exact ih h.2.2.2.2
  obtain ⟨i,F⟩ := I
  obtain ⟨j,J,K⟩ := hit b d t F high
  have G := List.all_eq_true.mp g j (List.mem_range.mpr J.1)
  unfold checkAt at G
  simp only [Bool.and_eq_true] at G
  have tie := G.1.2
  unfold scanAt at K
  have T : compare (read w j false false) (read w i false false) = .lt := by
    simpa [J.2.1,K,F.2.1,BM4CutWitness.guard] using tie
  cases E : compare (b::t) (b::(d ++ b::t)) with
  | lt => rfl
  | eq =>
    have len := congrArg List.length (Std.LawfulEqOrd.compare_eq_iff_eq.mp E)
    simp only [List.length_cons,List.length_append] at len
    omega
  | gt =>
    have R := project F.2.2.1 J.2.2.1 (by rw [Std.OrientedOrd.eq_swap,E]; rfl)
    rw [Std.OrientedOrd.eq_swap,R] at T
    contradiction

-- Read from right to left. The first projection is the unfinished
-- block before the first separator. The second stores complete blocks.
def splitAtLevel (b : Nat) : List Nat → List Nat × List (List Nat)
  | [] => ([],[])
  | a::xs =>
    let z := splitAtLevel b xs
    if a = b then ([],z.1::z.2) else (a::z.1,z.2)

def parsePath (b : Nat) : (n : Nat) → List Nat → Path n
  | 0,_ => ()
  | n+1,xs => (splitAtLevel b xs).2.map (parsePath (b+1) n)

def walk (u : Nat) : List Nat → Prop
  | [] => True
  | a::xs => a ≤ u ∧ walk (a+1) xs

def boundedBy (b n : Nat) (xs : List Nat) := ∀ j ∈ xs, b ≤ j ∧ j < b+n

theorem walkOf (g : accepted w mode = true) {a : Nat} {xs : List Nat}
    (h : Along w c v (a::xs)) : walk (a+1) xs := by
  induction xs generalizing v a with
  | nil => trivial
  | cons j xs ih =>
    have J := h.2.2.2.2
    have H := (edgeLaw g _ _ J.1 h.1 (h.2.2.2.1 (by simp))).1
    rw [J.2.1,h.2.1] at H
    exact ⟨H,ih J⟩

theorem decode (b n : Nat) (xs : List Nat) (h : boundedBy b n xs) (l : walk b xs) :
    spell b n (parsePath b n xs) = xs := by
  induction n generalizing b xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      have H := h a List.mem_cons_self
      omega
  | succ n ih =>
    let f := parsePath (b+1) n
    let body := spell (b+1) n
    have aux (ys : List Nat) (k : boundedBy b (n+1) ys) (u : Nat) (r : walk u ys) :
        let z := splitAtLevel b ys
        z.1 ++ join body b (z.2.map f) = ys ∧
        boundedBy (b+1) n z.1 ∧ walk u z.1 ∧ (u ≤ b → z.1 = []) := by
      induction ys generalizing u with
      | nil => exact ⟨rfl,by intro j hj; contradiction,trivial,fun _ => rfl⟩
      | cons a ys hr =>
        have A := k a List.mem_cons_self
        have L := r.1
        obtain ⟨eq,hb,hw,_⟩ := hr (fun j hj => k j (List.mem_cons_of_mem _ hj)) (a+1) r.2
        by_cases e : a = b
        · subst a
          simp only [splitAtLevel,ite_true,List.map_cons,join,List.nil_append]
          rw [show body (f (splitAtLevel b ys).1) = _ from ih (b+1) _ hb hw,eq]
          exact ⟨rfl,by intro j hj; contradiction,trivial,fun _ => trivial⟩
        · simp only [splitAtLevel,ite_eq_right e,List.cons_append]
          refine ⟨congrArg (List.cons a) eq,?_,⟨L,hw⟩,by omega⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · omega
          · exact hb _ hj
    obtain ⟨e,_,_,z⟩ := aux xs h b l
    rw [z (Nat.le_refl _),List.nil_append] at e
    exact e

def term (A : Type) (b n : Nat) (xs : List Nat) :=
  compile A 1 (n+1) (plan n (parsePath b n xs))

theorem admit (e : Env A) (b n : Nat) (xs : List Nat)
    (bounds : boundedBy b n xs) (steps : walk b xs) (h : Safe xs) :
    admitted (rules 1 book) e (n+2) compare (term A b n xs) := by
  apply (Nested.exact e 1 _ _).mpr
  apply safeSorted b _ _ [] trivial
  rw [List.append_nil,decode b n xs bounds steps]; exact h

theorem compareTerm (e : Env A) (b n m : Nat) (xs ys : List Nat)
    (hx : boundedBy b n xs) (lx : walk b xs) (hy : boundedBy b m ys) (ly : walk b ys) :
    cmp (rules 1 book) e (n+2) (m+2) compare (term A b n xs) (term A b m ys) =
      compare xs ys := by
  rw [term,term,compareReal e (real _ _ _ _) (real _ _ _ _)]
  exact (exactCmp b n m _ _).symm.trans (by rw [decode b n xs hx lx,decode b m ys hy ly])

def unary (w : Word) (c v b : Nat) (xs : List Nat) :=
  Complete w v (line (v+1) xs) ∧ labels w c v (b::xs)

theorem admission (g : accepted w mode = true) {b n : Nat} {xs : List Nat}
    (chain : unary w c v b xs) (bounds : boundedBy b n (b::xs)) (e : Env A) :
    admitted (rules 1 book) e (n+2) compare (term A b n (b::xs)) := by
  have H := along chain.1 chain.2
  exact admit e _ _ _ bounds ⟨Nat.le_refl _,walkOf g H⟩ (safe g H)

theorem native {z : Word} {other : Bool} (g : accepted w mode = true)
    (k : accepted z other = true) {b u n m : Nat} {xs ys : List Nat}
    (l : unary w c v b xs) (r : unary z c u b ys)
    (h : boundedBy b n (b::xs)) (j : boundedBy b m (b::ys)) (e : Env A) :
    cmp (rules 1 book) e (n+2) (m+2) compare (term A b n (b::xs)) (term A b m (b::ys)) =
      compare (read w v false false) (read z u false false) := by
  have X := along l.1 l.2
  have Y := along r.1 r.2
  rw [(originalRead (v,_) l.1).trans (stamped 0 l.2),
      (originalRead (u,_) r.1).trans (stamped 0 r.2),stampSign]
  exact compareTerm e b n m _ _ h ⟨Nat.le_refl _,walkOf g X⟩ j ⟨Nat.le_refl _,walkOf k Y⟩

#print axioms admission
#print axioms native

open BM4Scan
def front (w : Word) : Forest → List Nat
  | .nil => []
  | .node i cs _ => level w i :: front w cs

def constant (w : Word) (c : Nat) : Forest → Prop
  | .nil => True
  | .node i cs _ => colour w i = c ∧ constant w c cs

theorem prefixRead (d : Nat) (f : Forest) (h : constant w c f) :
    ∃ t, flat (pre (level w) (colour w) d f) = stamp c d (front w f) ++ t ∧
      endsBefore (d+(front w f).length) t := by
  induction f generalizing d with
  | nil => exact ⟨[],rfl,trivial⟩
  | node i cs rs ih _ =>
    obtain ⟨t,H,L⟩ := ih (d+1) h.2
    refine ⟨t ++ flat (pre (level w) (colour w) d rs),?_,?_⟩
    · simp [pre,flat,flatAppend,H,stamp,front,h.1]
    · rw [front,List.length_cons,show d+((front w cs).length+1) =
        d+1+(front w cs).length by omega]
      cases t with
      | cons a => cases a <;> exact L
      | nil =>
        cases rs with
        | nil => trivial
        | node =>
          change d < d+1+(front w cs).length
          omega

theorem follow (f : Forest) (h : Complete w v f) (eq : colour w v = c)
    (col : constant w c f) : Along w c v (level w v :: front w f) := by
  have P {u : Nat} {s : Forest} (q : Complete w u s) (a : colour w u = c)
      (b : constant w c s) : Begins c (level w u :: front w s) (read w u false false) := by
    obtain ⟨t,E,L⟩ := prefixRead (w:=w) (c:=c) 0 (.node u s .nil) ⟨a,b⟩
    exact ⟨t,(originalRead (u,_) q).trans E,by simpa [front] using L⟩
  induction f generalizing v with
  | nil =>
    have H := h.fits
    exact ⟨by omega,rfl,P h eq col,by simp [front],trivial⟩
  | node i cs rs ih _ =>
    have L := h.last
    have H := h.fits
    have S := h.shape
    obtain ⟨rfl,D,C,R⟩ := S
    refine ⟨by omega,rfl,P h eq col,?_,?_⟩
    · intro _
      change BM4Scan.before (depth w) (v+1) (depth w (v+1)) = _
      rw [D,startAt]
    · apply ih _ col.1 col.2
      rw [size,← Nat.add_assoc,← Nat.add_assoc] at L H
      refine ⟨by rw [D]; exact C,by omega,?_⟩
      intro q
      cases rs with
      | nil =>
        simp only [size,Nat.add_zero] at L
        exact Nat.le_trans (L q) (by omega)
      | node =>
        obtain ⟨rfl,d,_,_⟩ := R
        omega

def lead (w : Word) (v : Nat) := level w v :: front w (children w v)
theorem admittedLead (g : accepted w mode = true) (hv : v < w.length)
    (col : constant w (colour w v) (children w v)) {n : Nat}
    (bounds : boundedBy (level w v) n (lead w v)) (e : Env A) :
    admitted (rules 1 book) e (n+2) compare (term A (level w v) n (lead w v)) := by
  have H := follow _ (complete g v hv) rfl col
  exact admit e _ _ _ bounds ⟨Nat.le_refl _,walkOf g H⟩ (safe g H)

def rest (w : Word) (v : Nat) := (read w v false false).drop (lead w v).length

theorem cancel (p s t : Key) :
    compare (p++s) (p++t) = compare s t := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,List.cons_append,List.compare_cons_cons,
      Std.compare_self,Ordering.eq_then,ih]

theorem factor {xs ys : List Nat} {s t : Key} (l : Begins c xs s) (r : Begins c ys t) :
    compare s t = (compare xs ys).then (compare (s.drop xs.length) (t.drop ys.length)) := by
  cases h : compare xs ys with
  | lt => exact project l r h
  | gt =>
    rw [Std.OrientedOrd.eq_swap (a:=s),project r l (by rw [Std.OrientedOrd.eq_swap,h]; rfl)]
    rfl
  | eq =>
    obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp h
    obtain ⟨p,rfl,_⟩ := l
    obtain ⟨q,rfl,_⟩ := r
    have length (d : Nat) (z : List Nat) : (stamp c d z).length = z.length := by
      induction z generalizing d <;> simp [stamp, *]
    have D (t : Key) : (stamp c 0 xs ++ t).drop xs.length = t := by
      simpa only [length] using List.drop_left (l₁:=stamp c 0 xs) (l₂:=t)
    rw [cancel,D,D]; rfl

theorem nativeLead {z : Word} {other : Bool} (g : accepted w mode = true)
    (k : accepted z other = true) {u n m : Nat} (hv : v < w.length) (hu : u < z.length)
    (l : constant w (colour w v) (children w v)) (r : constant z (colour z u) (children z u))
    (base : level w v = level z u) (col : colour w v = colour z u)
    (h : boundedBy (level w v) n (lead w v)) (j : boundedBy (level z u) m (lead z u))
    (e : Env A) :
    compare (read w v false false) (read z u false false) =
      (cmp (rules 1 book) e (n+2) (m+2) compare (term A (level w v) n (lead w v))
        (term A (level z u) m (lead z u))).then (compare (rest w v) (rest z u)) := by
  have X := follow _ (complete g v hv) rfl l
  have Y := follow _ (complete k u hu) rfl r
  have W : walk (level w v) (lead w v) := ⟨Nat.le_refl _,walkOf g X⟩
  have Z : walk (level z u) (lead z u) := ⟨Nat.le_refl _,walkOf k Y⟩
  rw [base] at W h ⊢
  rw [compareTerm e _ _ _ _ _ h W j Z]
  rw [col] at X
  exact factor X.2.2.1 Y.2.2.1

#print axioms admittedLead
#print axioms nativeLead

namespace Trial
def full : Word := [(0,0,0),(1,1,1),(2,2,1),(3,3,1),(4,2,1),(5,1,1),(6,2,1)]
def small : Word := full.take 6
def side : Word := full ++ [(2,2,1)]
theorem test :
    accepted full true = true ∧ accepted small true = true ∧ accepted side true = true ∧
    lead full 1 = [1,2,3,2,1,2] ∧ lead full 1 = lead side 1 ∧
    rest full 1 = [] ∧ rest side 1 = [[1,0,2,1]] ∧
    compare (read small 1 false false) (read full 1 false false) = .lt ∧
    compare (read full 1 false false) (read side 1 false false) = .lt := by
  decide +kernel
end Trial
end BM4Tie.Unary

namespace BM4Tie.Unary
open BM4Tie.Nested BM4Tie.Forks BM4Section BM4Transport BM4Last BM4Branch.Reverse
open BM4CutWitness BM4Names BM4Rise

def node (xs : List Row) := raisedKey (xs.map Sum.inr)
def decreasing (xs : List Row) := xs.Pairwise (fun i j => compare i j ≠ .lt)
inductive Her : Row → Prop where
  | make (xs : List Row) (ord : decreasing xs) (kids : ∀ i ∈ xs, Her i) : Her (node xs)

def below (x y : Row) := Her x ∧ compare x y = .lt

theorem nodeSign (xs ys : List Row) : compare (node xs) (node ys) = compare xs ys := by
  rw [node,node,raisedSign]
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,List.compare_cons_cons,ih]
      rfl

theorem emptyAcc : Acc below (node []) := by
  constructor
  rintro _ ⟨⟨xs,_,_⟩,h⟩
  rw [nodeSign] at h
  cases xs <;> contradiction

theorem consAcc (x : Row) (a : Acc below x) :
    ∀ xs, Acc below (node xs) → Acc below (node (x::xs)) := by
  induction a with
  | intro x _ outer =>
    have lower (ys : List Row) (h : ∀ y ∈ ys, below y x) : Acc below (node ys) := by
      induction ys with
      | nil => exact emptyAcc
      | cons y ys ih =>
        exact outer y (h y List.mem_cons_self) ys
          (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
    suffices ∀ t, Acc below t → ∀ xs, t = node xs → Acc below (node (x::xs)) from
      fun xs h => this _ h xs rfl
    intro t ht
    induction ht with
    | intro t _ inner =>
      rintro xs rfl
      constructor
      rintro _ ⟨⟨ys,ord,kids⟩,lt⟩
      rw [nodeSign] at lt
      cases ys with
      | nil => exact emptyAcc
      | cons y ys =>
        rw [List.compare_cons_cons] at lt
        have D := List.pairwise_cons.mp ord
        cases e : compare y x with
        | gt => rw [e] at lt; contradiction
        | eq =>
          obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp e
          rw [e,Ordering.eq_then] at lt
          exact inner (node ys) ⟨.make ys D.2 (fun z hz => kids z (List.mem_cons_of_mem _ hz)),
            by rwa [nodeSign]⟩ ys rfl
        | lt =>
          apply lower
          intro z hz
          refine ⟨kids z hz,?_⟩
          rcases List.mem_cons.mp hz with rfl|hz
          · exact e
          · cases k : compare z x with
            | lt => rfl
            | eq => exact False.elim (D.1 z hz (Nested.trans e (by rw [k]; decide)))
            | gt => exact False.elim (D.1 z hz (Nested.trans e (by rw [k]; decide)))

theorem herAcc {x : Row} (h : Her x) : Acc below x := by
  induction h with
  | make xs ord kids ih =>
    clear ord kids
    induction xs with
    | nil => exact emptyAcc
    | cons y ys hr =>
      exact consAcc _ (ih _ List.mem_cons_self) _ (hr fun z hz => ih z (List.mem_cons_of_mem _ hz))

theorem valid (n : Nat) (x : Path n) (h : sortedPlan (n+1) (plan n x)) :
    Her (key n x) := by
  induction n with
  | zero => exact Her.make [] List.Pairwise.nil (by simp)
  | succ n ih =>
    change List (Path n) at x
    have H : key (n+1) x = node (x.map (key n)) := by
      rw [step n x]; simp [node,row,Function.comp_def]
    rw [H]
    simp only [plan,sortedPlan] at h
    apply Her.make
    · rw [decreasing,List.pairwise_map]
      have B := h.1
      simp only [down,labelList,List.pairwise_map] at B
      exact B
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact ih y (h.2 _ (List.mem_map.mpr ⟨y,hy,rfl⟩))

-- Each path may have its own finite level bound.
def domain (b : Nat) (xs : List Nat) :=
  Safe xs ∧ walk b xs ∧ ∃ n, boundedBy b n xs

def smaller (b : Nat) (xs ys : List Nat) :=
  domain b xs ∧ compare xs ys = .lt

theorem pathAcc {b : Nat} {xs : List Nat} (h : domain b xs) : Acc (smaller b) xs := by
  have K (ys : List Nat) (g : domain b ys) :
      ∃ n, boundedBy b n ys ∧ Her (key n (parsePath b n ys)) := by
    obtain ⟨s,w,n,u⟩ := g
    refine ⟨n,u,valid _ _ (safeSorted b _ _ [] trivial ?_)⟩
    rw [List.append_nil,decode b n ys u w]; exact s
  suffices ∀ t, Acc below t → ∀ ys, domain b ys → ∀ m, boundedBy b m ys →
      key m (parsePath b m ys) = t → Acc (smaller b) ys by
    obtain ⟨n,u,a⟩ := K xs h
    exact this _ (herAcc a) xs h n u rfl
  intro t ht
  induction ht with
  | intro t _ ih =>
    rintro ys gy m u rfl
    constructor
    rintro zs ⟨gz,lt⟩
    obtain ⟨n,v,a⟩ := K zs gz
    apply ih _ ⟨a,?_⟩ zs gz n v rfl
    rw [← exactCmp b n m,decode b n zs v gz.2.1,decode b m ys u gy.2.1]
    exact lt

theorem wellFounded (b : Nat) :
    WellFounded (fun x y : Subtype (domain b) => compare x.val y.val = .lt) := by
  constructor
  intro x
  suffices ∀ ys, Acc (smaller b) ys → ∀ y : Subtype (domain b), y.val = ys →
      Acc (fun a z : Subtype (domain b) => compare a.val z.val = .lt) y from
    this _ (pathAcc x.property) x rfl
  intro ys a
  induction a with
  | intro ys _ ih =>
    rintro y rfl
    exact .intro _ fun z l => ih _ ⟨z.property,l⟩ z rfl

#print axioms wellFounded

structure Spot (b c : Nat) where
  word : Word
  mode : Bool
  pos : Nat
  ok : accepted word mode = true
  inside : pos < word.length
  base : level word pos = b
  col : colour word pos = c
  same : constant word (colour word pos) (children word pos)
  floor : ∀ j ∈ lead word pos, b ≤ j

variable {b c : Nat}
def Spot.path (x : Spot b c) := lead x.word x.pos
def Spot.body (x : Spot b c) := read x.word x.pos false false
def Spot.tail (x : Spot b c) := rest x.word x.pos

theorem Spot.good (x : Spot b c) : domain b x.path := by
  have H := follow _ (complete x.ok x.pos x.inside) rfl x.same
  refine ⟨safe x.ok H,⟨Nat.le_of_eq x.base,walkOf x.ok H⟩,?_⟩
  refine ⟨x.path.sum+1,?_⟩
  intro j hj
  have bound (xs : List Nat) (k : j ∈ xs) : j ≤ xs.sum := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp k with rfl|k
      · omega
      · have := ih k; omega
  have := bound _ hj
  exact ⟨x.floor _ hj,by omega⟩

theorem Spot.factor (x y : Spot b c) :
    compare x.body y.body = (compare x.path y.path).then (compare x.tail y.tail) := by
  have H := follow _ (complete x.ok x.pos x.inside) rfl x.same
  have G := follow _ (complete y.ok y.pos y.inside) rfl y.same
  rw [x.col] at H
  rw [y.col] at G
  exact Unary.factor H.2.2.1 G.2.2.1

theorem stable (f : Nat → Spot b c)
    (desc : ∀ i, compare (f (i+1)).body (f i).body = .lt) :
    ∃ k, ∀ j, k ≤ j → (f j).path = (f k).path ∧
      compare (f (j+1)).tail (f j).tail = .lt := by
  have D (i : Nat) : compare (f (i+1)).path (f i).path ≠ .gt := by
    intro g
    have H := desc i
    rw [Spot.factor,g] at H
    contradiction
  suffices ∃ k, ∀ j, k ≤ j → (f j).path = (f k).path by
    obtain ⟨k,h⟩ := this
    refine ⟨k,fun j l => ⟨h j l,?_⟩⟩
    have H := desc j
    rw [Spot.factor,h j l,h (j+1) (by omega),Std.compare_self,Ordering.eq_then] at H
    exact H
  have A (i : Nat) (a : Acc (smaller b) (f i).path) :
      ∃ k, ∀ j, k ≤ j → (f j).path = (f k).path := by
    generalize h : (f i).path = t at a
    induction a generalizing i with
    | intro t _ ih =>
      subst t
      by_cases E : ∀ j, i ≤ j → (f j).path = (f i).path
      · exact ⟨i,E⟩
      · apply Classical.byContradiction
        intro no
        apply E
        intro j l
        induction l with
        | refl => rfl
        | @step j _ prev =>
          have S := D j
          cases z : compare (f (j+1)).path (f j).path with
          | gt => contradiction
          | eq => exact (Std.LawfulEqOrd.compare_eq_iff_eq.mp z).trans prev
          | lt =>
            rw [prev] at z
            exact False.elim (no (ih _ ⟨(f (j+1)).good,z⟩ (j+1) rfl))
  exact A 0 (pathAcc (f 0).good)

#print axioms stable
end BM4Tie.Unary

namespace BM4Tie.Unary
open BM4Tie.Nested BM4Tie.Forks BM4Section BM4Transport BM4Last BM4Branch.Reverse
open BM4CutWitness BM4Names BM4Rise

-- A first path may cross the caller's lower boundary.
-- Split only at new strict minima.
def run (b : Nat) (xs : List Nat) := xs.takeWhile (fun i => decide (b ≤ i))
def more (b : Nat) (xs : List Nat) := xs.dropWhile (fun i => decide (b ≤ i))

theorem parts (b : Nat) (xs : List Nat) : run b xs ++ more b xs = xs :=
  List.takeWhile_append_dropWhile

theorem lower (b : Nat) (xs : List Nat) : low b (more b xs) := by
  have H := List.head?_dropWhile_not (fun i => decide (b ≤ i)) xs
  unfold more
  generalize xs.dropWhile (fun i => decide (b ≤ i)) = t at *
  cases t with
  | nil => trivial
  | cons => simpa [low] using H

theorem runBound (b : Nat) (xs : List Nat) : boundedBy b (xs.sum+1) (run b xs) := by
  induction xs with
  | nil => intro j h; contradiction
  | cons a xs ih =>
    intro j h
    rw [List.sum_cons]
    unfold run at h
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i e
      have := of_decide_eq_true e
      rcases List.mem_cons.mp h with rfl|h
      · omega
      · have := ih j h; omega
    · contradiction

theorem walkAppend {u : Nat} {xs ys : List Nat} (h : walk u (xs++ys)) :
    walk u xs ∧ ∃ v, walk v ys := by
  induction xs generalizing u with
  | nil => exact ⟨trivial,_,h⟩
  | cons a xs ih =>
    obtain ⟨t,z⟩ := ih h.2
    exact ⟨⟨h.1,t⟩,z⟩

def rankRun (b : Nat) (xs : List Nat) :=
  key (xs.sum+1) (parsePath b (xs.sum+1) (run b xs))

theorem runDecode {b : Nat} {xs : List Nat} (w : walk b xs) :
    spell b (xs.sum+1) (parsePath b (xs.sum+1) (run b xs)) = run b xs :=
  decode _ _ _ (runBound b xs) (walkAppend (by rwa [parts] : walk b (run b xs ++ more b xs))).1

theorem runValid {b : Nat} {xs : List Nat} (s : Safe xs) (w : walk b xs) :
    Her (rankRun b xs) := by
  apply valid
  apply safeSorted b _ _ _ (lower b xs)
  rwa [runDecode w,parts]

theorem splitSign {b : Nat} {xs ys : List Nat} (u : walk b xs) (v : walk b ys) :
    compare xs ys = (compare (rankRun b xs) (rankRun b ys)).then
      (compare (more b xs) (more b ys)) := by
  have H := compareTail b _ _ (parsePath b (xs.sum+1) (run b xs))
    (parsePath b (ys.sum+1) (run b ys)) _ _ (lower b xs) (lower b ys)
  rw [runDecode u,runDecode v,parts,parts] at H
  exact H

def chainOk (xs : List Nat) := Safe xs ∧ ∃ u, walk u xs
def chainLt (xs ys : List Nat) := chainOk xs ∧ compare xs ys = .lt

theorem cutOk (b : Nat) {xs : List Nat} (h : chainOk xs) : chainOk (more b xs) := by
  obtain ⟨s,u,w⟩ := h
  rw [← parts b xs] at s w
  exact ⟨dropSafe s,(walkAppend w).2⟩

theorem startsAt {b : Nat} {xs : List Nat} (h : chainOk (b::xs)) : walk b (b::xs) := by
  obtain ⟨_,u,w⟩ := h
  exact ⟨Nat.le_refl _,w.2⟩

theorem smallerLow (b : Nat) {xs ys : List Nat} (h : low b xs)
    (lt : compare ys xs = .lt) : low b ys := by
  cases ys with
  | nil => trivial
  | cons a ys =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      change x < b at h
      rw [List.compare_cons_cons] at lt
      cases z : compare a x with
      | gt => rw [z] at lt; contradiction
      | eq => rw [Std.LawfulEqOrd.compare_eq_iff_eq.mp z]; exact h
      | lt => exact Nat.lt_trans (Nat.compare_eq_lt.mp z) h

theorem pairAcc (b : Nat) (tails : ∀ ys, chainOk ys → low b ys → Acc chainLt ys) (k : Row) (ak : Acc below k) :
    ∀ t, Acc chainLt t → ∀ xs, chainOk xs → walk b xs →
    rankRun b xs = k → more b xs = t → Acc chainLt xs := by
  induction ak with
  | intro k _ outer =>
    intro t atail
    induction atail with
    | intro t pred inner =>
      rintro xs ok w rfl rfl
      constructor
      rintro ys ⟨oy,lt⟩
      have l : low (b+1) xs := by
        cases xs with
        | nil => trivial
        | cons => exact Nat.lt_succ_of_le w.1
      have wy : walk b ys := by
        have L := smallerLow (b+1) l lt
        cases ys with
        | nil => trivial
        | cons a ys => exact ⟨Nat.le_of_lt_succ L,(startsAt oy).2⟩
      rw [splitSign wy w] at lt
      cases h : compare (rankRun b ys) (rankRun b xs) with
      | gt => rw [h] at lt; contradiction
      | eq =>
        rw [h,Ordering.eq_then] at lt
        exact inner _ ⟨cutOk b oy,lt⟩ _ oy wy (Std.LawfulEqOrd.compare_eq_iff_eq.mp h) rfl
      | lt =>
        exact outer _ ⟨runValid oy.1 wy,h⟩ _ (tails _ (cutOk b oy) (lower b ys)) _ oy wy rfl rfl

theorem lowAcc (b : Nat) (xs : List Nat) (h : chainOk xs) (l : low b xs) :
    Acc chainLt xs := by
  induction b generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      constructor
      rintro ys ⟨_,lt⟩
      cases ys <;> contradiction
    | cons => exact False.elim (Nat.not_lt_zero _ l)
  | succ b ih =>
    have w : walk b xs := by
      cases xs with
      | nil => trivial
      | cons => exact ⟨Nat.le_of_lt_succ l,(startsAt h).2⟩
    exact pairAcc b ih _ (herAcc (runValid h.1 w)) _ (ih _ (cutOk b h) (lower b xs)) _ h w rfl rfl

theorem chainAcc {xs : List Nat} (h : chainOk xs) : Acc chainLt xs := by
  cases xs with
  | nil => exact lowAcc 0 [] h trivial
  | cons a xs => exact lowAcc (a+1) _ h (Nat.lt_succ_self _)

theorem wellFoundedChains :
    WellFounded (fun x y : Subtype chainOk => compare x.val y.val = .lt) := by
  constructor
  intro x
  suffices ∀ ys, Acc chainLt ys → ∀ y : Subtype chainOk, y.val = ys →
      Acc (fun a z : Subtype chainOk => compare a.val z.val = .lt) y from
    this _ (chainAcc x.property) x rfl
  intro ys a
  induction a with
  | intro ys _ ih =>
    rintro y rfl
    exact .intro _ fun z l => ih _ ⟨z.property,l⟩ z rfl

theorem leadOk {w : Word} {mode : Bool} (g : accepted w mode = true)
    (v : Nat) (hv : v < w.length) (h : constant w (colour w v) (children w v)) :
    chainOk (lead w v) := by
  have H := follow _ (complete g v hv) rfl h
  exact ⟨safe g H,level w v,Nat.le_refl _,walkOf g H⟩

-- All individual pieces still yield admitted sections.
theorem runAdmission {A : Type} (e : Env A) {xs : List Nat} {b : Nat}
    (h : chainOk xs) (w : walk b xs) :
    admitted (rules 1 book) e (xs.sum+1+2) compare (term A b (xs.sum+1) (run b xs)) := by
  apply (Nested.exact e 1 _ _).mpr
  apply safeSorted b _ _ _ (lower b xs)
  rw [runDecode w,parts]
  exact h.1

theorem runComparison {A : Type} (e : Env A) {xs ys : List Nat} {b : Nat}
    (u : walk b xs) (v : walk b ys) :
    compare xs ys = (cmp (rules 1 book) e (xs.sum+1+2) (ys.sum+1+2) compare
      (term A b (xs.sum+1) (run b xs)) (term A b (ys.sum+1) (run b ys))).then
        (compare (more b xs) (more b ys)) := by
  rw [term,term,compareReal e (real _ _ _ _) (real _ _ _ _)]
  exact splitSign u v

#print axioms wellFoundedChains
#print axioms runAdmission
#print axioms runComparison
theorem stabilizes (f : Nat → List Nat) (ok : ∀ i, chainOk (f i))
    (desc : ∀ i, compare (f (i+1)) (f i) ≠ .gt) :
    ∃ k, ∀ j, k ≤ j → (f j) = (f k) := by
  have A (i : Nat) (a : Acc chainLt (f i)) :
      ∃ k, ∀ j, k ≤ j → (f j) = (f k) := by
    generalize h : (f i) = t at a
    induction a generalizing i with
    | intro t _ ih =>
      subst t
      by_cases E : ∀ j, i ≤ j → (f j) = (f i)
      · exact ⟨i,E⟩
      · apply Classical.byContradiction
        intro no
        apply E
        intro j l
        induction l with
        | refl => rfl
        | @step j _ prev =>
          have S := desc j
          cases z : compare (f (j+1)) (f j) with
          | gt => contradiction
          | eq => exact (Std.LawfulEqOrd.compare_eq_iff_eq.mp z).trans prev
          | lt =>
            rw [prev] at z
            exact False.elim (no (ih _ ⟨ok (j+1),z⟩ (j+1) rfl))
  exact A 0 (chainAcc (ok 0))


structure Entry (c : Nat) where
  word : Word
  mode : Bool
  pos : Nat
  ok : accepted word mode = true
  inside : pos < word.length
  col : colour word pos = c
  same : constant word (colour word pos) (children word pos)

variable {c : Nat}
def Entry.path (x : Entry c) := lead x.word x.pos
def Entry.body (x : Entry c) := read x.word x.pos false false
def Entry.tail (x : Entry c) := rest x.word x.pos

theorem Entry.factor (x y : Entry c) :
    compare x.body y.body = (compare x.path y.path).then (compare x.tail y.tail) := by
  have H := follow _ (complete x.ok x.pos x.inside) rfl x.same
  have G := follow _ (complete y.ok y.pos y.inside) rfl y.same
  rw [x.col] at H
  rw [y.col] at G
  exact Unary.factor H.2.2.1 G.2.2.1

theorem stableWithDrops (f : Nat → Entry c)
    (desc : ∀ i, compare (f (i+1)).body (f i).body = .lt) :
    ∃ k, ∀ j, k ≤ j → (f j).path = (f k).path ∧
      compare (f (j+1)).tail (f j).tail = .lt := by
  have D (i : Nat) : compare (f (i+1)).path (f i).path ≠ .gt := by
    intro g
    have H := desc i
    rw [Entry.factor,g] at H
    contradiction
  obtain ⟨k,h⟩ := stabilizes (fun i => (f i).path)
    (fun i => leadOk (f i).ok _ (f i).inside (f i).same) D
  refine ⟨k,fun j l => ⟨h j l,?_⟩⟩
  have H := desc j
  rw [Entry.factor,h j l,h (j+1) (by omega),Std.compare_self,Ordering.eq_then] at H
  exact H

theorem dropExample :
    accepted Trial.full true = true ∧ lead Trial.full 2 = [2,3,2,1,2] ∧
    run 2 (lead Trial.full 2) = [2,3,2] ∧ more 2 (lead Trial.full 2) = [1,2] ∧
    constant Trial.full 1 (children Trial.full 2) := by
  refine ⟨Trial.test.1,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  repeat' first | constructor | rfl | trivial

#print axioms stableWithDrops
end BM4Tie.Unary


namespace BM4Tie.Climb
open BM4CutWitness BM4Names BM4Rise BM4Scan BM4Tie.Unary
variable {w : Word} {mode : Bool} {v d m a : Nat} {xs : List Nat}

def build (d m : Nat) : List Nat → Word
  | [] => []
  | a::xs => (d,m,a) :: build (d+1) (m+1) xs

def Span (w : Word) (v d m : Nat) (xs : List Nat) :=
  build d m xs <+: w.drop v

theorem step (h : Span w v d m (a::xs)) :
    v < w.length ∧ depth w v = d ∧ level w v = m ∧ colour w v = a ∧
    Span w (v+1) (d+1) (m+1) xs := by
  have H := h.length_le
  rw [build,List.length_cons,List.length_drop] at H
  have V : v < w.length := by omega
  rw [Span,build,List.drop_eq_getElem_cons V,List.cons_prefix_cons] at h
  refine ⟨V,?_,?_,?_,h.2⟩ <;>
    simp [depth,level,colour,List.getElem?_eq_getElem V,← h.1]

def digits (n : Nat) : List Nat → Key
  | [] => []
  | x::ys => [n,1,n,x] :: digits (n+1) ys

theorem cellPrefix (h : Span w v d m xs) :
    build 0 m xs <+: cells w v := by
  let p := fun j => j == v || decide (depth w v < depth w j)
  have aux (i : Nat) (ys : List Nat) (q : Span w (v+i) (d+i) (m+i) ys)
      (D : depth w v = d) :
      build i (m+i) ys <+: (((List.range w.length).drop (v+i)).takeWhile p).map (rel w v) := by
    induction ys generalizing i with
    | nil => exact List.nil_prefix
    | cons b ys ih =>
      obtain ⟨ok,e,l,k,s⟩ := step q
      have P : p (v+i) = true := by simp [p,e,D]; omega
      rw [build,List.drop_eq_getElem_cons (by simpa using ok),List.getElem_range,
        List.takeWhile_cons,ite_eq_left P,List.map_cons,List.cons_prefix_cons]
      refine ⟨by simp [rel,e,l,k,D],?_⟩
      exact ih (i+1) s
  cases xs with
  | nil => exact List.nil_prefix
  | cons => exact aux 0 _ h (step h).2.1

theorem digitsPrefix (h : Span w v d m (a::xs)) :
    digits 0 (a::xs) <+: read w v true false := by
  have T (i : Nat) (ys : List Nat) (z : Word) :
      digits i ys <+: mark m clear (build i (m+i) ys ++ z) := by
    induction ys generalizing i with
    | nil => exact List.nil_prefix
    | cons b ys ih =>
      have E : push clear i false = clear := by funext j; simp [push,clear]
      rw [digits,build,List.cons_append,mark]
      have N : decide (m+i < m) = false := by simp
      simp only [N,E,show clear i = false from rfl,Bool.false_or,Bool.false_eq_true,
        ite_false,Nat.add_sub_cancel_left,List.cons_prefix_cons]
      exact ⟨trivial,ih _⟩
  obtain ⟨t,e⟩ := cellPrefix h
  rw [normRead,(step h).2.2.1,← e]
  exact T 0 _ _

theorem normLess (i : Nat) (x y : List Nat) (u z : Key) (len : x.length ≤ y.length)
    (lt : compare x y = .gt) :
    compare (digits i x ++ u) (digits i y ++ z) = .gt := by
  induction x generalizing i y with
  | nil => cases y <;> contradiction
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons b ys =>
      rw [List.compare_cons_cons] at lt
      have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
      simp only [digits,List.cons_append,List.compare_cons_cons,Std.compare_self,Ordering.eq_then,E]
      cases e : compare a b with
      | gt => rfl
      | lt => rw [e] at lt; contradiction
      | eq =>
        rw [e,Ordering.eq_then] at lt
        exact ih _ _ (by simpa using len) lt

def find (w : Word) (v a : Nat) :=
  (minima (level w) true (level w v) (bottom w v)).find? (fun i => decide (colour w i ≤ a))

theorem parent {b : Nat} (h : Span w v d m (a::b::xs)) :
    bottom w (v+1) = v :: bottom w v := by
  obtain ⟨_,D,_,_,s⟩ := step h
  change BM4Scan.before (depth w) (v+1) (depth w (v+1)) = _
  rw [(step s).2.1,← D,startAt]

theorem nextFind {b : Nat} (h : Span w v d m (a::b::xs)) (c : Nat) :
    find w (v+1) c = if a ≤ c then some v else find w v c := by
  obtain ⟨_,_,L,C,s⟩ := step h
  unfold find
  rw [parent h,minima,ite_eq_left (by simp [L,(step s).2.2.1]),List.find?_cons]
  by_cases e : a ≤ c <;> simp [C,e]

theorem hit {r t : List Nat} (h : Span w v d m (a::(r++a::t)))
    (high : ∀ j ∈ r, a < j) :
    ∃ j k l, Span w j k l (a::t) ∧ m < l ∧ find w j a = some v := by
  suffices ∀ (i p q b : Nat) (ys : List Nat), Span w i p q (b::(ys++a::t)) →
      (∀ j ∈ ys, a < j) → m ≤ q →
      (if b ≤ a then some i else find w i a) = some v →
      ∃ j k l, Span w j k l (a::t) ∧ m < l ∧ find w j a = some v from
    this v d m a r h high (Nat.le_refl _) (by simp)
  intro i p q b ys
  induction ys generalizing i p q b with
  | nil =>
    intro H _ le f
    exact ⟨_,_,_,(step H).2.2.2.2,Nat.lt_succ_of_le le,(nextFind H a).trans f⟩
  | cons y ys ih =>
    intro H hi le f
    have G := hi y List.mem_cons_self
    apply ih (i+1) (p+1) (q+1) y (step H).2.2.2.2
      (fun z hz => hi z (List.mem_cons_of_mem _ hz)) (by omega)
    rw [ite_eq_right (Nat.not_le_of_lt G),nextFind H]
    exact f

theorem safeColours (g : accepted w mode = true) (h : Span w v d m xs) : Safe xs := by
  intro p b r t e high
  subst xs
  have P : ∃ i k l, Span w i k l (b::(r++b::t)) := by
    induction p generalizing v d m with
    | nil => exact ⟨_,_,_,h⟩
    | cons a p ih => exact ih (step h).2.2.2.2
  obtain ⟨i,k,l,H⟩ := P
  obtain ⟨j,o,u,J,rise,F⟩ := hit H high
  have G := List.all_eq_true.mp g j (List.mem_range.mpr (step J).1)
  unfold checkAt at G
  simp only [Bool.and_eq_true] at G
  have T := G.2
  unfold find at F
  have U := (step J).2.2.2.1
  have V := (step H).2.2.2.1
  have R : compare (read w j true false) (read w i true mode) = .lt := by
    rw [U,F] at T
    simpa [U,V,BM4CutWitness.guard,(step H).2.2.1,(step J).2.2.1,rise] using T
  have lt := Std.TransCmp.lt_of_lt_of_isLE R (strictSmaller w i mode)
  have len : (b::t).length < (b::(r++b::t)).length := by simp; omega
  cases E : compare (b::t) (b::(r++b::t)) with
  | lt => rfl
  | eq =>
    exact False.elim ((Nat.ne_of_lt len) (congrArg List.length (Std.LawfulEqOrd.compare_eq_iff_eq.mp E)))
  | gt =>
    obtain ⟨s,e⟩ := digitsPrefix J
    obtain ⟨z,f⟩ := digitsPrefix H
    rw [← e,← f,normLess 0 _ _ _ _ (Nat.le_of_lt len) E] at lt
    contradiction

theorem good (g : accepted w mode = true) (h : Span w v d m xs) : chainOk xs := by
  refine ⟨safeColours g h,?_⟩
  induction xs generalizing v d m with
  | nil => exact ⟨0,trivial⟩
  | cons a xs ih =>
    refine ⟨a,Nat.le_refl _,?_⟩
    cases xs with
    | nil => trivial
    | cons b xs =>
      obtain ⟨V,_,L,C,s⟩ := step h
      obtain ⟨W,_,M,D,_⟩ := step s
      have B := (edgeLaw g _ _ W V (parent h)).2.2 (by omega)
      rw [D,C] at B
      obtain ⟨_,T⟩ := ih s
      exact ⟨B,T.2⟩
#print axioms good

-- A boundary precedes the next possible joint rise.
def stop (d m : Nat) : Word → Prop
  | [] => True
  | (e,l,_)::_ => e < d ∨ (e = d ∧ l < m)

def blocks (P : List Nat → Prop) : Nat → Word → Prop
  | 0,w => w = []
  | k+1,w => w = [] ∨ ∃ d m a xs t,
      w = build d m (a::xs) ++ t ∧ stop (d+1+xs.length) (m+1+xs.length) t ∧
      P (a::xs) ∧ blocks P k t

def shape := blocks (fun _ => True)
def legal := blocks chainOk

theorem certify (g : accepted w mode = true) (k : Nat) (x : Word)
    (p : x <+: w.drop v) (s : shape k x) : legal k x := by
  induction k generalizing v x with
  | zero => exact s
  | succ k ih =>
    rw [shape,blocks] at s
    rw [legal,blocks]
    rcases s with rfl|⟨d,m,a,xs,t,rfl,L,_,T⟩
    · exact .inl rfl
    have H := good g ((List.prefix_append (build d m (a::xs)) t).trans p)
    refine .inr ⟨d,m,a,xs,t,rfl,L,H,ih (v:=v+(build d m (a::xs)).length) t ?_ T⟩
    obtain ⟨r,e⟩ := p
    rw [← List.drop_drop,← e,List.append_assoc,List.drop_left]
    exact List.prefix_append _ _

theorem stopSign (d m a : Nat) (s t : Word) (h : stop d m s) :
    compare (flat s) (flat ((d,m,a)::t)) = .lt := by
  cases s with
  | nil => rfl
  | cons x s =>
    obtain ⟨e,l,b⟩ := x
    rcases h with g|⟨rfl,g⟩ <;>
      simp [flat,List.compare_cons_cons,Nat.compare_eq_lt.mpr g]

theorem resume (d m : Nat) (xs ys : List Nat) (s t : Word)
    (h : stop (d+xs.length) (m+xs.length) s) (l : stop (d+ys.length) (m+ys.length) t) :
    compare (flat (build d m xs ++ s)) (flat (build d m ys ++ t)) =
      (compare xs ys).then (compare (flat s) (flat t)) := by
  induction xs generalizing d m ys with
  | nil =>
    cases ys with
    | nil => simp [build]
    | cons b ys => exact stopSign d m b s _ h
  | cons a xs ih =>
    cases ys with
    | nil =>
      rw [Std.OrientedOrd.eq_swap]
      have S := stopSign d m a t (build (d+1) (m+1) xs ++ s) l
      exact congrArg Ordering.swap S
    | cons b ys =>
      have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
      simp only [build,List.cons_append,flat,List.compare_cons_cons,Std.compare_self,
        Ordering.eq_then,E,Ordering.then_assoc]
      rw [ih]
      · simp only [List.length_cons] at h
        rwa [show d+1+xs.length = d+(xs.length+1) by omega,
          show m+1+xs.length = m+(xs.length+1) by omega]
      · simp only [List.length_cons] at l
        rwa [show d+1+ys.length = d+(ys.length+1) by omega,
          show m+1+ys.length = m+(ys.length+1) by omega]

theorem split (d m e l a b : Nat) (xs ys : List Nat) (s t : Word)
    (h : stop (d+1+xs.length) (m+1+xs.length) s)
    (k : stop (e+1+ys.length) (l+1+ys.length) t) :
    compare (flat (build d m (a::xs) ++ s)) (flat (build e l (b::ys) ++ t)) =
      (compare d e).then ((compare m l).then
        ((compare (a::xs) (b::ys)).then (compare (flat s) (flat t)))) := by
  by_cases D : d = e
  · subst e
    by_cases M : m = l
    · subst l
      rw [Std.compare_self,Std.compare_self,Ordering.eq_then,Ordering.eq_then]
      exact resume d m _ _ s t (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h)
        (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using k)
    · simp only [build,List.cons_append,flat,List.compare_cons_cons,Std.compare_self,Ordering.eq_then]
      cases z : compare m l <;> first | rfl | exact False.elim (M (Std.LawfulEqOrd.compare_eq_iff_eq.mp z))
  · simp only [build,List.cons_append,flat,List.compare_cons_cons]
    cases z : compare d e <;> first | rfl | exact False.elim (D (Std.LawfulEqOrd.compare_eq_iff_eq.mp z))

def lt (x y : Word) := compare (flat x) (flat y) = .lt
abbrev Piece (k : Nat) := Subtype (legal k)
def rel (k : Nat) (x y : Piece k) := lt x.val y.val
abbrev ord (k : Nat) (wf : WellFounded (rel k)) :=
  Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
    (Prod.lex ⟨_,wellFoundedChains⟩ ⟨_,wf⟩))

theorem emptyAcc (k : Nat) (x : Piece k) (h : x.val = []) : Acc (rel k) x := by
  constructor
  intro y l
  unfold rel lt at l
  rw [h] at l
  generalize flat y.val = z at l
  cases z <;> contradiction

theorem descend (k : Nat) (wf : WellFounded (rel k))
    {d m e l a b : Nat} {xs ys : List Nat} {s t : Word}
    (h : stop (d+1+xs.length) (m+1+xs.length) s)
    (j : stop (e+1+ys.length) (l+1+ys.length) t)
    (A : chainOk (a::xs)) (B : chainOk (b::ys)) (S : legal k s) (T : legal k t)
    (p : lt (build d m (a::xs) ++ s) (build e l (b::ys) ++ t)) :
    (ord k wf).rel (d,m,⟨a::xs,A⟩,⟨s,S⟩) (e,l,⟨b::ys,B⟩,⟨t,T⟩) := by
  unfold lt at p
  rw [split _ _ _ _ _ _ _ _ _ _ h j] at p
  cases D : compare d e with
  | gt => rw [D] at p; contradiction
  | lt => exact .left _ _ (Nat.compare_eq_lt.mp D)
  | eq =>
    obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp D
    rw [D,Ordering.eq_then] at p
    apply Prod.Lex.right
    cases M : compare m l with
    | gt => rw [M] at p; contradiction
    | lt => exact .left _ _ (Nat.compare_eq_lt.mp M)
    | eq =>
      obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp M
      rw [M,Ordering.eq_then] at p
      apply Prod.Lex.right
      cases C : compare (a::xs) (b::ys) with
      | gt => rw [C] at p; contradiction
      | lt => exact .left _ _ C
      | eq =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj (Std.LawfulEqOrd.compare_eq_iff_eq.mp C)
        rw [C,Ordering.eq_then] at p
        exact .right _ p

theorem wfPieces (k : Nat) : WellFounded (rel k) := by
  induction k with
  | zero =>
    exact ⟨fun x => emptyAcc 0 x x.property⟩
  | succ k ih =>
    let R := ord k ih
    have H (z : Nat × Nat × Subtype chainOk × Piece k) (az : Acc R.rel z) :
        ∀ (x : Piece (k+1)) d m a xs t (A : chainOk (a::xs)) (T : legal k t),
          z = (d,m,⟨a::xs,A⟩,⟨t,T⟩) →
          x.val = build d m (a::xs) ++ t → stop (d+1+xs.length) (m+1+xs.length) t →
          Acc (rel (k+1)) x := by
      induction az with
      | intro z _ sub =>
        rintro x d m a xs t A T rfl E L
        constructor
        intro y h
        have Y := y.property
        change legal (k+1) y.val at Y; unfold legal at Y; rw [blocks] at Y
        rcases Y with nil|⟨e,l,b,ys,s,F,M,B,S⟩
        · exact emptyAcc _ _ nil
        · unfold rel at h
          rw [F,E] at h
          exact sub _ (descend k ih M L B A S T h) y e l b ys s B S rfl F M
    constructor
    intro x
    have X := x.property
    change legal (k+1) x.val at X; unfold legal at X; rw [blocks] at X
    rcases X with nil|⟨d,m,a,xs,t,E,L,A,T⟩
    · exact emptyAcc _ _ nil
    · exact H _ (R.wf.apply _) x d m a xs t A T rfl E L

def admitted (k : Nat) (w : Word) := shape k w ∧ ∃ mode, accepted w mode = true

theorem wellFounded (k : Nat) :
    WellFounded (fun x y : Subtype (admitted k) => lt x.val y.val) := by
  let f : Subtype (admitted k) → Piece k := fun x =>
    ⟨x.val,by
      obtain ⟨s,u,g⟩ := x.property
      exact certify (v:=0) g k _ (by simp) s⟩
  exact InvImage.wf f (wfPieces k)
#print axioms wellFounded

def liftDepth (h : Nat) (x : Word) : Word :=
  x.map fun p => (h+p.1,p.2)

theorem liftBuild (h d m : Nat) (xs : List Nat) (t : Word) :
    liftDepth h (build d m xs ++ t) = build (h+d) m xs ++ liftDepth h t := by
  induction xs generalizing d m with
  | nil => rfl
  | cons a xs ih =>
    rw [build,List.cons_append,build,List.cons_append]
    exact congrArg (List.cons (h+d,m,a)) (ih (d+1) (m+1))

theorem certifyAt (g : accepted w mode = true) (h k : Nat) (x : Word)
    (p : liftDepth h x <+: w.drop v) (s : shape k x) : legal k x := by
  induction k generalizing v x with
  | zero => exact s
  | succ k ih =>
    rw [shape,blocks] at s
    rw [legal,blocks]
    rcases s with rfl|⟨d,m,a,xs,t,rfl,L,_,T⟩
    · exact .inl rfl
    rw [liftBuild] at p
    have H := good g ((List.prefix_append (build (h+d) m (a::xs)) _).trans p)
    refine .inr ⟨d,m,a,xs,t,rfl,L,H,ih (v:=v+(build (h+d) m (a::xs)).length) t ?_ T⟩
    obtain ⟨r,e⟩ := p
    rw [← List.drop_drop,← e,List.append_assoc,List.drop_left]
    exact List.prefix_append _ _

theorem subPrefix (w : Word) (v : Nat) : liftDepth (depth w v) (cells w v) <+: w.drop v := by
  have E : liftDepth (depth w v) (cells w v) =
      (subtree w v).map (fun i => (w[i]?).getD (0,0,0)) := by
    unfold liftDepth cells
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    have e := List.all_eq_true.mp List.all_takeWhile j
      (show j ∈ ((List.range w.length).drop v).takeWhile
        (fun i => i == v || decide (depth w v < depth w i)) from hj)
    simp at e
    have L : depth w v ≤ depth w j := by rcases e with rfl|h <;> omega
    change (depth w v + (depth w j-depth w v),level w j,colour w j) = _
    rw [Nat.add_sub_of_le L]; rfl
  rw [E]
  have F : ((List.range w.length).drop v).map (fun i => (w[i]?).getD (0,0,0)) = w.drop v := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_drop] at hj
      rw [List.getElem_map,List.getElem_drop,List.getElem_range,List.getElem_drop,
        List.getElem?_eq_getElem (by omega)]
      rfl
  exact F ▸ (List.takeWhile_prefix _).map (fun i => (w[i]?).getD (0,0,0))

structure Root (k : Nat) where
  word : Word
  mode : Bool
  pos : Nat
  ok : accepted word mode = true
  inside : pos < word.length
  bound : shape k (cells word pos)

def Root.native {k : Nat} (x : Root k) := read x.word x.pos false false

theorem nativeWF (k : Nat) :
    WellFounded (fun x y : Root k => compare x.native y.native = .lt) := by
  let f : Root k → Piece k := fun x => ⟨cells x.word x.pos,
    certifyAt x.ok _ _ _ (subPrefix x.word x.pos) x.bound⟩
  apply Subrelation.wf _ (InvImage.wf f (wfPieces k))
  intro x y h
  rw [Root.native,Root.native,flatRead,flatRead] at h
  exact h
#print axioms nativeWF

-- Compute the number of maximal simultaneous rises.
def count : Word → Nat
  | [] => 0
  | [_] => 1
  | (d,m,_)::(e,l,b)::xs =>
    if e = d+1 ∧ l = m+1 then count ((e,l,b)::xs) else count ((e,l,b)::xs) + 1

def bounded : Word → Prop
  | [] => True
  | [_] => True
  | (d,m,_)::(e,l,b)::xs =>
    (e < d+1 ∨ (e = d+1 ∧ l ≤ m+1)) ∧ bounded ((e,l,b)::xs)

theorem boundPrefix (g : accepted w mode = true) (h : Nat) (x : Word)
    (p : liftDepth h x <+: w.drop v) : bounded x := by
  induction x generalizing v with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨d,m,t⟩ := a
    cases xs with
    | nil => trivial
    | cons b ys =>
      obtain ⟨e,l,u⟩ := b
      have head {i a b c : Nat} {s : Word} (q : (a,b,c)::s <+: w.drop i) :
          i < w.length ∧ depth w i = a ∧ level w i = b ∧ s <+: w.drop (i+1) := by
        have L := q.length_le
        rw [List.length_cons,List.length_drop] at L
        have B : i < w.length := by omega
        rw [List.drop_eq_getElem_cons B,List.cons_prefix_cons] at q
        exact ⟨B,by simp [depth,List.getElem?_eq_getElem B,← q.1],
          by simp [level,List.getElem?_eq_getElem B,← q.1],q.2⟩
      change (h+d,m,t)::(h+e,l,u)::liftDepth h ys <+: w.drop v at p
      obtain ⟨V,D,M,P⟩ := head p
      obtain ⟨W,E,L,_⟩ := head P
      refine ⟨?_,ih P⟩
      have U := unitDepth g v W
      by_cases A : e < d+1
      · exact .inl A
      have par : bottom w (v+1) = v :: bottom w v := by
        change BM4Scan.before (depth w) (v+1) (depth w (v+1)) = _
        rw [beforeStep,ite_eq_left (by omega)]; rfl
      have := (edgeLaw g _ _ W V par).1
      exact .inr ⟨by omega,by omega⟩

theorem collect (d m a : Nat) (x : Word) (h : bounded ((d,m,a)::x)) :
    ∃ k xs t, count ((d,m,a)::x) = k+1 ∧ x = build (d+1) (m+1) xs ++ t ∧
      stop (d+1+xs.length) (m+1+xs.length) t ∧ shape k t := by
  induction x generalizing d m a with
  | nil => exact ⟨0,[],[],rfl,rfl,trivial,rfl⟩
  | cons y ys ih =>
    obtain ⟨e,l,b⟩ := y
    obtain ⟨k,xs,t,C,E,S,T⟩ := ih e l b h.2
    rw [count]
    split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      refine ⟨k,b::xs,t,C,by rw [build,List.cons_append,← E],?_,T⟩
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using S
    · rename_i ne
      refine ⟨k+1,[],(e,l,b)::ys,by rw [C],rfl,?_,?_⟩
      · have := h.1
        change e < d+1 ∨ e = d+1 ∧ l < m+1
        omega
      · rw [shape,blocks]
        exact .inr ⟨e,l,b,xs,t,by rw [build,List.cons_append,← E],S,trivial,T⟩

theorem counted (x : Word) (h : bounded x) (k : Nat) (l : count x ≤ k) : shape k x := by
  have mono {n : Nat} (y : Word) (q : shape n y) : shape (n+1) y := by
    induction n generalizing y with
    | zero => exact Or.inl q
    | succ n ih =>
      rw [shape,blocks] at q ⊢
      rcases q with nil|⟨d,m,a,xs,t,E,S,P,T⟩
      · exact .inl nil
      · exact .inr ⟨d,m,a,xs,t,E,S,P,ih _ T⟩
  induction l with
  | step _ ih => exact mono _ ih
  | refl =>
    cases x with
    | nil => rfl
    | cons a xs =>
      obtain ⟨d,m,c⟩ := a
      obtain ⟨n,ys,t,E,F,S,T⟩ := collect d m c xs h
      rw [E,shape,blocks]
      exact .inr ⟨d,m,c,ys,t,by rw [build,List.cons_append,← F],S,trivial,T⟩

structure At (k : Nat) where
  word : Word
  mode : Bool
  pos : Nat
  ok : accepted word mode = true
  inside : pos < word.length
  budget : count (cells word pos) ≤ k

def At.root {k : Nat} (x : At k) : Root k :=
  ⟨x.word,x.mode,x.pos,x.ok,x.inside,
    counted _ (boundPrefix x.ok _ _ (subPrefix x.word x.pos)) k x.budget⟩

theorem boundedNative (k : Nat) :
    WellFounded (fun x y : At k =>
      compare (read x.word x.pos false false) (read y.word y.pos false false) = .lt) :=
  InvImage.wf At.root (nativeWF k)
#print axioms boundedNative

namespace Trial
def left : Word := [(0,0,0),(1,1,1),(2,2,2),(3,3,1),(2,2,1),(3,3,1)]
def b : Word := [(0,0,0),(1,1,1),(2,2,2),(3,3,1),(2,2,1),(3,3,2)]
def c : Word := [(0,0,0),(1,1,1),(2,2,1),(3,3,2)]
theorem casesChecked :
    accepted left true = true ∧ accepted b true = true ∧
    count (cells left 1) = 2 ∧ count (cells b 1) = 2 ∧
    compare (read left 1 false false) (read b 1 false false) = .lt ∧
    accepted c true = false ∧ accepted c false = false ∧
    caller c 2 = some 1 ∧ guard c 2 1 false = false ∧
    (minima (level c) true (level c 2) (bottom c 2)).head? = some 1 ∧
    level c 1 ≠ level c 2 := by decide +kernel
end Trial

-- Without the caller test a late colour increase can move
-- arbitrarily far to the right in a single stretch.
def delay (n : Nat) := List.replicate (n+1) 1 ++ [2]

theorem reversal (n : Nat) :
    lt (build 1 1 (delay (n+1))) (build 1 1 (delay n)) := by
  have E (i : Nat) :
      compare (List.replicate (i+1) 1 ++ [2]) (List.replicate i 1 ++ [2]) = .lt := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ,List.cons_append]
      conv => lhs; rhs; rw [List.replicate_succ,List.cons_append]
      rw [List.compare_cons_cons,Std.compare_self,Ordering.eq_then]
      exact ih
  have R := resume 1 1 (delay (n+1)) (delay n) [] [] trivial trivial
  rw [show compare (delay (n+1)) (delay n) = .lt from E (n+1)] at R
  simpa only [lt,List.append_nil,Ordering.lt_then] using R

theorem unsafeDelay (n : Nat) : ¬ Safe (delay (n+1)) := by
  intro h
  have G := h [] 1 [] (List.replicate n 1 ++ [2])
    (by simp [delay,List.replicate_succ]) (by simp)
  have E : compare (delay (n+1)) (delay n) = .lt := by
    have R := resume 1 1 (delay (n+1)) (delay n) [] [] trivial trivial
    rw [List.append_nil,List.append_nil,reversal n] at R
    rw [Std.compare_self] at R
    cases z : compare (delay (n+1)) (delay n) <;> rw [z] at R <;> first | rfl | contradiction
  have F : compare (delay n) (delay (n+1)) = .lt := by
    simpa [delay,List.replicate_succ] using G
  rw [Std.OrientedOrd.eq_swap,E] at F
  contradiction

theorem excluded (g : accepted w mode = true) (n : Nat) :
    ¬ Span w v d m (delay (n+1)) :=
  fun h => unsafeDelay n (safeColours g h)
#print axioms excluded

-- No fixed budget can recur cofinally in a strict descent.
structure Point where
  word : Word
  mode : Bool
  pos : Nat
  ok : accepted word mode = true
  inside : pos < word.length

def Point.cost (x : Point) := count (cells x.word x.pos)
def Point.value (x : Point) := read x.word x.pos false false
def Point.cut (x : Point) (k : Nat) (h : x.cost ≤ k) : At k :=
  ⟨x.word,x.mode,x.pos,x.ok,x.inside,h⟩

theorem escape (f : Nat → Point)
    (desc : ∀ i, compare (f (i+1)).value (f i).value = .lt) (k : Nat) :
    ∃ n, ∀ j, n ≤ j → k < (f j).cost := by
  have far (i j : Nat) (l : i < j) : compare (f j).value (f i).value = .lt := by
    induction l with
    | refl => exact desc i
    | @step j _ ih => exact Std.TransCmp.lt_trans (desc j) ih
  apply Classical.byContradiction
  intro bad
  have next (n : Nat) : ∃ j, n ≤ j ∧ (f j).cost ≤ k := by
    apply Classical.byContradiction
    intro no
    apply bad
    exact ⟨n,fun j l => Nat.lt_of_not_ge (fun h => no ⟨j,l,h⟩)⟩
  have H (x : At k) : ∀ i (h : (f i).cost ≤ k), x ≠ (f i).cut k h := by
    induction x using (boundedNative k).induction with
    | h x ih =>
      rintro i h rfl
      obtain ⟨j,L,g⟩ := next (i+1)
      exact ih ((f j).cut k g) (far i j L) j g rfl
  obtain ⟨i,_,h⟩ := next 0
  exact H _ i h rfl

#print axioms escape

-- The remainder still has a finite decomposition, but with
-- no fixed budget shared by the sequence.
def covered (x : Word) := ∃ k, legal k x

structure First where
  d : Nat
  m : Nat
  a : Nat
  xs : List Nat
  t : Word
  boundary : stop (d+1+xs.length) (m+1+xs.length) t
  colours : chainOk (a::xs)
  tail : covered t

def First.head (x : First) := build x.d x.m (x.a::x.xs)
def First.word (x : First) := x.head ++ x.t

theorem firstExists {x : Word} (h : covered x) (ne : x ≠ []) :
    ∃ r : First, r.word = x := by
  obtain ⟨k,p⟩ := h
  cases k with
  | zero => exact False.elim (ne p)
  | succ k =>
    rw [legal,blocks] at p
    rcases p with z|⟨d,m,a,xs,t,rfl,L,H,T⟩
    · contradiction
    exact ⟨⟨d,m,a,xs,t,L,H,k,T⟩,rfl⟩

theorem natStable (f : Nat → Nat) (h : ∀ i, compare (f (i+1)) (f i) ≠ .gt) :
    ∃ n, ∀ j, n ≤ j → f j = f n := by
  have K (i : Nat) : chainOk [f i] := by
    refine ⟨?_,f i,Nat.le_refl _,trivial⟩
    intro p b r t e _
    have H := congrArg List.length e
    simp only [List.length_cons,List.length_append,List.length_nil] at H
    omega
  have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
  obtain ⟨n,S⟩ := stabilizes (fun i => [f i]) K
    (by intro i; simpa only [List.compare_cons_cons,Std.compare_self,E] using h i)
  exact ⟨n,fun j l => (List.cons.inj (S j l)).1⟩

theorem firstStable (f : Nat → First) (h : ∀ i, lt (f (i+1)).word (f i).word) :
    ∃ n, ∀ i, n ≤ i → (f i).head = (f n).head ∧ lt (f (i+1)).t (f i).t := by
  have H (i : Nat) := h i
  simp only [lt,First.word,First.head] at H
  have G (i : Nat) := (split _ _ _ _ _ _ _ _ _ _ (f (i+1)).boundary (f i).boundary).symm.trans (H i)
  obtain ⟨p,D⟩ := natStable (fun i => (f i).d) (by
    intro i e
    have := G i
    rw [e] at this; contradiction)
  obtain ⟨q,M⟩ := natStable (fun j => (f (p+j)).m) (by
    intro j e
    have U := G (p+j)
    rw [D _ (by omega),D (p+j) (by omega),Std.compare_self,Ordering.eq_then,Nat.add_assoc p j 1,e] at U
    contradiction)
  have B (i : Nat) (l : p+q ≤ i) : (f i).m = (f (p+q)).m := by
    have T := M (i-p) (by omega)
    rwa [show p+(i-p) = i by omega] at T
  let c := fun j => (f j).a :: (f j).xs
  have R (i : Nat) (l : p+q ≤ i) :
      (compare (c (i+1)) (c i)).then (compare (flat (f (i+1)).t) (flat (f i).t)) = .lt := by
    have U := G i
    rw [D (i+1) (by omega),D i (by omega),B (i+1) (by omega),B i l,
      Std.compare_self,Std.compare_self,Ordering.eq_then,Ordering.eq_then] at U
    exact U
  obtain ⟨r,C⟩ := stabilizes (fun j => c (p+q+j)) (fun j => (f _).colours)
    (by intro i e; have U := R (p+q+i) (by omega); rw [Nat.add_assoc (p+q) i 1,e] at U; contradiction)
  have V (i : Nat) (l : p+q+r ≤ i) : c i = c (p+q+r) := by
    have T := C (i-(p+q)) (by omega)
    rwa [show p+q+(i-(p+q)) = i by omega] at T
  refine ⟨p+q+r,?_⟩
  intro i l
  constructor
  · change build _ _ (c i) = build _ _ (c (p+q+r))
    rw [D i (by omega),D (p+q+r) (by omega),B i (by omega),B (p+q+r) (by omega),V i l]
  · have U := R i (by omega)
    rw [V (i+1) (by omega),V i l,Std.compare_self,Ordering.eq_then] at U
    exact U

-- Blocks are nonempty and maximal even at the boundary
-- between the common prefix and the varying remainder.
def follows : List Word → Word → Prop
  | [],t => covered t
  | x::xs,t => ∃ r : First, r.head = x ∧ r.t = xs.flatten ++ t ∧ follows xs t

theorem finitePrefix (f : Nat → Word) (ok : ∀ i, covered (f i))
    (desc : ∀ i, lt (f (i+1)) (f i)) (k : Nat) :
    ∃ (n : Nat) (p : List Word) (t : Nat → Word), p.length = k ∧
      ∀ i, f (n+i) = p.flatten ++ t i ∧ follows p (t i) ∧ lt (t (i+1)) (t i) := by
  induction k generalizing f with
  | zero => exact ⟨0,[],f,rfl,fun i => ⟨by simp,ok i,desc i⟩⟩
  | succ k ih =>
    have H (i : Nat) : ∃ r : First, r.word = f i := by
      apply firstExists (ok i)
      intro e
      have L := desc i
      unfold lt at L
      rw [e] at L
      generalize flat (f (i+1)) = z at L
      cases z <;> contradiction
    let r := fun i => Classical.choose (H i)
    have E (i : Nat) : (r i).word = f i := Classical.choose_spec (H i)
    obtain ⟨n,S⟩ := firstStable r (by intro i; rw [E,E]; exact desc i)
    obtain ⟨m,p,t,len,T⟩ := ih (fun i => (r (n+i)).t) (fun _ => First.tail _)
      (fun i => (S (n+i) (by omega)).2)
    refine ⟨n+m,(r n).head :: p,t,by simp [len],?_⟩
    intro i
    obtain ⟨eq,h,l⟩ := T i
    have B := (S (n+(m+i)) (by omega)).1
    refine ⟨?_,⟨r (n+(m+i)),B,eq,h⟩,l⟩
    rw [Nat.add_assoc n m i,← E,First.word,B,eq,List.flatten_cons,List.append_assoc]

theorem stabilization (f : Nat → Point)
    (desc : ∀ i, compare (f (i+1)).value (f i).value = .lt) (k : Nat) :
    ∃ (n : Nat) (p : List Word) (t : Nat → Word), p.length = k ∧
      ∀ i, cells (f (n+i)).word (f (n+i)).pos = p.flatten ++ t i ∧
        follows p (t i) ∧ lt (t (i+1)) (t i) := by
  apply finitePrefix (fun i => cells (f i).word (f i).pos) _ _ k
  · intro i
    have Q := subPrefix (f i).word (f i).pos
    exact ⟨_,certifyAt (f i).ok _ _ _ Q
      (counted _ (boundPrefix (f i).ok _ _ Q) _ (Nat.le_refl _))⟩
  · intro i
    have H := desc i
    rw [Point.value,Point.value,flatRead,flatRead] at H
    exact H
#print axioms stabilization
end BM4Tie.Climb


namespace BM4Tie.Side
open BM4CutWitness BM4Names BM4Scan BM4Rise BM4Tie.Climb BM4Tie.Forks
variable {w z : Word} {mode : Bool} {v i d m k : Nat} {f cs rs : Forest}

def cost (w : Word) (free : Option Nat) : Forest → Nat
  | .nil => 0
  | .node i cs rs =>
    max (cost w (some (level w i+1)) cs + if free = some (level w i) then 0 else 1)
      (cost w none rs)

def serial (w : Word) := pre (level w) (colour w)
def root (w : Word) (i : Nat) (cs : Forest) :=
  flat (serial w 0 (.node i cs .nil))

def row (w : Word) : Forest → Row
  | .nil => []
  | .node i cs rs => root w i cs :: row w rs

-- Exact comparison of a forest with a continuation at a lower depth.
theorem forestSign (w z : Word) (f g : Forest) (d : Nat) (s t : Word)
    (l : ends d s) (r : ends d t) :
    compare (flat (serial w d f ++ s)) (flat (serial z d g ++ t)) =
      (compare (row w f) (row z g)).then (compare (flat s) (flat t)) := by
  induction f generalizing g d s t with
  | nil =>
    cases g with
    | nil => simp [serial,pre,row]
    | node j a b =>
      cases s with
      | nil => rfl
      | cons x s =>
        obtain ⟨e,h,c⟩ := x
        have L : e < d := l _ _ rfl
        simp [serial,pre,flat,List.compare_cons_cons,Nat.compare_eq_lt.mpr L,row]
  | node i cs rs hc hr =>
    cases g with
    | nil =>
      cases t with
      | nil => rfl
      | cons y t =>
        obtain ⟨e,h,c⟩ := y
        have L : e < d := r _ _ rfl
        simp [serial,pre,flat,List.compare_cons_cons,Nat.compare_eq_gt.mpr L,row]
    | node j a b =>
      have F := hc a (d+1) _ _ (afterChildren (level w) (colour w) d rs s l) (afterChildren (level z) (colour z) d b t r)
      have R := hr b d s t l r
      have Q := hc a 1 [] [] (by intro x xs h; contradiction) (by intro x xs h; contradiction)
      have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
      simp only [List.append_nil,Std.compare_self,E,serial] at Q
      unfold serial at F R ⊢
      rw [pre,pre,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc,
        flat,flat,List.compare_cons_cons,F,R,row,row,List.compare_cons_cons]
      simp only [root,serial,pre,List.append_nil,flat,List.compare_cons_cons,Q,
        Std.compare_self,Ordering.eq_then,Ordering.then_assoc]

def near (w : Word) (i : Nat) :=
  (List.range i).reverse.find? (fun j => decide (depth w j ≤ depth w i))

theorem deeper (n d : Nat) (f : Forest) (h : numbered (depth w) n d f) :
    ∀ j ∈ List.range' n (size f), d ≤ depth w j := by
  induction f generalizing n d with
  | nil => simp [size]
  | node i cs rs hc hr =>
    obtain ⟨rfl,D,C,R⟩ := h
    rw [size,show 1+size cs+size rs = size cs+size rs+1 by omega,
      List.range'_succ,← List.range'_append_1]
    intro j hj
    rcases List.mem_cons.mp hj with rfl|a
    · exact Nat.le_of_eq D.symm
    rcases List.mem_append.mp a with c|r
    · exact Nat.le_of_succ_le (hc _ _ C _ c)
    · exact hr _ _ R _ r

theorem previous (h : numbered (depth w) (i+1) (depth w i+1) cs)
    (e : depth w (i+1+size cs) = depth w i) : near w (i+1+size cs) = some i := by
  unfold near
  rw [e,List.range_eq_range',← List.range'_append_1 (s:=0) (m:=i+1) (n:=size cs),
    List.reverse_append,List.find?_append]
  have H : ((List.range' (0+(i+1)) (size cs)).reverse.find?
      (fun j => decide (depth w j ≤ depth w i))) = none := by
    apply List.find?_eq_none.mpr
    intro j hj
    have := deeper _ _ _ h j (by simpa using hj)
    simp; omega
  rw [H,← List.range_eq_range',List.range_succ,List.reverse_append]
  simp

structure Fits (w : Word) (n d : Nat) (f : Forest) : Prop where
  shape : numbered (depth w) n d f
  fits : n+size f ≤ w.length
  last : n+size f < w.length → depth w (n+size f) < d

theorem children (h : Complete w i cs) : Fits w (i+1) (depth w i+1) cs :=
  ⟨h.shape,h.fits,fun p => Nat.lt_succ_of_le (h.last p)⟩

theorem parts {n : Nat} (h : Fits w n d (.node i cs rs)) :
    i = n ∧ depth w i = d ∧ Complete w i cs ∧ Fits w (i+1+size cs) d rs := by
  obtain ⟨⟨rfl,D,C,R⟩,F,L⟩ := h
  rw [size,← Nat.add_assoc,← Nat.add_assoc] at F L
  refine ⟨rfl,D,⟨by rw [D]; exact C,by omega,?_⟩,R,F,L⟩
  intro l
  cases rs with
  | nil =>
    simp only [size,Nat.add_zero] at L
    have := L l
    omega
  | node j a b =>
    obtain ⟨rfl,E,_,_⟩ := R
    omega

theorem adjacent {a b : Forest} {j : Nat} (g : accepted w mode = true)
    (I : Complete w i cs) (R : Fits w (i+1+size cs) (depth w i) (.node j a b)) :
    compare (root w i cs) (root w j a) ≠ .lt := by
  obtain ⟨rfl,D,J,_⟩ := parts R
  have H := J.fits
  have T := List.all_eq_true.mp g _ (List.mem_range.mpr
    (show i+1+size cs < w.length by omega))
  unfold checkAt at T
  simp only [Bool.and_eq_true] at T
  have L := T.1.1.2
  have E := previous I.shape D
  unfold near at E
  rw [E] at L
  simp [D] at L
  intro k
  apply L
  rw [originalRead (_,a) J,originalRead (_,cs) I,Std.OrientedOrd.eq_swap]
  exact congrArg Ordering.swap k

theorem transKey {p q t : Key} (h : compare p q = .lt) (k : compare t q ≠ .lt) :
    compare p t = .lt := by
  have a : (compare q t).isLE := by
    rw [Std.OrientedOrd.eq_swap (a:=q)]
    cases e : compare t q <;> simp_all
  have b := Std.TransOrd.isLE_trans (Ordering.isLE_of_eq_lt h) a
  rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp b with c|c
  · exact c
  · obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp c
    contradiction

def sorted (xs : Row) := xs.Pairwise (fun i j => compare i j ≠ .lt)

theorem orderRow {n : Nat} (g : accepted w mode = true) (h : Fits w n d f) :
    sorted (row w f) := by
  induction f generalizing n with
  | nil => exact .nil
  | node i cs rs _ ih =>
    obtain ⟨_,rfl,I,R⟩ := parts h
    have T := ih R
    apply List.pairwise_cons.mpr
    refine ⟨?_,T⟩
    cases rs with
    | nil => simp [row]
    | node j a b =>
      have B := adjacent g I R
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact B
      exact fun l => B (transKey l ((List.pairwise_cons.mp T).1 z hz))


def suffix (w : Word) (d : Nat) : List Forest → Word
  | [] => []
  | f::fs => suffix w (d+1) fs ++ serial w (d+1) f

def stack (w : Word) (fs : List Forest) := (fs.map (row w)).reverse

theorem appendSign (xs ys a b : List Row) (e : xs.length = ys.length) :
    compare (xs++a) (ys++b) = (compare xs ys).then (compare a b) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      rw [List.cons_append,List.cons_append,List.compare_cons_cons,
        List.compare_cons_cons,ih ys e,Ordering.then_assoc]

theorem suffixSign (w z : Word) (d : Nat) (fs gs : List Forest) (s t : Word)
    (len : fs.length = gs.length) (h : ends (d+1) s) (k : ends (d+1) t) :
    compare (flat (suffix w d fs ++ s)) (flat (suffix z d gs ++ t)) =
      (compare (stack w fs) (stack z gs)).then (compare (flat s) (flat t)) := by
  induction fs generalizing d gs s t with
  | nil => cases gs <;> first | rfl | simp at len
  | cons f fs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [suffix,suffix,List.append_assoc,List.append_assoc,ih _ gs (serial w (d+1) f ++ s) (serial z (d+1) g ++ t) len
        (afterChildren (level w) (colour w) _ f _ h) (afterChildren (level z) (colour z) _ g _ k),forestSign w z f g _ s t h k]
      have E (o : Ordering) : o.then .eq = o := by cases o <;> rfl
      simp only [stack,List.map_cons,List.reverse_cons]
      rw [appendSign _ _ _ _ (by simpa using len),List.compare_cons_cons,
        Std.compare_self,E,Ordering.then_assoc]

structure Spine (w : Word) (i : Nat) (cs : Forest) (k : Nat) where
  a : Nat
  xs : List Nat
  fs : List Forest
  len : fs.length = xs.length+1
  code : ∀ d, serial w d (.node i cs .nil) =
    build d (level w i) (a::xs) ++ suffix w d fs
  boundary : ∀ d, stop (d+1+xs.length) (level w i+1+xs.length) (suffix w d fs)
  sides : ∀ f ∈ fs, (∃ n h, Fits w n h f) ∧ cost w none f ≤ k

theorem cellsEq (I : Complete w i cs) : cells w i = serial w 0 (.node i cs .nil) := by
  rw [cells,interval w _ _ I,List.map_cons,preCells w _ _ 1 _ I.shape]
  simp [serial,BM4Names.rel,pre]

theorem guard (g : accepted w mode = true) (I : Complete w i cs) (s : Spine w i cs k) :
    Unary.chainOk (s.a::s.xs) := by
  have P := subPrefix w i
  rw [cellsEq I,s.code,liftBuild] at P
  exact good (v:=i) (d:=depth w i+0) (m:=level w i) g ((List.prefix_append _ _).trans P)

theorem one (I : Complete w i cs) (B : cost w none cs ≤ k)
    (E : ∀ d, stop (d+1) (level w i+1) (serial w (d+1) cs)) :
    Nonempty (Spine w i cs k) := by
  refine ⟨⟨colour w i,[],[cs],rfl,?_,?_,?_⟩⟩
  · intro d
    simp [serial,pre,Climb.build,suffix]
  · exact E
  · intro f h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨⟨_,_,children I⟩,B⟩

theorem spine (g : accepted w mode = true) (I : Complete w i cs)
    (B : cost w (some (level w i+1)) cs ≤ k) : Nonempty (Spine w i cs k) := by
  induction cs generalizing i with
  | nil => exact one I B (fun _ => trivial)
  | node j a b ih _ =>
    obtain ⟨_,_,J,R⟩ := parts (children I)
    by_cases H : level w i+1 = level w j
    · simp [cost,H,Nat.max_le] at B
      obtain ⟨s⟩ := ih J B.1
      refine ⟨⟨colour w i,s.a::s.xs,b::s.fs,by simp [s.len],?_,?_,?_⟩⟩
      · intro d
        have T := s.code (d+1)
        simp only [serial,pre,List.append_nil] at T
        rw [serial,pre,pre,pre,List.append_nil,Climb.build,List.cons_append,H,suffix,
          ← List.append_assoc,← T,List.cons_append]
        rfl
      · intro d
        have S := s.boundary (d+1)
        rw [suffix,List.length_cons,H,show d+1+(s.xs.length+1) = d+1+1+s.xs.length by omega,
          show level w j+(s.xs.length+1) = level w j+1+s.xs.length by omega]
        cases e : suffix w (d+1) s.fs with
        | cons x xs => rw [e] at S; exact S
        | nil =>
          cases b with
          | nil => trivial
          | node => exact Or.inl (by omega)
      · intro f h
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨⟨_,_,R⟩,B.2⟩
        · exact s.sides f h
    · have P := subPrefix w i
      rw [cellsEq I] at P
      have L := (boundPrefix g _ _ P).1
      apply one I
      · simpa [cost,H] using B
      · intro d
        exact Or.inr ⟨rfl,by omega⟩


def below {α : Type} [Ord α] (P : α → Prop) (x y : α) := P x ∧ compare x y = .lt
def accessible {α : Type} [Ord α] (P : α → Prop) := ∀ x, P x → Acc (below P) x

-- Each fibre has its own secondary order.
theorem lexAcc {α β : Type} [Ord α] [Ord β] [Std.LawfulEqOrd β]
    (P : α → Prop) (Q : β → Prop) (F : α → β → Prop)
    (outer : accessible Q)
    (cover : ∀ x, P x → ∃ b, Q b ∧ F x b)
    (mono : ∀ x y b c, P x → P y → F x b → F y c →
      compare x y = .lt → compare b c ≠ .gt)
    (inner : ∀ b, accessible (fun x => P x ∧ F x b)) : accessible P := by
  intro x hx
  obtain ⟨b,hb,h⟩ := cover x hx
  have a := outer b hb
  induction a generalizing x with
  | intro b _ ih =>
    have u := inner b x ⟨hx,h⟩
    induction u with
    | intro x _ tail =>
      constructor
      rintro y ⟨hy,l⟩
      obtain ⟨c,hc,k⟩ := cover y hy
      cases e : compare c b with
      | gt => exact False.elim (mono y x c b hy hx k h l e)
      | lt => exact ih c ⟨hc,e⟩ y hy hc k
      | eq =>
        obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp e
        exact tail y ⟨⟨hy,k⟩,l⟩ hy k

theorem transfer {α β : Type} [Ord α] [Ord β] [Std.LawfulEqOrd β]
    (P : α → Prop) (Q : β → Prop) (F : α → β → Prop)
    (outer : accessible Q)
    (cover : ∀ x, P x → ∃ b, Q b ∧ F x b)
    (strict : ∀ x y b c, P x → P y → F x b → F y c →
      compare x y = .lt → compare b c = .lt) : accessible P := by
  apply lexAcc P Q F outer cover
  · intro x y b c hx hy h k l
    rw [strict x y b c hx hy h k l]
    decide
  · rintro b x ⟨hx,h⟩
    constructor
    rintro y ⟨⟨hy,k⟩,l⟩
    have := strict y x b b hy hx k h l
    rw [Std.compare_self] at this
    contradiction

def legalRow (P : Key → Prop) (xs : Row) := sorted xs ∧ ∀ x ∈ xs, P x

theorem nilAcc (P : Key → Prop) : Acc (below (legalRow P)) [] := by
  constructor
  rintro (_|_) ⟨_,l⟩ <;> contradiction

theorem consAcc (P : Key → Prop) (x : Key) (a : Acc (below P) x) :
    ∀ xs, Acc (below (legalRow P)) xs → Acc (below (legalRow P)) (x::xs) := by
  induction a with
  | intro x _ outer =>
    have lower (ys : Row) (h : ∀ y ∈ ys, below P y x) : Acc (below (legalRow P)) ys := by
      induction ys with
      | nil => exact nilAcc P
      | cons y ys ih =>
        exact outer y (h y List.mem_cons_self) ys
          (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
    intro xs ht
    induction ht with
    | intro xs _ inner =>
      constructor
      rintro ys ⟨⟨ord,kids⟩,lt⟩
      cases ys with
      | nil => exact nilAcc P
      | cons y ys =>
        rw [List.compare_cons_cons] at lt
        have D := List.pairwise_cons.mp ord
        cases e : compare y x with
        | gt => rw [e] at lt; contradiction
        | eq =>
          obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp e
          rw [e,Ordering.eq_then] at lt
          exact inner ys ⟨⟨D.2,fun z hz => kids z (List.mem_cons_of_mem _ hz)⟩,lt⟩
        | lt =>
          apply lower
          intro z hz
          refine ⟨kids z hz,?_⟩
          rcases List.mem_cons.mp hz with rfl|hz
          · exact e
          · apply Classical.byContradiction; intro k
            exact D.1 z hz (transKey e k)

theorem rows (P : Key → Prop) (a : accessible P) : accessible (legalRow P) := by
  intro xs h
  induction xs with
  | nil => exact nilAcc P
  | cons x xs ih =>
    exact consAcc P x (a x (h.2 _ List.mem_cons_self)) xs
      (ih ⟨(List.pairwise_cons.mp h.1).2,fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩)

def tuple (P : Row → Prop) (n : Nat) (xs : List Row) :=
  xs.length = n ∧ ∀ x ∈ xs, P x

theorem tuples (P : Row → Prop) (a : accessible P) (n : Nat) :
    accessible (tuple P n) := by
  induction n with
  | zero =>
    rintro x ⟨hx,_⟩
    constructor
    rintro y ⟨⟨hy,_⟩,l⟩
    simp [List.length_eq_zero_iff.mp hx,List.length_eq_zero_iff.mp hy] at l
  | succ n ih =>
    apply lexAcc _ P (fun xs b => ∃ t, xs = b::t) a
    · rintro (_|⟨b,t⟩) ⟨h,k⟩
      · contradiction
      exact ⟨b,k b List.mem_cons_self,t,rfl⟩
    · rintro _ _ b c _ _ ⟨s,rfl⟩ ⟨t,rfl⟩ l e
      rw [List.compare_cons_cons,e] at l
      contradiction
    · intro b
      apply transfer _ _ (fun x t => x = b::t) ih
      · rintro x ⟨⟨h,k⟩,s,rfl⟩
        exact ⟨s,⟨by simpa using h,fun y hy => k y (List.mem_cons_of_mem _ hy)⟩,rfl⟩
      · rintro _ _ s t _ _ rfl rfl l
        simpa [List.compare_cons_cons] using l


def valid (k : Nat) (x : Key) := ∃ w mode i cs,
  accepted w mode = true ∧ Complete w i cs ∧
  cost w (some (level w i+1)) cs ≤ k ∧ x = root w i cs

def lower (k : Nat) (x : Key) := ∃ n, k = n+1 ∧ valid n x

theorem rowBelow {n : Nat} (g : accepted w mode = true) (h : Fits w n d f)
    (b : cost w none f ≤ k) : ∀ x ∈ row w f, lower k x := by
  induction f generalizing n with
  | nil => simp [row]
  | node i cs rs _ ih =>
    obtain ⟨_,_,I,R⟩ := parts h
    simp [cost,Nat.max_le] at b
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨k-1,by omega,w,mode,i,cs,g,I,by omega,rfl⟩
    · exact ih R b.2 x hx

def rep (x : Key) (m : Nat) (u : List Nat) (r : List Row) :=
  ∃ w i cs k, ∃ (s : Spine w i cs k),
    x = root w i cs ∧ m = level w i ∧ u = s.a::s.xs ∧ r = stack w s.fs

theorem cover {x : Key} (h : valid k x) :
    ∃ m u r, rep x m u r ∧ Unary.chainOk u ∧ tuple (legalRow (lower k)) u.length r := by
  obtain ⟨w,mode,i,cs,g,I,B,rfl⟩ := h
  obtain ⟨s⟩ := spine g I B
  refine ⟨_,_,_,⟨w,i,cs,k,s,rfl,rfl,rfl,rfl⟩,guard g I s,by simp [stack,s.len],?_⟩
  intro r hr
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
  obtain ⟨⟨_,_,H⟩,C⟩ := s.sides f hf
  exact ⟨orderRow g H,rowBelow g H C⟩

theorem sign {x y : Key} {n : Nat} {u v : List Nat} {r t : List Row}
    (h : rep x m u r) (l : rep y n v t) :
    compare x y = (compare m n).then ((compare u v).then (compare r t)) := by
  obtain ⟨w,i,cs,k,s,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨z,j,a,b,q,rfl,rfl,rfl,rfl⟩ := l
  rw [root,root,s.code,q.code,Climb.split _ _ _ _ _ _ _ _ _ _ (s.boundary 0) (q.boundary 0),
    Std.compare_self,Ordering.eq_then]
  cases e : compare (s.a::s.xs) (q.a::q.xs) with
  | lt | gt => rfl
  | eq =>
    have L := congrArg List.length (Std.LawfulEqOrd.compare_eq_iff_eq.mp e)
    have E := suffixSign w z 0 s.fs q.fs [] [] (by rw [s.len,q.len]; exact L)
      (by intro c cs h; contradiction) (by intro c cs h; contradiction)
    have T (o : Ordering) : o.then .eq = o := by cases o <;> rfl
    simp only [List.append_nil,Std.compare_self,T] at E
    rw [E]

theorem unique {x : Key} {n : Nat} {u v : List Nat} {r t : List Row}
    (h : rep x m u r) (l : rep x n v t) : m = n ∧ u = v := by
  have E := sign h l
  rw [Std.compare_self] at E
  cases a : compare m n <;> rw [a] at E <;> try contradiction
  refine ⟨Std.LawfulEqOrd.compare_eq_iff_eq.mp a,?_⟩
  cases b : compare u v <;> rw [b] at E <;> try contradiction
  exact Std.LawfulEqOrd.compare_eq_iff_eq.mp b

theorem layer (a : accessible (lower k)) : accessible (valid k) := by
  apply lexAcc _ (fun _ : Nat => True) (fun x m => ∃ u r, rep x m u r)
  · intro n _
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor
      rintro m ⟨_,l⟩
      exact ih m (Nat.compare_eq_lt.mp l)
  · intro x h
    obtain ⟨m,u,r,H,_⟩ := cover h
    exact ⟨m,trivial,u,r,H⟩
  · rintro x y m n _ _ ⟨_,_,H⟩ ⟨_,_,L⟩ l e
    rw [sign H L,e] at l
    contradiction
  intro m
  apply lexAcc _ Unary.chainOk (fun x u => ∃ r, rep x m u r) (fun _ h => Unary.chainAcc h)
  · rintro x ⟨h,u,r,H⟩
    obtain ⟨n,v,t,L,G,_⟩ := cover h
    obtain ⟨rfl,_⟩ := unique H L
    exact ⟨v,G,t,L⟩
  · rintro x y u v _ _ ⟨_,H⟩ ⟨_,L⟩ l e
    rw [sign H L,Std.compare_self,e] at l
    contradiction
  intro u
  apply transfer _ _ (fun x r => rep x m u r) (tuples _ (rows _ a) u.length)
  · rintro x ⟨⟨h,_⟩,r,H⟩
    obtain ⟨n,v,t,L,_,T⟩ := cover h
    obtain ⟨rfl,rfl⟩ := unique H L
    exact ⟨t,T,L⟩
  · intro x y r t _ _ H L l
    rwa [sign H L,Std.compare_self,Std.compare_self,Ordering.eq_then,Ordering.eq_then] at l

theorem validAcc (k : Nat) : accessible (valid k) := by
  induction k with
  | zero =>
    apply layer
    rintro x ⟨n,e,_⟩
    contradiction
  | succ k ih =>
    apply layer
    have e : lower (k+1) = valid k := by funext x; simp [lower]
    rwa [e]


def budget (x : Point) := cost x.word (some (level x.word x.pos+1))
  (BM4Rise.children x.word x.pos)

theorem pointValid (x : Point) (h : budget x ≤ k) : valid k x.value :=
  ⟨x.word,x.mode,x.pos,_,x.ok,complete x.ok _ x.inside,h,
    originalRead (x.pos,_) (complete x.ok _ x.inside)⟩

abbrev Limited (k : Nat) := {x : Point // budget x ≤ k}

theorem native (k : Nat) : WellFounded (fun x y : Limited k =>
    compare x.val.value y.val.value = .lt) := by
  constructor
  intro x
  have H := validAcc k _ (pointValid x.val x.property)
  generalize e : x.val.value = u at H
  induction H generalizing x with
  | intro u _ ih =>
    constructor
    intro y l
    exact ih _ ⟨pointValid y.val y.property,by rwa [← e]⟩ y rfl

theorem escapePaths (f : Nat → Point)
    (desc : ∀ i, compare (f (i+1)).value (f i).value = .lt) (k : Nat) :
    ∃ n, ∀ j, n ≤ j → k < budget (f j) := by
  have far (i j : Nat) (l : i < j) : compare (f j).value (f i).value = .lt := by
    induction l with
    | refl => exact desc i
    | @step j _ ih => exact Std.TransCmp.lt_trans (desc j) ih
  apply Classical.byContradiction
  intro bad
  have next (n : Nat) : ∃ j, n ≤ j ∧ budget (f j) ≤ k := by
    apply Classical.byContradiction
    intro no
    apply bad
    exact ⟨n,fun j l => Nat.lt_of_not_ge (fun h => no ⟨j,l,h⟩)⟩
  have H (x : Limited k) : ∀ i (h : budget (f i) ≤ k), x ≠ ⟨f i,h⟩ := by
    induction x using (native k).induction with
    | h x ih =>
      rintro i h rfl
      obtain ⟨j,L,g⟩ := next (i+1)
      exact ih ⟨f j,g⟩ (far i j L) j g rfl
  obtain ⟨i,_,h⟩ := next 0
  exact H _ i h rfl

#print axioms native
#print axioms escapePaths

def fan (n : Nat) : Word := (0,0,0)::(1,1,1)::List.replicate n (2,2,1)

theorem fanCheck :
    accepted (fan 7) true = true ∧ count (cells (fan 7) 1) = 7 ∧
    cost (fan 7) (some 2) (BM4Rise.children (fan 7) 1) = 1 := by decide +kernel
end BM4Tie.Side

/- The retained-order argument of §3. Contexts represent well-orders.
A term carries its own context. The strict comparison includes end
extension from the larger term's context to the smaller term's.
Only the comparison inside one context is used to define bad witnesses. -/
namespace XiForward

structure Tables where
  Context : Type
  Term : Type
  Symbol : Type
  atOrder : Term → Context
  extendsTo : Context → Context → Prop
  appendOrder : Context → Context → Context
  move : Context → Term → Term
  lt : Term → Term → Prop
  height : Term → Nat
  uses : Term → Symbol → Prop
  evaluates : Context → Context → Symbol → Term → Prop

namespace Tables
variable (D : Tables)

def same (x y : D.Term) := D.atOrder x = D.atOrder y ∧ D.lt x y

-- A witness keeps one extension fixed after the first step.
def bad (x : D.Term) := ∃ y, D.lt y x ∧ ¬ Acc D.same y

def placement (y x : D.Term) := ∃ Z B s,
  D.extendsTo (D.atOrder x) Z ∧ D.uses (D.move Z x) s ∧ D.evaluates Z B s y

def ready (x : D.Term) := ∀ y, D.placement y x → ¬ D.bad y

structure Laws : Prop where
  later : ∀ {x y}, D.lt y x → D.extendsTo (D.atOrder x) (D.atOrder y)
  trans : ∀ {x y z}, D.lt z y → D.lt y x → D.lt z x
  limitOrder : ∀ X : Nat → D.Context, (∀ n, D.extendsTo (X n) (X (n+1))) →
    ∃ Z, ∀ n, D.extendsTo (X n) Z
  moveTo : ∀ {x Z}, D.extendsTo (D.atOrder x) Z → D.atOrder (D.move Z x) = Z
  moveLt : ∀ {x y Z}, D.lt y x → D.extendsTo (D.atOrder x) Z →
    D.extendsTo (D.atOrder y) Z → D.lt (D.move Z y) (D.move Z x)
  evalAt : ∀ {Z B s y}, D.evaluates Z B s y → D.atOrder y = D.appendOrder Z B
  guard : ∀ {y x}, D.placement y x → D.lt y x
  smaller : ∀ {y x}, D.placement y x → D.height y < D.height x

def input (Z B : D.Context) (S : D.Symbol → Prop) (x : D.Term) :=
  ∃ s, S s ∧ D.evaluates Z B s x

def output (Z : D.Context) (S : D.Symbol → Prop) (x : D.Term) :=
  D.atOrder x = Z ∧ ∀ s, D.uses x s → S s

def within (P : D.Term → Prop) (x y : Subtype P) := D.lt x.val y.val

-- Preservation on restrictions of the symbol table. The output
-- includes the initial summand of labels (empty generator support).
def preserves := ∀ Z S, (∀ B, WellFounded (D.within (D.input Z B S))) →
  WellFounded (D.within (D.output Z S))

theorem goodAcc {x : D.Term} (h : ¬ D.bad x) : Acc D.same x := by
  constructor
  intro y l
  exact Classical.byContradiction fun n => h ⟨y,l.2,n⟩

theorem goodReady (L : D.Laws) {x : D.Term} (h : ¬ D.bad x) : D.ready x := by
  rintro y p ⟨z,l,n⟩
  exact h ⟨z,L.trans l (L.guard p),n⟩

theorem restrictAcc (P : D.Term → Prop) (Z : D.Context)
    (fixed : ∀ x, P x → D.atOrder x = Z) (x : D.Term)
    (h : Acc D.same x) (p : P x) : Acc (D.within P) ⟨x,p⟩ := by
  induction h with
  | intro x _ ih =>
    constructor
    rintro ⟨y,q⟩ l
    exact ih y ⟨(fixed y q).trans (fixed x p).symm,l⟩ q

-- The generator consists of just the transported supports in this run.
def collected (f : Nat → D.Term) (Z : D.Context) (s : D.Symbol) :=
  ∃ n, D.uses (D.move Z (f n)) s

theorem commonInput (L : D.Laws) (f : Nat → D.Term) (r : ∀ n, D.ready (f n))
    (Z : D.Context) (h : ∀ n, D.extendsTo (D.atOrder (f n)) Z) (B : D.Context) :
    WellFounded (D.within (D.input Z B (D.collected f Z))) := by
  have fixed : ∀ x, D.input Z B (D.collected f Z) x → D.atOrder x = D.appendOrder Z B := by
    rintro x ⟨s,_,e⟩
    exact L.evalAt e
  constructor
  rintro ⟨x,p⟩
  apply D.restrictAcc _ _ fixed x _ p
  obtain ⟨s,⟨n,u⟩,e⟩ := p
  exact D.goodAcc (r n x ⟨Z,B,s,h n,u,e⟩)

theorem noReadyRun (L : D.Laws) (P : D.preserves) (f : Nat → D.Term)
    (r : ∀ n, D.ready (f n)) (desc : ∀ n, D.lt (f (n+1)) (f n)) : False := by
  obtain ⟨Z,h⟩ := L.limitOrder (fun n => D.atOrder (f n)) (fun n => L.later (desc n))
  let g : Nat → Subtype (D.output Z (D.collected f Z)) :=
    fun n => ⟨D.move Z (f n),L.moveTo (h n),fun _ u => ⟨n,u⟩⟩
  have wf := P Z _ (D.commonInput L f r Z h)
  have impossible (y) : ∀ n, y ≠ g n := by
    induction y using wf.induction with
    | h y ih =>
      rintro n rfl
      exact ih (g (n+1)) (L.moveLt (desc n) (h n) (h (n+1))) _ rfl
  exact impossible _ 0 rfl

theorem badChild {x : D.Term} (h : D.bad x) : ∃ y, D.lt y x ∧ D.bad y := by
  obtain ⟨y,l,n⟩ := h
  exact ⟨y,l,fromInaccessible n⟩
where
  fromInaccessible {y : D.Term} (n : ¬ Acc D.same y) : D.bad y :=
    Classical.byContradiction fun g => n (D.goodAcc g)

-- Skip only insecure placements. This recursive call uses expression
-- height, even though taking a step of the old descent need not lower it.
theorem firstReady (L : D.Laws) (x : D.Term) (h : D.bad x) :
    ∃ y, D.bad y ∧ D.ready y ∧ (y = x ∨ D.lt y x) := by
  by_cases r : D.ready x
  · exact ⟨x,h,r,.inl rfl⟩
  have E : ∃ z, D.placement z x ∧ D.bad z := by
    apply Classical.byContradiction
    exact fun no => r fun z p b => no ⟨z,p,b⟩
  obtain ⟨z,p,b⟩ := E
  obtain ⟨y,k,a,e⟩ := firstReady L z b
  refine ⟨y,k,a,.inr ?_⟩
  rcases e with rfl|e
  · exact L.guard p
  · exact L.trans e (L.guard p)
termination_by D.height x
decreasing_by exact L.smaller p

theorem noBad (L : D.Laws) (P : D.preserves) (x : D.Term) : ¬ D.bad x := by
  intro b
  let R := {y : D.Term // D.bad y ∧ D.ready y}
  have next (y : R) : ∃ z : R, D.lt z.val y.val := by
    obtain ⟨v,l,h⟩ := D.badChild y.property.1
    obtain ⟨z,k,a,e⟩ := D.firstReady L v h
    refine ⟨⟨z,k,a⟩,?_⟩
    rcases e with rfl|e
    · exact l
    · exact L.trans e l
  obtain ⟨y,k,a,_⟩ := D.firstReady L x b
  let run : Nat → R := Nat.rec ⟨y,k,a⟩ (fun _ z => Classical.choose (next z))
  exact D.noReadyRun L P (fun n => (run n).val) (fun n => (run n).property.2)
    (fun n => Classical.choose_spec (next (run n)))

theorem componentEquation (L : D.Laws) (P : D.preserves) (x : D.Term) :
    ¬ D.bad x ↔ D.ready x :=
  ⟨D.goodReady L,fun _ => D.noBad L P x⟩

theorem forward (L : D.Laws) (P : D.preserves) : WellFounded D.same :=
  ⟨fun x => D.goodAcc (D.noBad L P x)⟩

#print axioms forward


-- Match the accessibility formulation to the paper's witnesses.
theorem badIff (x : D.Term) : D.bad x ↔ ∃ f : Nat → D.Term,
    D.lt (f 0) x ∧ ∀ n, D.same (f (n+1)) (f n) := by
  constructor
  · rintro ⟨y,l,h⟩
    let A := {z : D.Term // ¬ Acc D.same z}
    have step (z : A) : ∃ t : A, D.same t.val z.val := by
      apply Classical.byContradiction
      intro no
      apply z.property
      constructor
      intro t e
      exact Classical.byContradiction fun ht => no ⟨⟨t,ht⟩,e⟩
    let f : Nat → A := Nat.rec ⟨y,h⟩ (fun _ z => Classical.choose (step z))
    exact ⟨fun n => (f n).val,l,fun n => Classical.choose_spec (step (f n))⟩
  · rintro ⟨f,l,k⟩
    refine ⟨f 0,l,?_⟩
    have H (z) (a : Acc D.same z) : ∀ i, z ≠ f i := by
      induction a with
      | intro z _ ih =>
        rintro i rfl
        exact ih _ (k i) (i+1) rfl
    exact fun a => H _ a 0 rfl

theorem pull {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (strict : ∀ x y, r x y → s (f x) (f y)) (wf : WellFounded s) :
    WellFounded r := by
  constructor
  intro x
  have a := wf.apply (f x)
  generalize e : f x = y at a
  induction a generalizing x with
  | intro y _ ih =>
    constructor
    intro z l
    exact ih (f z) (by rw [← e]; exact strict z x l) z rfl

-- E(B) and P(E)(Z) use their own comparisons. Only evaluations
-- map into the term order. Heads map in the opposite direction.
structure Presentation (Z : D.Context) (S : D.Symbol → Prop) where
  Entry : D.Context → Type
  entryLt : ∀ B, Entry B → Entry B → Prop
  Record : Type
  recordLt : Record → Record → Prop
  Label : Type
  labelLt : Label → Label → Prop
  labelsWF : WellFounded labelLt
  eval : ∀ B, Entry B → Subtype (D.input Z B S)
  evalStrict : ∀ B x y, entryLt B x y → D.lt (eval B x).val (eval B y).val
  encode : Subtype (D.output Z S) → Label ⊕ Record
  encodeStrict : ∀ x y, D.lt x.val y.val →
    Sum.Lex labelLt recordLt (encode x) (encode y)

def Presentation.ptyxLaw {Z S} (p : D.Presentation Z S) :=
  (∀ B, WellFounded (p.entryLt B)) → WellFounded p.recordLt

theorem fromTables (p : ∀ Z S, D.Presentation Z S)
    (law : ∀ Z S, (p Z S).ptyxLaw) : D.preserves := by
  intro Z S h
  have records := law Z S (fun B => pull ((p Z S).eval B) ((p Z S).evalStrict B) (h B))
  exact pull (p Z S).encode (p Z S).encodeStrict
    (Sum.lex_wf (p Z S).labelsWF records)

theorem collapse (L : D.Laws) (p : ∀ Z S, D.Presentation Z S)
    (law : ∀ Z S, (p Z S).ptyxLaw) : WellFounded D.same :=
  D.forward L (D.fromTables p law)

#print axioms badIff
#print axioms collapse
end Tables
end XiForward

namespace XiForward
open BM4CutWitness BM4Names

-- The remaining forest interpretation obligation has a fixed
-- colour bound r and no bound on path cost, levels or word length.
def Forests (r : Nat) (mode : Bool) :=
  {w : Word // accepted w mode = true ∧ ∀ i, i < w.length → colour w i ≤ r}

def earlier {r mode} (x y : Forests r mode) :=
  compare (flat x.val) (flat y.val) = .lt

theorem forestTransfer (r : Nat) (mode : Bool) (D : Tables) (L : D.Laws)
    (p : ∀ Z S, D.Presentation Z S) (law : ∀ Z S, (p Z S).ptyxLaw)
    (X : D.Context) (encode : Forests r mode → D.Term)
    (fixed : ∀ x, D.atOrder (encode x) = X)
    (sign : ∀ x y, earlier x y → D.lt (encode x) (encode y)) :
    WellFounded (earlier (r:=r) (mode:=mode)) :=
  Tables.pull encode (fun x y l => ⟨(fixed x).trans (fixed y).symm,sign x y l⟩)
    (D.collapse L p law)

#print axioms forestTransfer
end XiForward
