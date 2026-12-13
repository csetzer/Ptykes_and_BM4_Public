import BM4Placement

/- A rising application with a finite tuple of returned subtrees.
The keys are proof data. They are erased from the actual head. -/
namespace BM4Branch
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Rise

structure Branch (A X : Type) (n : Nat) where
  tag : Nat
  body : Tree A n (X ⊕ Nat)
  name : Symbol
  sons : List (Tree A n X × Key)

variable {A X : Type} {n m : Nat}

def Branch.keys (x : Branch A X n) := x.sons.map Prod.snd
def Branch.call (x : Branch A X n) : Call := ⟨x.name,x.keys⟩
def Branch.head (x : Branch A X n) : Head A n X :=
  ⟨x.tag,[],[],(x.sons.length,x.body) ::
    x.sons.map (fun p => (0,retained A n p.1))⟩

def Branch.term (x : Branch A X n) : Tree A (n+1) X := .inr x.head

def instruction (d : Nat) : Wire :=
  .inr (.inr ⟨.inr 0,(List.range d).map fun i => .inr ⟨.inr (i+1),[]⟩⟩)

abbrev Arg := Ref ⊕ Low Ref Ref
def addr (a : Bool) (i : Nat) : Arg := .inr ⟨(a,.inr (i+1)),[]⟩
def tuple (a : Bool) (d : Nat) := (List.range d).map (addr a)
def app (a : Bool) (d : Nat) : Entry Ref Ref :=
  .inr (.inr ⟨(a,.inr 0),tuple a d⟩)

theorem liftInstruction (a : Bool) (d : Nat) :
    liftEntry (Prod.mk a) (Prod.mk a) (instruction d) = app a d := by
  simp only [instruction,liftEntry,Sum.map_inr,raiseHigh,liftApp,List.map_map]
  rfl

def signs (P : Rules) (e : Env A) (c : Cmp X) (x : Branch A X n) (y : Branch A X m) :=
  ∀ p ∈ x.sons, ∀ q ∈ y.sons, cmp P e n m c p.1 q.1 = compare p.2 q.2

theorem atReturn (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Branch A X n) (y : Branch A X m) (w : Pair) (a b : Bool)
    (h : rect w a b = rectangle (rules r book) e c x.head y.head)
    (i j : Nat) (hi : i < x.sons.length) (hj : j < y.sons.length) :
    highArgs (family r w) (addr a i) (addr b j) =
      cmp (rules r book) e n m c x.sons[i].1 y.sons[j].1 := by
  let k := rank (arity w (a,.inr (i+1))) (arity w (b,.inr (j+1)))
    (diagramOf (family r w).ord [] [])
  change (compare r r).then
    (lookup (rect w a b).bodies (i+1) (j+1) (fun _ _ => .eq) (k ∘ Sum.inl) (k ∘ Sum.inr)) = _
  rw [Std.compare_self,Ordering.eq_then,h]
  simp only [rectangle,cross]
  rw [gridLookup _ _ _ _ _ _ (by simp [Branch.head,hi]) (by simp [Branch.head,hj])]
  simp only [Branch.head,List.getElem_cons_succ,List.getElem_map]
  exact heldSign (rules r book) e c _ _ (k ∘ Sum.inl) (k ∘ Sum.inr)

theorem quadrant (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Branch A X n) (y : Branch A X m) (w : Pair) (a b : Bool)
    (h : rect w a b = rectangle (rules r book) e c x.head y.head)
    (s : signs (rules r book) e c x y) (i j : Nat) :
    diagramOf (highArgs (family r w)) (tuple a x.sons.length) (tuple b y.sons.length)
      (.inl i) (.inr j) = diagramOf compare x.keys y.keys (.inl i) (.inr j) := by
  by_cases hi : i < x.sons.length
  · by_cases hj : j < y.sons.length
    · simp only [diagramOf,entryAt,tuple,Branch.keys,List.getElem?_map,
        List.getElem?_range hi,List.getElem?_range hj,List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj,Option.map_some]
      exact (atReturn r book e c x y w a b h i j hi hj).trans
        (s _ (List.getElem_mem hi) _ (List.getElem_mem hj))
    · simp [diagramOf,entryAt,tuple,List.getElem?_eq_none (show (List.range y.sons.length).length ≤ j by simpa using Nat.le_of_not_gt hj),Branch.keys,List.getElem?_eq_none (Nat.le_of_not_gt hj),
        List.getElem?_range hi,List.getElem?_eq_getElem hi]
  · simp [diagramOf,entryAt,tuple,List.getElem?_eq_none (show (List.range x.sons.length).length ≤ i by simpa using Nat.le_of_not_gt hi),Branch.keys,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

structure Square (P : Rules) (e : Env A) (c : Cmp X)
    (x : Branch A X n) (y : Branch A X m) : Prop where
  ll : signs P e c x x
  lr : signs P e c x y
  rl : signs P e c y x
  rr : signs P e c y y

theorem matrix (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Branch A X n) (y : Branch A X m) (h : Square (rules r book) e c x y) :
    let w := BM4Placement.joint (rules r book) e c x.head y.head
    diagramOf (highArgs (family r w)) (tuple false x.sons.length) (tuple true y.sons.length) =
      diagramOf compare x.keys y.keys := by
  let w := BM4Placement.joint (rules r book) e c x.head y.head
  funext i j
  cases i <;> cases j
  · exact quadrant r book e c x x w false false rfl h.ll _ _
  · exact quadrant r book e c x y w false true rfl h.lr _ _
  · exact quadrant r book e c y x w true false rfl h.rl _ _
  · exact quadrant r book e c y y w true true rfl h.rr _ _

structure Valid (book : Book) (x : Branch A X n) : Prop where
  tag : book x.tag = [instruction x.sons.length]
  sorted : fits x.name x.keys
  scopeOk : small x.name

theorem Valid.size {book : Book} {x : Branch A X n} (h : Valid book x) :
    x.sons.length = x.name.arity := by simpa [Branch.keys] using h.sorted.1

theorem Valid.usable {book : Book} {x : Branch A X n} (h : Valid book x) :
    ready x.call := by
  intro i hi
  change i < x.keys.length
  rw [h.sorted.1]
  exact h.scopeOk i hi

theorem openRank (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Branch A X n) (y : Branch A X m) (l : Valid book x) (k : Valid book y)
    (h : Square (rules r book) e c x y) :
    let w := BM4Placement.joint (rules r book) e c x.head y.head
    let u := rank x.name.arity y.name.arity (diagramOf compare x.keys y.keys)
    order (family r w) (app false x.sons.length) (app true y.sons.length) =
      bodySign (rules r book) e c x.body y.body (u ∘ Sum.inl) (u ∘ Sum.inr) := by
  let w := BM4Placement.joint (rules r book) e c x.head y.head
  let M := diagramOf (highArgs (family r w)) (tuple false x.sons.length) (tuple true y.sons.length)
  change (compare r r).then (bodySign (rules r book) e c x.body y.body
    (rank x.sons.length y.sons.length M ∘ Sum.inl)
    (rank x.sons.length y.sons.length M ∘ Sum.inr)) = _
  rw [Std.compare_self,Ordering.eq_then,show M = _ from matrix r book e c x y h,l.size,k.size]

theorem branchOrder (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Branch A X n) (y : Branch A X m) (l : Valid book x) (k : Valid book y)
    (h : Square (rules r book) e c x y)
    (b : correct (rules r book) e c x.body y.body x.name y.name) :
    cmp (rules r book) e (n+1) (m+1) c x.term y.term = compareCalls x.call y.call := by
  let w := BM4Placement.joint (rules r book) e c x.head y.head
  have E : BM4Last.expand book w false = [app false x.sons.length] := by
    rw [BM4Last.expand,show (side w false).tag = x.tag from rfl,l.tag,
      List.map_cons,List.map_nil,liftInstruction]
  have F : BM4Last.expand book w true = [app true y.sons.length] := by
    rw [BM4Last.expand,show (side w true).tag = y.tag from rfl,k.tag,
      List.map_cons,List.map_nil,liftInstruction]
  unfold Branch.term
  rw [cmp]
  change signList (family r w) (BM4Last.expand book w false)
    (BM4Last.expand book w true) = _
  rw [E,F,signList,List.compareLex_cons_cons,openRank r book e c x y l k h]
  have incs := ranksIncrease l.sorted k.sorted
  rw [b _ _ incs.1 incs.2]
  have z := rankCall x.call y.call l.usable k.usable l.sorted.1 k.sorted.1
  unfold numbered at z
  change (reads x.call.head y.call.head _).then .eq = _
  exact (show ∀ o : Ordering, o.then .eq = o by intro o; cases o <;> rfl) _ |>.trans z


-- A family with no recursive comparison hypotheses. Each
-- return carries one old key under d unary rises. The open
-- body may read these in any order, with repetitions.
def fan (K : Config) (A : Type) (d tag s : Nat) (xs : List (Key ⊕ Nat))
    (us : List Key) : Branch A Key (d+1) :=
  ⟨tag,tower K A s xs d,flatTower K.r (code K.r us.length id xs) d,
    us.map fun x => (tower K A K.single [x] d,x)⟩

theorem fanSigns (K : Config) (e : Env A) (d a b s t : Nat)
    (xs ys : List (Key ⊕ Nat)) (us vs : List Key) :
    signs K.rule e compare (fan K A d a s xs us) (fan K A d b t ys vs) := by
  intro p hp q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  have hc : totalSigns (compare (α:=Key)) :=
    ⟨fun _ => Std.compare_self,fun _ _ => Std.OrientedOrd.eq_swap⟩
  have z (x : Key) : layout K.book K.single [x] := K.oneEq
  change cmp K.rule e (d+1) (d+1) compare _ _ = compare i j
  rw [towerOrder K e compare hc _ _ _ _ (z i) (z j)]
  simp only [Std.compare_self,Ordering.eq_then,List.compareLex_cons_cons]
  cases compare i j <;> rfl

theorem fanOrder (K : Config) (e : Env A) (d a b s t : Nat)
    (xs ys : List (Key ⊕ Nat)) (us vs : List Key)
    (l : Valid K.book (fan K A d a s xs us)) (k : Valid K.book (fan K A d b t ys vs))
    (u : layout K.book s xs) (v : layout K.book t ys) :
    let x := fan K A d a s xs us
    let y := fan K A d b t ys vs
    cmp K.rule e (d+2) (d+2) compare x.term y.term = compareCalls x.call y.call :=
  branchOrder K.r K.book e compare _ _ l k
    ⟨fanSigns K e d a a s s xs xs us us,fanSigns K e d a b s t xs ys us vs,
     fanSigns K e d b a t s ys xs vs us,fanSigns K e d b b t t ys ys vs vs⟩
    (towerCorrect K e compare id (fun _ _ => rfl) _ _ _ _ xs ys u v d d)

-- A strict comparison with the very same head, weakened
-- into the child's extended context.
theorem exitsOpen (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Branch A X n) (l : Valid book x)
    (s : Nat) (xs : List (X ⊕ Nat)) (u : layout book s xs) :
    cmp (rules r book) e 1 (n+1) (ext c) (leaf A s xs)
      (act id (n+1) Sum.inl x.term) = .lt := by
  let w := BM4Placement.joint (rules r book) e (ext c)
    (show Head A 0 (X ⊕ Nat) from ⟨s,[],xs,[]⟩) (headMap id n Sum.inl x.head)
  have E : BM4Last.expand book w true = [app true x.sons.length] := by
    rw [BM4Last.expand,show (side w true).tag = x.tag from rfl,l.tag,
      List.map_cons,List.map_nil,liftInstruction]
  unfold leaf Branch.term
  rw [BM4Section.act,Sum.map_inr,cmp]
  change signList (family r w) (BM4Last.expand book w false)
    (BM4Last.expand book w true) = .lt
  rw [ordinalLayout book w false xs.length u,E]
  unfold rowList
  cases List.range xs.length <;> rfl

theorem fanOpens (K : Config) (e : Env A) (a s : Nat)
    (xs : List (Key ⊕ Nat)) (us : List Key)
    (l : Valid K.book (fan K A 0 a s xs us)) (u : layout K.book s xs) :
    let x := fan K A 0 a s xs us
    ∀ z ∈ x.head.kids, opening K.rule e compare 1 z.2 x.head := by
  intro x z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact exitsOpen K.r K.book e compare x l _ _ u
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact exitsOpen K.r K.book e compare x l K.single [.inl i] K.oneEq

namespace TrialPair
def book : Book
  | 0 => [riseWire]
  | 1 => [wire 0]
  | 2 => [wire 0,wire 1]
  | _ => [instruction 2]
def cfg : Config := ⟨1,book,0,1,rfl,rfl⟩
def pair (i : Nat) := fan cfg Unit 0 3 2 [.inr 1,.inr 0] [[[i]],[[2]]]
def env := BM4Section.Example.emptyEnv

theorem ok (i : Nat) (h : i < 2) : Valid book (pair i) := by
  have E : i = 0 ∨ i = 1 := by omega
  rcases E with rfl|rfl <;> constructor <;> first | rfl | simp [fits,Branch.keys,pair,fan,
    flatTower,code,small,args,arg,cell] <;> (first | omega | decide +kernel)

theorem signEq : cmp cfg.rule env 2 2 compare (pair 0).term (pair 1).term =
    compareCalls (pair 0).call (pair 1).call :=
  fanOrder cfg env 0 3 3 2 2 _ _ _ _ (ok 0 (by decide)) (ok 1 (by decide)) rfl rfl

theorem strict : cmp cfg.rule env 2 2 compare (pair 0).term (pair 1).term = .lt := by
  rw [signEq]
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem accepted (i : Nat) (h : i < 2) : admitted cfg.rule env 2 compare (pair i).term := by
  refine ⟨?_,?_,fanOpens cfg env 3 2 [.inr 1,.inr 0] [[[i]],[[2]]] (ok i h) rfl⟩
  · simp only [pair,fan,Branch.head,tower,nest,retained,BM4Section.act,Sum.map_inr,
      Sum.map_inl,frame,Prod.map,id_eq,List.map_nil,List.map_cons,unitHead,leaf,up,admitted,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,fullBlock,
      covers,Sum.elim_inr,Sum.elim_inl,skip,Nat.not_lt_zero,Nat.lt_one_iff,forall_eq,
      Ne,not_true_eq_false,not_false_eq_true,true_and,List.length_cons,List.length_nil]
    unfold candidate
    have H : i = 0 ∨ i = 1 := by omega
    rcases H with rfl|rfl <;> decide +kernel
  · unfold candidate
    have H : i = 0 ∨ i = 1 := by omega
    rcases H with rfl|rfl <;> decide +kernel


end TrialPair

def viewOf (P : Rules) (e : Env A) (c : Cmp X) (x : Branch A X n) :=
  view e x.head (rectangle P e c x.head x.head)

theorem laterSign (r : Nat) (book : Book) (e : Env A) (c : Cmp X) (x : Branch A X n)
    (l : Valid book x) (h : signs (rules r book) e c x x)
    (i j : Nat) (hi : i < x.sons.length) (hj : j < x.sons.length) (ij : i < j) :
    cmp (rules r book) e n n c x.sons[i].1 x.sons[j].1 = .lt := by
  rw [h _ (List.getElem_mem hi) _ (List.getElem_mem hj)]
  have u := List.pairwise_iff_getElem.mp l.sorted.2 i j
    (by simpa [Branch.keys]) (by simpa [Branch.keys]) ij
  simpa [Branch.keys] using u

theorem legalApp (r : Nat) (book : Book) (e : Env A) (c : Cmp X) (x : Branch A X n)
    (l : Valid book x) (h : signs (rules r book) e c x x) :
    let w := selfPair (viewOf (rules r book) e c x)
    legal (family r w) r (app false x.sons.length) := by
  let w := selfPair (viewOf (rules r book) e c x)
  refine ⟨Nat.le_refl _,⟨by simp [tuple,arity,side,selfPair,viewOf,BM4Section.view,Branch.head,family],
    ?_⟩,?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    have u : i < x.sons.length := by simpa [tuple] using hi
    have v : j < x.sons.length := by simpa [tuple] using hj
    simp only [tuple,List.getElem_map,List.getElem_range]
    exact (atReturn r book e c x x w false false rfl i j u v).trans
      (laterSign r book e c x l h i j u v ij)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have u := List.mem_range.mp hi
    refine ⟨Nat.le_refl _,⟨?_,.nil⟩,by simp⟩
    change 0 = arity w (false,.inr (i+1))
    simp [arity,w,selfPair,side,viewOf,BM4Section.view,Branch.head,List.getElem?_eq_getElem u]


theorem distinct (r : Nat) (book : Book) (e : Env A) (c : Cmp X) (x : Branch A X n)
    (l : Valid book x) (h : signs (rules r book) e c x x) :
    let v := viewOf (rules r book) e c x
    ∀ i < v.arities.length, ∀ j < i, v.arities[i]? = v.arities[j]? →
      lookup v.own.bodies i j (fun _ _ => .eq) id id ≠ .eq := by
  intro v i hi j hj eq
  cases i with
  | zero => omega
  | succ i =>
    have u : i < x.sons.length := by simpa [v,viewOf,BM4Section.view,Branch.head] using hi
    cases j with
    | zero =>
      simp [v,viewOf,BM4Section.view,Branch.head,List.getElem?_eq_getElem u] at eq
      omega
    | succ j =>
      have t : j < x.sons.length := by omega
      have z := laterSign r book e c x l h j i t u (by omega)
      rw [h _ (List.getElem_mem t) _ (List.getElem_mem u)] at z
      change lookup (rectangle (rules r book) e c x.head x.head).bodies _ _ _ id id ≠ _
      simp only [rectangle,cross]
      rw [gridLookup _ _ _ _ _ _ (by simp [Branch.head,u]) (by simp [Branch.head,t])]
      simp only [Branch.head,List.getElem_cons_succ,List.getElem_map]
      have g := heldSign (rules r book) e c x.sons[i].1 x.sons[j].1 id id
      rw [h _ (List.getElem_mem u) _ (List.getElem_mem t),Std.OrientedOrd.eq_swap,z] at g
      exact fun q => (by decide : Ordering.lt.swap ≠ .eq) (g.symm.trans q)

theorem used (d : Nat) :
    [instruction d].flatMap refs =
      (true,Sum.inr 0) :: (List.range d).map (fun i => (true,Sum.inr (i+1))) := by
  simp [instruction,refs,refsArg,refsLow,List.flatMap_map]
  generalize List.range d = xs
  induction xs <;> simp_all

theorem shaped (r : Nat) (book : Book) (e : Env A) (c : Cmp X) (x : Branch A X n)
    (l : Valid book x) (h : signs (rules r book) e c x x) :
    shape r (viewOf (rules r book) e c x) [instruction x.sons.length] = true := by
  let v := viewOf (rules r book) e c x
  have ar : v.arities.length = x.sons.length+1 := by
    simp [v,viewOf,BM4Section.view,Branch.head]
  have no : v.old.length = 0 := rfl
  have nx : v.own.ords.length = 0 := rfl
  change shape r v _ = _
  simp only [shape,used,no,nx,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  refine ⟨⟨⟨⟨?_,by intros; omega⟩,?_⟩,by intros; omega⟩,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · simp [definedAt,ar]
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      simp [definedAt,ar,List.mem_range.mp hi]
  · intro i hi
    rw [ar] at hi
    cases i with
    | zero => simp
    | succ i => simp [Nat.lt_of_succ_lt_succ hi]
  · intro i hi j hj
    simp only [Bool.or_eq_true,bne_iff_ne]
    by_cases q : v.arities[i]? = v.arities[j]?
    · exact .inr (distinct r book e c x l h i hi j hj q)
    · exact .inl q

theorem candidateOk (r : Nat) (book : Book) (e : Env A) (c : Cmp X) (x : Branch A X n)
    (l : Valid book x) (h : signs (rules r book) e c x x) :
    candidate (rules r book) e c n x.head := by
  let v := viewOf (rules r book) e c x
  apply (checks r book v).mpr
  rw [show v.tag = x.tag from rfl,l.tag]
  refine ⟨shaped r book e c x l h,?_⟩
  have E : BM4Last.expand book (selfPair v) false = [app false x.sons.length] := by
    rw [BM4Last.expand,show (side (selfPair v) false).tag = x.tag from rfl,l.tag,
      List.map_cons,List.map_nil,liftInstruction]
  rw [E]
  simpa [allowed] using legalApp r book e c x l h

theorem leafAdmitted (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (s : Nat) (xs : List X) (l : layout book s xs)
    (h : xs.Pairwise (fun i j => c i j ≠ .lt)) :
    admitted (rules r book) e 1 c (leaf A s xs) := by
  let z : Head A 0 X := ⟨s,[],xs,[]⟩
  let v := BM4Section.view e z (rectangle (rules r book) e c z z)
  let w := selfPair v
  refine ⟨by simp,?_,by simp⟩
  apply (checks r book v).mpr
  rw [show v.tag = s from rfl,l,ordinalLayout book w false xs.length l]
  refine ⟨?_,?_,?_⟩
  · have E : ((List.range xs.length).map wire).flatMap refs =
        (List.range xs.length).map (fun i => (false,Sum.inr i)) := by
      generalize List.range xs.length = is
      induction is <;> simp_all [wire,refs]
    have no : v.old.length = 0 := rfl
    have na : v.arities.length = 0 := rfl
    have nx : v.own.ords.length = xs.length := by
      simp [v,BM4Section.view,rectangle,cross,grid,z]
    simp [shape,E,no,na,nx,definedAt]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.le_refl _
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    have u : i < xs.length := by simpa [rowList] using hi
    have t : j < xs.length := by simpa [rowList] using hj
    simp only [rowList,List.getElem_map,List.getElem_range]
    change (compare r r).then (lookup (grid c xs xs) i j .eq) ≠ .lt
    rw [Std.compare_self,Ordering.eq_then,gridLookup _ _ _ _ _ _ u t]
    exact List.pairwise_iff_getElem.mp h i j u t ij

theorem fanAdmitted (K : Config) (e : Env A) (a s : Nat)
    (xs : List (Key ⊕ Nat)) (us : List Key)
    (l : Valid K.book (fan K A 0 a s xs us)) (u : layout K.book s xs)
    (decr : xs.Pairwise (fun i j => ext compare i j ≠ .lt))
    (scope : ∀ i, Sum.inr i ∈ xs ↔ i < us.length) :
    admitted K.rule e 2 compare (fan K A 0 a s xs us).term := by
  refine ⟨?_,candidateOk K.r K.book e compare _ l (fanSigns K e 0 a a s s xs xs us us),
    fanOpens K e a s xs us l u⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · refine ⟨?_,leafAdmitted K.r K.book e (ext compare) s xs u decr⟩
    change fullBlock 1 (us.map _).length (leaf A s xs)
    rw [List.length_map]
    constructor
    · refine ⟨by simp,?_,by simp⟩
      intro p hp
      cases p with
      | inl => trivial
      | inr i => exact (scope i).mp hp
    · intro i hi bad
      exact (bad.2.1 (.inr i) ((scope i).mpr hi)) rfl
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    refine ⟨?_,leafAdmitted K.r K.book e (ext compare) K.single [.inl i] K.oneEq (by simp)⟩
    change fullBlock 1 0 (leaf A K.single [Sum.inl i])
    simp [fullBlock,covers,leaf]


namespace Reverse
def book (t : Nat) : List Wire :=
  if t % 2 = 0 then (List.range (t / 2)).map wire else [instruction (t / 2)]

def cfg (r : Nat) : Config := ⟨r,book,3,2,rfl,rfl⟩
def slotsOf (d : Nat) : List (Key ⊕ Nat) := (List.range d).reverse.map Sum.inr
def record (A : Type) (r : Nat) (us : List Key) :=
  fan (cfg r) A 0 (2*us.length+1) (2*us.length) (slotsOf us.length) us
def sorted (us : List Key) := us.Pairwise (fun i j => compare i j = .lt)

theorem desc (d : Nat) : (slotsOf d).Pairwise (fun i j => ext compare i j ≠ .lt) := by
  rw [slotsOf,List.pairwise_map,List.pairwise_reverse,List.pairwise_iff_getElem]
  intro i j _ _ h
  simp only [List.getElem_range]
  change compare j i ≠ .lt
  rw [Nat.compare_eq_gt.mpr h]
  decide

theorem form (d : Nat) : layout book (2*d) (slotsOf d) := by
  simp [layout,book,slotsOf]

theorem good (A : Type) (r : Nat) (us : List Key) (h : sorted us) :
    Valid book (record A r us) := by
  constructor
  · simp [record,fan,book,show ∀ n : Nat, (2*n+1)/2=n by intro n; omega]
  · simpa [fits,record,fan,Branch.keys,flatTower,code,sorted,Function.comp_def] using h
  · change small (code r us.length id (slotsOf us.length))
    intro i hi
    simp [args,code,slotsOf,cell,arg] at hi
    obtain ⟨_,⟨j,hj,rfl⟩,eq⟩ := hi
    obtain rfl := Option.some.inj (show some j = some i from eq)
    exact hj

theorem admittedRecord (e : Env A) (r : Nat) (us : List Key) (h : sorted us) :
    admitted (cfg r).rule e 2 compare (record A r us).term :=
  fanAdmitted (cfg r) e _ _ _ _ (good A r us h) (form _) (desc _) (by simp [slotsOf])

theorem records (e : Env A) (r : Nat) (us vs : List Key) (h : sorted us) (k : sorted vs) :
    cmp (cfg r).rule e 2 2 compare (record A r us).term (record A r vs).term =
      compareCalls (record A r us).call (record A r vs).call :=
  fanOrder (cfg r) e 0 _ _ _ _ _ _ _ _ (good A r us h) (good A r vs k) (form _) (form _)


theorem back (us : List Key) :
    (List.range us.length).reverse.map (atKey us) = us.reverse := by
  rw [List.map_reverse]
  apply congrArg List.reverse
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [atKey,List.getElem?_eq_getElem hj]

theorem reverseOrder (e : Env A) (r : Nat) (us vs : List Key) (h : sorted us) (k : sorted vs) :
    cmp (cfg r).rule e 2 2 compare (record A r us).term (record A r vs).term =
      List.compareLex compare us.reverse vs.reverse := by
  rw [records e r us vs h k]
  have F (is js : List Nat) :
      List.compareLex (sign (fun i j => compare (atKey us i) (atKey vs j)))
        (is.map (Cell.slot 1)) (js.map (Cell.slot 1)) =
      List.compareLex compare (is.map (atKey us)) (js.map (atKey vs)) := by
    induction is generalizing js with
    | nil => cases js <;> rfl
    | cons i is ih =>
      cases js with
      | nil => rfl
      | cons j js =>
        simp only [List.map_cons,List.compareLex_cons_cons,ih]
        rfl
  have E (ws : List Key) : (record A r ws).call.values = ws := by
    simp [record,fan,Branch.call,Branch.keys,Function.comp_def]
  rw [compareCalls,E,E]
  have D (ws : List Key) : (record A r ws).call.head.code =
      .node 0 0 r :: (List.range ws.length).reverse.map (Cell.slot 1) := by
    simp [record,fan,Branch.call,flatTower,code,slotsOf,Function.comp_def,cell,cfg]
  rw [reads,D,D,List.compareLex_cons_cons]
  simp only [sign,dep,payload,Std.compare_self,Ordering.eq_then]
  exact (F (List.range us.length).reverse (List.range vs.length).reverse).trans
    (by rw [back,back])

end Reverse
#print axioms matrix
#print axioms branchOrder
#print axioms fanOrder
#print axioms candidateOk
#print axioms fanAdmitted
#print axioms TrialPair.accepted
#print axioms TrialPair.strict
#print axioms Reverse.admittedRecord
#print axioms Reverse.reverseOrder
end BM4Branch
