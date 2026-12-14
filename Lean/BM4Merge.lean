import BM4Stored

namespace BM4Merge
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Record BM4Balance BM4Placement BM4Scan
open BM4Bind (Pt ord cut Exact)
variable {A : Type} {n m d a b B : Nat} {R S : RawBody}
variable {x : Tree A n Key} {y : Tree A m Key}

-- Old points have already been placed by the caller.
-- Only the points above the caller's cut use fresh ranks.
structure PlanAt (d a : Nat) (R : RawBody) where
  old : Key → Nat
  fresh : MapN

namespace PlanAt
variable (p : PlanAt d a R)
def num (B : Nat) (i : Key) :=
  if lev i < a then p.old i else B + p.fresh ((names a R).idxOf i)
def merge (B : Nat) (j : Nat) := p.num B ((names d R)[j]?.getD [])
def kept (i : Key) := i ∈ names d R ∧ lev i < a

structure Valid (B : Nat) : Prop where
  lower : d ≤ a
  bound : ∀ i, kept (d:=d) (a:=a) (R:=R) i → p.old i < B
  order : ∀ i j, kept (d:=d) (a:=a) (R:=R) i → kept (d:=d) (a:=a) (R:=R) j →
    compare i j = .lt → p.old i < p.old j
  increasing : inc (names a R).length p.fresh

theorem atRank (B : Nat) {i : Key} (h : i ∈ names d R) :
    p.merge B ((names d R).idxOf i) = p.num B i := by
  have t := List.idxOf_lt_length_iff.mpr h
  simp [merge,List.getElem?_eq_getElem t,List.getElem_idxOf t]

theorem strict (H : p.Valid B) : inc (names d R).length (p.merge B) := by
  intro i j ij hj
  have hi : i < (names d R).length := by omega
  have l := List.getElem_mem hi
  have k := List.getElem_mem hj
  have e : compare (names d R)[i] (names d R)[j] = .lt :=
    BM4Names.increasing (args (R.map (classify d))) i j hi hj ij
  simp only [merge,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,num]
  split <;> split
  · exact H.order _ _ ⟨l,by assumption⟩ ⟨k,by assumption⟩ e
  · exact Nat.lt_of_lt_of_le (H.bound _ ⟨l,by assumption⟩) (Nat.le_add_right _ _)
  · have F := BM4Bind.separated ((BM4Bind.member ..).mp k).1
      ((BM4Bind.member ..).mp l).1 (by omega)
    rw [Std.OrientedOrd.eq_swap,F] at e
    contradiction
  · have u := (BM4Bind.member a ..).mpr ⟨((BM4Bind.member ..).mp l).1,by omega⟩
    have v := (BM4Bind.member a ..).mpr ⟨((BM4Bind.member ..).mp k).1,by omega⟩
    rw [← BM4Bind.ranked a _ _ u v] at e
    exact Nat.add_lt_add_left (H.increasing _ _ (Nat.compare_eq_lt.mp e)
      (List.idxOf_lt_length_iff.mpr v)) _

def lifted (i : Key) : Pt := if lev i < d then .inl i else .inr (p.old i)
def nested (p : PlanAt d a R) (x : Tree A n Key) :=
  act id n (place p.fresh) (act id n (up p.lifted) (BM4Bind.body a R x))

def scope (B : Nat) : Pt ⊕ Nat → Prop
  | .inl (.inl _) => False
  | .inl (.inr i) => i < B
  | .inr _ => True

def join (B : Nat) : Pt ⊕ Nat → Pt
  | .inl i => i
  | .inr j => .inr (B+j)

theorem signs (B : Nat) (i : Pt ⊕ Nat) (hi : scope B i)
    (j : Pt ⊕ Nat) (hj : scope B j) :
    ord (join B i) (join B j) = ext ord i j := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    first | contradiction | rfl | skip
  · exact Nat.compare_eq_lt.mpr (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  · exact Nat.compare_eq_gt.mpr (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
  · change compare (B+i) (B+j) = compare i j
    simp [Nat.compare_eq_ite_lt]

theorem fits (H : p.Valid B) (h : Exact (slice d R) x) :
    BM4Bind.allOf (scope B) (p.nested x) := by
  unfold BM4Bind.allOf nested BM4Bind.body
  rw [compose,compose,covMap]
  apply (h _).mpr
  rw [BM4Floor.floorNames]
  intro i hi
  simp only [Function.comp_apply,cut]
  split
  · have l := ((BM4Bind.member ..).mp hi).2
    simp only [up,lifted,Sum.map_inl,ite_eq_right (Nat.not_lt.mpr l),place]
    exact H.bound i ⟨hi,by assumption⟩
  · trivial

theorem flatten (B : Nat) (h : Exact (slice d R) x) :
    act id n (join B) (p.nested x) =
    act id n (place (p.merge B)) (BM4Bind.body d R x) := by
  unfold nested BM4Bind.body
  rw [compose,compose,compose,compose]
  apply actCongr id _ _ _ _ _ ((h (· ∈ names 0 (slice d R))).mpr (fun _ z => z))
  rw [BM4Floor.floorNames]
  intro i hi
  have l := ((BM4Bind.member ..).mp hi).2
  simp only [Function.comp_apply,cut,ite_eq_right (Nat.not_lt.mpr l),place,Sum.map_inr,
    p.atRank B hi,num]
  split <;> simp [up,lifted,Nat.not_lt.mpr l,join]

theorem transport (q : PlanAt d b S) (P : Rules) (e : Env A)
    (H : p.Valid B) (G : q.Valid B)
    (h : Exact (slice d R) x) (g : Exact (slice d S) y)
    (ok : correct P e compare (BM4Bind.body d R x) (BM4Bind.body d S y)
      (symbol d R) (symbol d S)) :
    cmp P e n m (ext ord) (p.nested x) (q.nested y) =
      reads (symbol d R) (symbol d S) (mat (p.merge B) (q.merge B)) := by
  have E := BM4Bind.localCmp P e (ext ord) ord (join B)
    (p.fits H h) (q.fits G g) (signs B)
  rw [p.flatten B h,q.flatten B g] at E
  exact E.symm.trans (ok _ _ (p.strict H) (q.strict G))
end PlanAt

variable {p q z w : Spot} {r : Nat} {l : Cuts (lvl p) r} {k : Cuts (lvl q) r}
  {es fs : Row} {s t : Name} {T : Tags}

def plan (p z : Spot) (d : Nat) (u f : MapN) :
    PlanAt d (lvl p) (BM4Open.rawAt z) :=
  ⟨fun i => u ((names d (BM4Open.rawAt p)).idxOf i), f⟩

theorem placed (p z : Spot) (d : Nat) (u f : MapN) :
    (plan p z d u f).lifted = BM4Exits.pos d (BM4Open.rawAt p) u := by
  funext i
  simp [PlanAt.lifted,plan,BM4Exits.pos,cut,place]
  split <;> rfl

theorem inherits (C : col p = r) (D : Built l p es) (m : s ∈ current r es)
    (e : s.2 = symbol (lvl p) (BM4Open.rawAt z)) {i : Key}
    (h : PlanAt.kept (d:=floor l) (a:=lvl p) (R:=BM4Open.rawAt z) i) :
    i ∈ names (floor l) (BM4Open.rawAt p) := by
  have A := (BM4Bind.member ..).mp h.1
  apply (BM4Bind.member ..).mpr
  apply (balance r p l es C D i).mp
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,m,List.mem_filter.mpr
    ⟨by rw [e,freeSymbol]; exact ⟨A.1,h.2⟩,decide_eq_true A.2⟩⟩)

def count (p : Spot) (d : Nat) := (names d (BM4Open.rawAt p)).length

theorem valid (C : col p = r) (D : Built l p es) (m : s ∈ current r es)
    (e : s.2 = symbol (lvl p) (BM4Open.rawAt z)) {u f : MapN}
    (U : inc (count p (floor l)) u) (F : inc s.2.arity f)
    (L : u (count p (floor l)-1) < B) :
    (plan p z (floor l) u f).Valid B := by
  have I := @inherits p z r l es s C D m e
  refine ⟨floorLe l,?_,?_,?_⟩
  · intro i h
    have t : (names (floor l) (BM4Open.rawAt p)).idxOf i < count p (floor l) :=
      List.idxOf_lt_length_iff.mpr (I h)
    change u _ < B
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt t) with a|a
    · rwa [a]
    · exact Nat.lt_trans (U _ _ a (by omega)) L
  · intro i j h g v
    rw [← BM4Bind.ranked _ _ _ (I h) (I g)] at v
    exact U _ _ (Nat.compare_eq_lt.mp v) (List.idxOf_lt_length_iff.mpr (I g))
  · rw [e] at F; exact F

-- Direct reading of an existing name, without reselecting
-- the occurrence used to build its representative.
def readCell (p : Spot) (d B : Nat) (u f : MapN) : Cell Nat → Key
  | .old j i =>
    if lev i < d then BM4Joint.token id (.old j i)
    else BM4Joint.token id (.slot j (u ((names d (BM4Open.rawAt p)).idxOf i)))
  | .slot j i => BM4Joint.token id (.slot j (B + f i))
  | .node j h t => BM4Joint.token id (.node j h t)

def value (p : Spot) (d B : Nat) (u f : MapN) (s : Symbol) :=
  s.code.map (readCell p d B u f)

theorem readBack (p z : Spot) (B : Nat) (u f : MapN) (h : d ≤ lvl p) :
    ((symbol d (BM4Open.rawAt z)).code.map (BM4Joint.token ((plan p z d u f).merge B))) =
      value p d B u f (symbol (lvl p) (BM4Open.rawAt z)) := by
  simp only [value,symbol,abstractBody,List.map_map]
  apply List.map_congr_left
  intro i hi
  change BM4Joint.token _ (BM4Bind.encode d (BM4Open.rawAt z) i) =
    readCell _ _ _ _ _ (BM4Bind.encode (lvl p) (BM4Open.rawAt z) i)
  cases i with
  | node => rfl
  | exit j t k =>
    by_cases D : t < d
    · simp [BM4Bind.encode,classify,D,Nat.lt_of_lt_of_le D h,change,readCell,
        show lev ([t]::k) = t from rfl,BM4Joint.token]
    have w : [t]::k ∈ names d (BM4Open.rawAt z) :=
      (memNames ..).mpr ⟨j,t,k,hi,Nat.le_of_not_gt D,rfl⟩
    simp only [BM4Bind.encode,classify,ite_eq_right D,change,BM4Joint.token,
      (plan p z d u f).atRank B w,PlanAt.num,show lev ([t]::k) = t from rfl]
    split <;> simp [readCell,lev,D,BM4Joint.token,plan]

variable {zs : List (Kid n)} {ws : List (Kid m)}

theorem select (Z : Together (Match p l (Real T r n)) zs (current r es))
    (h : s ∈ current r es) :
    ∃ (i : (current r es).idxOf s < zs.length),
      Match p l (Real T r n) zs[(current r es).idxOf s] s := by
  have g := List.idxOf_lt_length_iff.mpr h
  have i : (current r es).idxOf s < zs.length := by rw [childCount Z]; exact g
  refine ⟨i,?_⟩
  have M := atIndex Z ((current r es).idxOf s)
  rw [List.getElem?_eq_getElem i,List.getElem?_eq_getElem g,List.getElem_idxOf g] at M
  cases M with | some e => exact e

def views (T : Tags) (l : Cuts (lvl p) r) (k : Cuts (lvl q) r)
    (es fs : Row) (zs : List (Kid n)) (ws : List (Kid m)) (u v : MapN) : Pair :=
  let P := rules r T.book
  let e := priorEnv l
  let i := headMap id n (BM4Exits.pos (floor l) (BM4Open.rawAt p) u) (head T l es zs)
  let j := headMap id m (BM4Exits.pos (floor k) (BM4Open.rawAt q) v) (head T k fs ws)
  ⟨BM4Section.view e i (rectangle P e ord i i),BM4Section.view e j (rectangle P e ord j j),
    rectangle P e ord i j,rectangle P e ord j i⟩

def entry (T : Tags) (l : Cuts (lvl p) r) (k : Cuts (lvl q) r) (es fs : Row)
    (zs : List (Kid n)) (ws : List (Kid m)) (u v : MapN) (s t : Name) (M : Matrix) :=
  (family r (views (p:=p) (q:=q) T l k es fs zs ws u v)).tab.entry
    (false,gen l es s) (true,gen k fs t) M

theorem gridRead (u v : MapN) (M : Matrix)
    (h : s ∈ current r es) (g : t ∈ current r fs)
    (i : (current r es).idxOf s < zs.length) (j : (current r fs).idxOf t < ws.length)
    (I : zs[(current r es).idxOf s].1 = s.2.arity)
    (J : ws[(current r fs).idxOf t].1 = t.2.arity) :
    let K := rank s.2.arity t.2.arity M
    entry (p:=p) (q:=q) T l k es fs zs ws u v s t M =
    cmp (rules r T.book) (priorEnv l) n m (ext ord)
      (act id n (place (K ∘ Sum.inl)) (act id n (up (BM4Exits.pos (floor l)
        (BM4Open.rawAt p) u)) zs[(current r es).idxOf s].2))
      (act id m (place (K ∘ Sum.inr)) (act id m (up (BM4Exits.pos (floor k)
        (BM4Open.rawAt q) v)) ws[(current r fs).idxOf t].2)) := by
  simp only [entry,gen,(memCurrent.mp h).2,(memCurrent.mp g).2,↓reduceIte,
    family,block,Std.compare_self,Ordering.eq_then,sameGen,rect,arity,side,
    views,rectangle,BM4Section.view,headMap,frame,head,cross,List.map_map,
    List.getElem?_map,List.getElem?_eq_getElem j,
    Option.map_some,Option.getD_some,Function.comp_apply,Prod.map_fst,id_eq,J]
  rw [gridLookup _ _ _ _ _ _ (by simpa using i) (by simpa using j)]
  simp [List.getElem?_eq_getElem i,I]

def cutoff (p q : Spot) (d e : Nat) (u v : MapN) :=
  max (u (count p d - 1)) (v (count q e - 1)) + 1

def Result (p q : Spot) (d e : Nat) (u v : MapN) (s t : Name) (M : Matrix) :=
  let B := cutoff p q d e u v
  let K := rank s.2.arity t.2.arity M
  compare (value p d B u (K ∘ Sum.inl) s.2) (value q e B v (K ∘ Sum.inr) t.2)

def ChildLaw (T : Tags) (r n m : Nat) :=
  ∀ {z w : Spot} {c : Cuts (lvl z) r} {e : Cuts (lvl w) r}
    {x : Tree Prior n Key} {y : Tree Prior m Key},
    Real T r n z c x → Real T r m w e y → priorEnv c = priorEnv e →
    BM4Floor.testAt T c z w x y = true

theorem recursiveEntry (law : ChildLaw T r n m)
    (E : priorEnv l = priorEnv k) (C : col p = r) (D : col q = r)
    (L : Built l p es) (R : Built k q fs)
    (Z : Together (Match p l (Real T r n)) zs (current r es))
    (W : Together (Match q k (Real T r m)) ws (current r fs))
    (h : s ∈ current r es) (g : t ∈ current r fs)
    {u v : MapN} (U : inc (count p (floor l)) u) (V : inc (count q (floor k)) v)
    (M : Matrix) (F : inc s.2.arity (rank s.2.arity t.2.arity M ∘ Sum.inl))
    (G : inc t.2.arity (rank s.2.arity t.2.arity M ∘ Sum.inr)) :
    entry (p:=p) (q:=q) T l k es fs zs ws u v s t M =
      Result p q (floor l) (floor k) u v s t M := by
  obtain ⟨i,a,ha,A,x,_,_,I,X,H⟩ := select Z h
  obtain ⟨j,b,hb,J,y,_,_,O,Y,K⟩ := select W g
  let z := point p.good ha
  let w := point q.good hb
  have P := BM4Expand.fixedPrior l (lvl z) A
  have Q := BM4Expand.fixedPrior k (lvl w) J
  have test := law H K (P.trans (E.trans Q.symm))
  unfold BM4Floor.testAt at test
  rw [P,stableFloor l (lvl z) A] at test
  have OK := ((BM4Placement.testIff ..).mp test).2.2.2.2
  have e := BM4Exits.sameFloor E
  let B := cutoff p q (floor l) (floor k) u v
  have left := valid (B:=B) (z:=z) C L h I U F
    (Nat.lt_succ_of_le (Nat.le_max_left _ _))
  have right := valid (B:=B) (z:=w) D R g O V G
    (Nat.lt_succ_of_le (Nat.le_max_right _ _))
  have rightExact := BM4Floor.raised K
  rw [← e] at right rightExact
  have out := PlanAt.transport _ _ _ _ left right (BM4Floor.raised H) rightExact OK
  rw [gridRead u v M h g i j (by rw [X,I]; rfl) (by rw [Y,O]; rfl),X,Y]
  simp only [PlanAt.nested,placed] at out
  simp only [edge,← e]
  refine out.trans ?_
  unfold reads
  refine Eq.trans (BM4Joint.tokenList _ _ _ _).symm ?_
  change s.2 = symbol (lvl p) (BM4Open.rawAt z) at I
  change t.2 = symbol (lvl q) (BM4Open.rawAt w) at O
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [readBack p z B _ _ (floorLe l),readBack q w B _ _ (e ▸ floorLe k)]
  unfold Result
  unfold B cutoff
  rw [← e,I,O]

theorem nameEq (h : s ∈ current r es)
    (Z : Named (BM4Supply.meaning l) (lvl p) s z) (I : BM4Last.step (lvl p) z) :
    s.2 = symbol (lvl p) (BM4Open.rawAt z) := by
  have E : s.2 = (call (l.cut s.1) (lvl p) z).head := Z.head
  rw [(memCurrent.mp h).2,l.top,call,localExact z.good _ _ _ (Nat.le_refl _) z.inside I] at E
  exact E

theorem exitAt {R : RawBody} {i : Nat} (h : i ∈ args (symbol d R).code) :
    atKey (names d R) i ∈ names d R ∧
      (names d R).idxOf (atKey (names d R) i) = i := by
  have m : i < (names d R).length := (BM4Names.full _ i).mp h
  simp only [atKey,List.getElem?_eq_getElem m,Option.getD_some]
  exact ⟨List.getElem_mem m,(places_nd _).idxOf_getElem i m⟩

#print axioms PlanAt.transport
#print axioms recursiveEntry
end BM4Merge
