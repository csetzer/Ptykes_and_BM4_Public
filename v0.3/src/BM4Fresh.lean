import BM4Merge
namespace BM4Fresh
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Record BM4Balance BM4Placement BM4Scan BM4Merge
open BM4Stored (reset)
open BM4Bind (ord)
open BM4Joint (argSign)
variable {r n m d a b : Nat} {p q z w : Spot}
variable {l : Cuts (lvl p) r} {k : Cuts (lvl q) r}
  {es fs : Row} {s t : Name} {T : Tags}
  {zs : List (Kid n)} {ws : List (Kid m)}

def Realizes (p q z w : Spot) (d : Nat) (u v f g : MapN) :=
  ∀ i ∈ names (lvl p) (BM4Open.rawAt z), ∀ j ∈ names (lvl q) (BM4Open.rawAt w),
    compare (f ((names (lvl p) (BM4Open.rawAt z)).idxOf i))
      (g ((names (lvl q) (BM4Open.rawAt w)).idxOf j)) =
      argSign (BM4Joint.side p d) (BM4Joint.side q d)
        (fun i j => compare (u i) (v j)) i j

theorem pointSign {u v f g : MapN} {B : Nat}
    (H : (plan p z d u f).Valid B) (G : (plan q w d v g).Valid B)
    (X : Realizes p q z w d u v f g)
    {i j : Key} (I : i ∈ names d (BM4Open.rawAt z)) (J : j ∈ names d (BM4Open.rawAt w)) :
    compare ((plan p z d u f).num B i) ((plan q w d v g).num B j) =
      argSign (BM4Joint.side p d) (BM4Joint.side q d)
        (fun i j => compare (u i) (v j)) i j := by
  obtain ⟨il,id⟩ := (BM4Bind.member ..).mp I
  obtain ⟨jl,jd⟩ := (BM4Bind.member ..).mp J
  obtain ⟨_,x,h,rfl⟩ := exitBelow z il
  obtain ⟨_,y,k,rfl⟩ := exitBelow w jl
  unfold PlanAt.num
  split <;> split
  · rename_i e a
    have V := BM4Stored.oldSign p q d d u v (z:=x) (w:=y)
      (by rw [h];exact e) (by rw [k];exact a)
    simp only [BM4Exits.pos,BM4Bind.cut,ite_eq_right (Nat.not_lt.mpr id),
      ite_eq_right (Nat.not_lt.mpr jd),place,Sum.map_inr] at V
    exact V
  · rename_i e a
    rw [BM4Stored.less _ _ _ (i:=0) (z:=x) (w:=y)
        (by rw [h];exact e) (by rw [k];exact Nat.le_of_not_gt a)]
    exact Nat.compare_eq_lt.mpr (Nat.lt_of_lt_of_le (H.bound _ ⟨I,e⟩) (Nat.le_add_right _ _))
  · rename_i e a
    rw [BM4Stored.greater _ _ _ (i:=0) (z:=x) (w:=y)
        (by rw [h];exact Nat.le_of_not_gt e) (by rw [k];exact a)]
    exact Nat.compare_eq_gt.mpr (Nat.lt_of_lt_of_le (G.bound _ ⟨J,a⟩) (Nat.le_add_right _ _))
  · rename_i e a
    rw [← X _ ((BM4Bind.member ..).mpr ⟨il,Nat.le_of_not_gt e⟩)
      _ ((BM4Bind.member ..).mpr ⟨jl,Nat.le_of_not_gt a⟩)]
    simp [plan,Nat.compare_eq_ite_lt]

theorem sign {u v f g : MapN} {B : Nat}
    (H : (plan p z d u f).Valid B) (G : (plan q w d v g).Valid B)
    (A : Realizes p q z w d u v f g)
    (i : Nat) (U : lvl z = lvl p + i) (V : lvl w = lvl q + i) :
    compare (value p d B u f (symbol (lvl p) (BM4Open.rawAt z)))
      (value q d B v g (symbol (lvl q) (BM4Open.rawAt w))) =
    argSign (BM4Joint.side p d) (BM4Joint.side q d)
      (fun i j => compare (u i) (v j)) (native z) (native w) := by
  let X := reset (BM4Joint.side p d) z
  let Y := reset (BM4Joint.side q d) w
  have K := BM4Joint.factor X Y (fun i j => compare (u i) (v j)) i d
    (BM4Joint.root z) (BM4Joint.root w) (Nat.le_refl _) (Nat.le_refl _) H.lower G.lower
  unfold BM4Joint.argumentTable at K
  rw [BM4Joint.rootSlice X z i rfl rfl U,BM4Joint.rootSlice Y w i rfl rfl V] at K
  rw [← readBack p z B u f H.lower,← readBack q w B v g G.lower,BM4Joint.tokenList,
    BM4Stored.single,← K]
  apply onLists
  intro j hj k hk
  obtain ⟨m,e⟩ := exitAt hj
  obtain ⟨o,a⟩ := exitAt hk
  have L := (plan p z d u f).atRank B m
  have R := (plan q w d v g).atRank B o
  rw [e] at L
  rw [a] at R
  rw [L,R]
  exact pointSign H G A m o

theorem ranked {M : Matrix} (h : BM4Joint.diagram a b M) :
    inc a (rank a b M ∘ Sum.inl) ∧ inc b (rank a b M ∘ Sum.inr) ∧
    ∀ i ∈ domain a b, ∀ j ∈ domain a b, compare (rank a b M i) (rank a b M j) = M i j := by
  obtain ⟨W,H,L,R⟩ := h
  have tr {x y z : List Key} (l : compare x y = .lt) (r : compare y z = .lt) :
      compare x z = .lt := by
    have b := Std.TransOrd.isLE_trans (a:=x) (b:=y) (c:=z)
      (by rw [l];rfl) (by rw [r];rfl)
    cases e : compare x z with
    | lt => rfl
    | gt => rw [e] at b; contradiction
    | eq =>
      obtain rfl := Std.LawfulEqOrd.compare_eq_iff_eq.mp e
      rw [Std.OrientedOrd.eq_swap,l] at r
      contradiction
  have lt (i j : Place) (hi : i ∈ domain a b) (hj : j ∈ domain a b)
      (l : compare (W i) (W j) = .lt) : rank a b M i < rank a b M j := by
    refine countStrict _ _ _ ?_ i hi ?_ ?_
    · intro z hz
      simp only [beq_iff_eq,H z hz i hi,H z hz j hj]
      exact fun e => tr e l
    · simp [H i hi i hi]
    · simp [H i hi j hj,l]
  refine ⟨fun i j l g => lt _ _ (by simp [domain,Nat.lt_trans l g]) (by simp [domain,g])
    (L i j l g),fun i j l g => lt _ _ (by simp [domain,Nat.lt_trans l g]) (by simp [domain,g])
    (R i j l g),?_⟩
  intro i hi j hj
  rw [H i hi j hj]
  cases e : compare (W i) (W j) with
  | lt => exact Nat.compare_eq_lt.mpr (lt i j hi hj e)
  | gt =>
    apply Nat.compare_eq_gt.mpr
    apply lt j i hj hi
    rw [Std.OrientedOrd.eq_swap,e]; rfl
  | eq =>
    apply Std.LawfulEqOrd.compare_eq_iff_eq.mpr
    apply List.countP_congr
    intro z hz
    rw [H z hz i hi,H z hz j hj,Std.LawfulEqOrd.compare_eq_iff_eq.mp e]

theorem freshEntry (law : ChildLaw T r n m)
    (E : priorEnv l = priorEnv k) (C : col p = r) (D : col q = r)
    (L : Built l p es) (R : Built k q fs)
    (Z : Together (Match p l (Real T r n)) zs (current r es))
    (W : Together (Match q k (Real T r m)) ws (current r fs))
    {u v : MapN} (U : inc (count p (floor l)) u) (V : inc (count q (floor k)) v)
    (h : s ∈ current r es) (g : t ∈ current r fs)
    (S : Named (BM4Supply.meaning l) (lvl p) s z) (J : Named (BM4Supply.meaning k) (lvl q) t w)
    (I : BM4Last.step (lvl p) z) (K : BM4Last.step (lvl q) w)
    (i : Nat) (A : lvl z = lvl p + i) (B : lvl w = lvl q + i) (M : Matrix)
    (diag : BM4Joint.diagram s.2.arity t.2.arity M)
    (crossing : ∀ a ∈ args s.2.code, ∀ b ∈ args t.2.code,
      M (.inl a) (.inr b) = argSign (BM4Joint.side p (floor l)) (BM4Joint.side q (floor k))
        (fun i j => compare (u i) (v j))
        (atKey (call (l.cut s.1) (lvl p) z).values a)
        (atKey (call (k.cut t.1) (lvl q) w).values b)) :
    BM4Merge.entry (p:=p) (q:=q) T l k es fs zs ws u v s t M =
      argSign (BM4Joint.side p (floor l)) (BM4Joint.side q (floor k))
        (fun i j => compare (u i) (v j)) (native z) (native w) := by
  obtain ⟨F,G,O⟩ := ranked diag
  have N := nameEq h S I
  have P := nameEq g J K
  let c := cutoff p q (floor l) (floor k) u v
  have X := valid (B:=c) C L h N U F (Nat.lt_succ_of_le (Nat.le_max_left _ _))
  have Y := valid (B:=c) D R g P V G (Nat.lt_succ_of_le (Nat.le_max_right _ _))
  rw [recursiveEntry law E C D L R Z W h g U V M F G]
  have e := BM4Exits.sameFloor E
  rw [← e] at Y
  have Q : Realizes p q z w (floor l) u v (rank s.2.arity t.2.arity M ∘ Sum.inl)
      (rank s.2.arity t.2.arity M ∘ Sum.inr) := by
    rw [(memCurrent.mp h).2,(memCurrent.mp g).2,l.top,k.top,call,call,
      localExact z.good _ _ _ (Nat.le_refl _) z.inside I,
      localExact w.good _ _ _ (Nat.le_refl _) w.inside K,← e,N,P] at crossing
    intro a ha b hb
    have f := List.idxOf_lt_length_iff.mpr ha
    have j := List.idxOf_lt_length_iff.mpr hb
    have t1 : (names (lvl p) (BM4Open.rawAt z)).idxOf a < s.2.arity := by rw [N]; exact f
    have t2 : (names (lvl q) (BM4Open.rawAt w)).idxOf b < t.2.arity := by rw [P]; exact j
    have H := crossing _ ((BM4Names.full _ _).mpr f) _ ((BM4Names.full _ _).mpr j)
    unfold BM4Open.rawAt at f j H
    simp only [atKey,List.getElem?_eq_getElem f,List.getElem?_eq_getElem j,
      Option.getD_some,List.getElem_idxOf] at H
    exact (O _ (by simp [domain,t1]) _ (by simp [domain,t2])).trans H
  have out := sign X Y Q i A B
  change compare (value p (floor l) c u _ s.2) (value q (floor k) c v _ t.2) = _
  rw [← N,← P] at out
  rw [← e]
  exact out

theorem lowEmpty (h : s ∈ current r es)
    (S : Named (BM4Supply.meaning l) (lvl p) s z) (I : lvl z = lvl p) :
    s.2.arity = 0 := by
  rw [nameEq h S (.inl I)]
  change (names (lvl p) (BM4Open.rawAt z)).length = 0
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨m,e⟩ := (BM4Bind.member ..).mp hi
  have := (exitBelow z m).1
  omega

structure FrameAt (T : Tags) (r n : Nat) where
  p : Spot
  l : Cuts (lvl p) r
  es : Row
  zs : List (Kid n)
  u : MapN
  C : col p = r
  L : Built l p es
  Z : Together (Match p l (Real T r n)) zs (current r es)
  U : inc (count p (floor l)) u

namespace FrameAt
variable (x : FrameAt T r n) (y : FrameAt T r m)
def side := BM4Joint.side x.p (floor x.l)
def data := BM4Stored.atSide x.p x.l x.es x.u
def joint := views (p:=x.p) (q:=y.p) T x.l y.l x.es y.es x.zs y.zs x.u y.u

def link (law : ChildLaw T r n m) (E : priorEnv x.l = priorEnv y.l) :
    BM4Stored.Link x.l y.l x.side y.side (fun i j => compare (x.u i) (y.u j))
      x.es y.es (family r (x.joint y)) := by
  have grid : x.data.Grid y.data (x.joint y) := by
    constructor
    · simp [BM4Stored.Data.Seen,joint,views,headMap,frame,head,BM4Section.view,BM4Last.side,
        data,BM4Stored.atSide,BM4Stored.Data.old]
    · simp [BM4Stored.Data.Seen,joint,views,headMap,frame,head,BM4Section.view,BM4Last.side,
        data,BM4Stored.atSide,BM4Stored.Data.old,E]
    · simp [joint,views,rectangle,headMap,frame,head,cross,data,BM4Stored.atSide,BM4Stored.Data.old]
    · rfl
  refine {
    F := x.data.atName false
    G := y.data.atName true
    f := x.data.atKey false
    g := y.data.atKey true
    left := rfl
    right := rfl
    first := rfl
    second := rfl
    envEq := E
    table := fun _ h _ j => BM4Stored.Data.table _ _ grid h j
      (usedBound x.l x.L.1 h) (usedBound y.l y.L.1 j)
    currentCase := ?_
    keys := ?_ }
  · rintro _ m _ o ⟨z,h,rfl⟩ ⟨w,j,rfl⟩
    have t := BM4Stored.positions y.l y.es y.u
    rw [← BM4Exits.sameFloor E] at t
    exact (BM4Stored.Data.ordSign _ _ E (BM4Stored.positions x.l x.es x.u) t grid m o).trans
      (BM4Stored.oldSign x.p y.p _ _ x.u y.u h j)
  · intro s t z w h g S J I K i A B M diag crossing
    apply freshEntry law E x.C y.C x.L y.L x.Z y.Z x.U y.U h g S J I K i A B M _ crossing
    rcases diag with rfl|d
    · rw [lowEmpty h S A,lowEmpty g J B]
      exact ⟨fun _ => [],by simp [domain],by simp,by simp⟩
    · exact d

def sub (W : Pair) (a b : Bool) : Pair :=
  ⟨BM4Last.side W a,BM4Last.side W b,rect W a b,rect W b a⟩
def retag (a b : Bool) (x : Ref) : Ref := (if x.1 then b else a,x.2)

theorem subEmb (r : Nat) (W : Pair) (a b : Bool) :
    Emb (family r (sub W a b)) (family r W) (retag a b) (retag a b) := by
  have v (s : Bool) : BM4Last.side (sub W a b) s = BM4Last.side W (if s then b else a) := by
    cases s <;> rfl
  have c (s t : Bool) :
      rect (sub W a b) s t = rect W (if s then b else a) (if t then b else a) := by
    cases s <;> cases t <;> cases a <;> cases b <;> rfl
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x; simp only [family,arity,retag,v]
  · intro x y M; simp only [family,block,arity,sameGen,retag,v,c]
  · intro x y; simp only [family,block,sameOrd,retag,v,c]
  · intro x; simp only [family,block,retag,v]
  · intro x; simp only [family,block,retag,v]

abbrev Arg := Key ⊕ Low Name Key
def raise (s : Bool) := raiseArgs (x.data.atName s) (x.data.atKey s)
def token (k : Key) := BM4Joint.value x.side x.u k

structure At (i : Arg) (k : Key) : Prop where
  use : ∀ s ∈ usedArg i, s ∈ x.es.flatMap used
  pts : ∀ j ∈ keysArg i, j ∈ x.es.flatMap BM4Record.keys
  represents : ArgAt (BM4Supply.meaning x.l) (lvl x.p) i k

theorem compareArgs (law : ChildLaw T r n m) (E : priorEnv x.l = priorEnv y.l)
    {W : Pair} {a b : Bool} (D : sub W a b = x.joint y)
    {i j : Arg} {k l : Key} (H : x.At i k) (G : y.At j l) :
    highArgs (family r W) (x.raise a i) (y.raise b j) = compare (x.token k) (y.token l) := by
  have emb := subEmb r W a b
  rw [D] at emb
  have L := (x.link y law E).arg H.use G.use H.pts G.pts H.represents G.represents
  have P : highArgs (family r W) (x.raise a i) (y.raise b j) =
      highArgs (family r (x.joint y)) (x.raise false i) (y.raise true j) := by
    have e : carries (highArgs (family r (x.joint y))) (highArgs (family r W))
        (raiseArgs (retag a b) (retag a b)) := by
      rintro (_|_) (_|_) <;> first | rfl | exact emb.ord _ _ | exact lowMap emb _ _
    have f (z : FrameAt T r n) (i : Arg) :
        raiseArgs (retag a b) (retag a b) (z.raise false i) = z.raise a i := by
      cases i with
      | inl => rfl
      | inr i => simp [raise,raiseArgs,liftApp,List.map_map,Function.comp_def,retag,
          BM4Stored.Data.atKey,BM4Stored.Data.atName]
    have g (z : FrameAt T r m) (i : Arg) :
        raiseArgs (retag a b) (retag a b) (z.raise true i) = z.raise b i := by
      cases i with
      | inl => rfl
      | inr i => simp [raise,raiseArgs,liftApp,List.map_map,Function.comp_def,retag,
          BM4Stored.Data.atKey,BM4Stored.Data.atName]
    rw [← f,← g,e _ _]
  rw [P,token,token,BM4Joint.value,BM4Joint.value,BM4Joint.tokenList]
  exact L

theorem scope {i : Arg} {k : Key} (H : x.At i k) {j : Key}
    (m : j ∈ args (BM4Joint.input x.side k)) :
    j ∈ BM4Joint.scope x.side (BM4Joint.root x.p) := by
  have t : j ∈ names (floor x.l) (BM4Joint.rawKey x.side k) := (places_mem _ _).mpr m
  obtain ⟨h,a⟩ := (BM4Bind.member ..).mp t
  have G := (BM4Balance.arg x.l a i k H.represents).mpr h
  have J : j ∈ localKeys x.l x.es := by
    rcases G with g|⟨s,u,e,f⟩
    · exact List.mem_append_left _ ((memLabels ..).mpr ⟨H.pts _ g,(active ..).mpr a⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,memCurrent.mpr ⟨H.use _ u,e⟩,
        List.mem_filter.mpr ⟨f,decide_eq_true a⟩⟩)
  rw [BM4Joint.scope,BM4Joint.rootSlice _ x.p 0 rfl rfl rfl]
  exact (BM4Bind.member ..).mpr ((balance r x.p x.l x.es x.C x.L j).mp J)

theorem origin {i : Arg} {k : Key} (H : x.At i k) : ∃ z, native z = k := by
  cases i with
  | inl i =>
    obtain ⟨_,_,z,_,e⟩ := H.represents
    exact ⟨z,e⟩
  | inr i =>
    obtain ⟨z,_,e⟩ := H.represents
    exact ⟨z,e⟩

theorem internal {i j : Arg} {k l : Key} (H : x.At i k) (G : x.At j l) :
    compare (x.token k) (x.token l) = compare k l := by
  rw [token,token,BM4Joint.value,BM4Joint.value,BM4Joint.tokenList,BM4Joint.placed,
    BM4Joint.placed,BM4Joint.rankedList]
  have N : direct (BM4Joint.input x.side k) (BM4Joint.input x.side l) = compare k l := by
    obtain ⟨p,rfl⟩ := x.origin H
    obtain ⟨q,rfl⟩ := x.origin G
    unfold BM4Joint.input BM4Joint.rawKey
    rw [← finiteTable]
    refine Eq.trans (commonCut x.side.cut _ _) ?_
    rw [BM4Names.packSign _ _ (BM4Joint.markGood _ _ _)
      (BM4Joint.markGood _ _ _),equalBase]
    simp [native,key,BM4Joint.unpack,BM4Joint.unflatFlat,
      flat,List.compare_cons_cons,Ordering.then_assoc]
  refine Eq.trans ?_ N
  apply onLists
  exact fun a h b g => BM4Joint.rootRank x.p (floor x.l) x.u x.U a (x.scope H h) b (x.scope G g)

structure Sequence (s : High Name Key) (z : Spot) : Prop where
  mem : Sum.inr (Sum.inr s) ∈ x.es
  eval : HighAt (BM4Supply.meaning x.l) (lvl x.p) s z

def listAt (s : High Name Key) (z : Spot) :=
  (call (x.l.cut s.sym.1) (lvl x.p) z).values

variable {i j : High Name Key}
theorem atIndexArg (H : x.Sequence i z) (a : Nat) (ha : a < i.sym.2.arity) (b : Bool) :
    ∃ t, (i.vals.map (x.raise b))[a]? = some (x.raise b t) ∧
      x.At t (atKey (x.listAt i z) a) := by
  have o := H.eval.symbol
  have e : i.sym.2 = (call (x.l.cut i.sym.1) (lvl x.p) z).head := o.head
  have f : (x.listAt i z).length = i.sym.2.arity := by
    rw [e]
    exact (callOk z.good _ _ _ o.le z.inside (.inr H.eval.level)).1
  have g : a < (x.listAt i z).length := by rw [f];exact ha
  have q : Together _ i.vals (x.listAt i z) := H.eval.args
  have l : a < i.vals.length := by rw [childCount q];exact g
  have t := atIndex q a
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem g] at t
  cases t with | some h =>
    refine ⟨i.vals[a],by simp [List.getElem?_eq_getElem l],?_,?_,?_⟩
    · exact fun _ u => List.mem_flatMap.mpr ⟨_,H.mem,
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,List.getElem_mem l,u⟩)⟩
    · exact fun _ u => List.mem_flatMap.mpr ⟨_,H.mem,List.mem_flatMap.mpr ⟨_,List.getElem_mem l,u⟩⟩
    · simpa only [atKey,List.getElem?_eq_getElem g,Option.getD_some] using h

def atToken (i : High Name Key) (z : Spot) (a : Nat) :=
  x.token (atKey (x.listAt i z) a)

theorem ordered (H : x.Sequence i z) (a b : Nat) (l : a < b) (g : b < i.sym.2.arity) :
    compare (x.atToken i z a) (x.atToken i z b) = .lt := by
  obtain ⟨_,_,u⟩ := x.atIndexArg H a (Nat.lt_trans l g) false
  obtain ⟨_,_,v⟩ := x.atIndexArg H b g false
  have E := H.eval.symbol
  have f : fits i.sym.2 (x.listAt i z) := by
    rw [show i.sym.2 = (call (x.l.cut i.sym.1) (lvl x.p) z).head from E.head]
    exact callOk z.good _ _ _ E.le z.inside (.inr H.eval.level)
  have hi : b < (x.listAt i z).length := by rw [f.1]; exact g
  have hj := Nat.lt_trans l hi
  rw [atToken,atToken,x.internal u v,atKey,atKey,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  exact List.pairwise_iff_getElem.mp f.2 a b hj hi l

theorem highLaw (law : ChildLaw T r n m) (ll : ChildLaw T r n n) (rr : ChildLaw T r m m)
    (rl : ChildLaw T r m n) (E : priorEnv x.l = priorEnv y.l) :
    (x.link y law E).HighLaw := by
  intro i j z w h g S J _ _
  have H : x.Sequence i z := ⟨h,S⟩
  have G : y.Sequence j w := ⟨g,J⟩
  have left : sub (x.joint y) false false = x.joint x := rfl
  have right : sub (x.joint y) true true = y.joint y := by unfold joint views; rw [E];rfl
  have normal : sub (x.joint y) false true = x.joint y := rfl
  have reverse : sub (x.joint y) true false = y.joint x := by unfold joint views; rw [E];rfl
  refine ⟨Sum.elim (x.atToken i z) (y.atToken j w),?_,x.ordered H,y.ordered G⟩
  intro a ha b hb
  change diagramOf (highArgs (family r (x.joint y)))
    (i.vals.map (x.raise false)) (j.vals.map (y.raise true)) a b = _
  cases a <;> cases b <;> simp only [domain,List.mem_append,List.mem_map,
    List.mem_range,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,exists_eq_right,
    and_false,exists_false,or_false,false_or] at ha hb
  · obtain ⟨_,u,f⟩ := x.atIndexArg H _ ha false
    obtain ⟨_,v,k⟩ := x.atIndexArg H _ hb false
    simp only [diagramOf,entryAt,u,v]
    exact x.compareArgs x ll rfl left f k
  · obtain ⟨_,u,f⟩ := x.atIndexArg H _ ha false
    obtain ⟨_,v,k⟩ := y.atIndexArg G _ hb true
    simp only [diagramOf,entryAt,u,v]
    exact x.compareArgs y law E normal f k
  · obtain ⟨_,u,f⟩ := y.atIndexArg G _ ha true
    obtain ⟨_,v,k⟩ := x.atIndexArg H _ hb false
    simp only [diagramOf,entryAt,u,v]
    exact y.compareArgs x rl E.symm reverse f k
  · obtain ⟨_,u,f⟩ := y.atIndexArg G _ ha true
    obtain ⟨_,v,k⟩ := y.atIndexArg G _ hb true
    simp only [diagramOf,entryAt,u,v]
    exact y.compareArgs y rr rfl right f k
end FrameAt

theorem advance (law : ChildLaw T r n m) (ll : ChildLaw T r n n) (rr : ChildLaw T r m m)
    (rl : ChildLaw T r m n) : ChildLaw T r (n+1) (m+1) := by
  intro p q l k x y H G E
  have F := BM4Exits.sameFloor E
  have A := exactSupport H
  have J := exactSupport G
  rw [← F] at J
  have a := (BM4Bind.full 0 A).1
  have b := (BM4Bind.full 0 J).1
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ A] at a
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ J] at b
  apply (BM4Placement.testIff ..).mpr
  refine ⟨fun i z => (BM4Names.full _ i).mp z,fun i z => (BM4Names.full _ i).mp z,a,b,?_⟩
  obtain ⟨C,es,zs,L,Z,rfl⟩ := H
  obtain ⟨D,fs,ws,R,W,rfl⟩ := G
  intro u v U V
  change inc (count q (floor l)) v at V
  rw [F] at V
  let X : FrameAt T r n := ⟨p,l,es,zs,u,C,L,Z,U⟩
  let Y : FrameAt T r m := ⟨q,k,fs,ws,v,D,R,W,V⟩
  have answer := ((X.link Y law E).row (X.highLaw Y law ll rr rl E) L R).trans
    (BM4Stored.rowRead (C.trans D.symm) (floor l) (floor k) (fun i j => compare (u i) (v j))).symm
  erw [← BM4Stored.expand T (X.joint Y) false X.data rfl,
    ← BM4Stored.expand T (X.joint Y) true Y.data rfl] at answer
  unfold bodySign BM4Bind.body
  rw [compose,compose]
  change cmp (rules r T.book) (priorEnv l) (n+1) (m+1) ord
    (.inr (headMap id n (BM4Exits.pos (floor l) (BM4Open.rawAt p) u) (head T l es zs)))
    (.inr (headMap id m (BM4Exits.pos (floor l) (BM4Open.rawAt q) v) (head T k fs ws))) = _
  rw [cmp]
  simp only [FrameAt.joint,X,Y,views,← F] at answer
  exact answer

theorem allStages (T : Tags) (r n m : Nat) : ChildLaw T r n m := by
  suffices ∀ b i j, i ≤ b → j ≤ b → ChildLaw T r i j from
    @this (max n m) _ _ (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  intro b
  induction b with
  | zero =>
    intro i j h _
    obtain rfl := Nat.eq_zero_of_le_zero h
    intro z w c e x y g
    contradiction
  | succ b ih =>
    intro i j h g
    cases i with
    | zero => intro z w c e x y t; contradiction
    | succ i =>
      cases j with
      | zero => intro z w c e x y _ t; contradiction
      | succ j =>
        have I := Nat.le_of_succ_le_succ h
        have J := Nat.le_of_succ_le_succ g
        exact @advance r i j T (ih _ _ I J) (ih _ _ I I) (ih _ _ J J) (ih _ _ J I)

theorem tied (T : Tags) (r : Nat) : BM4Exits.Both T r := by
  intro i j p q c d x y H G E _
  exact allStages T r _ _ H G E

theorem admission {t : Tree Prior n Key} (H : Real T r n p l t) :
    admitted (rules r T.book) (priorEnv l) n compare t :=
  BM4Floor.admit (BM4Exits.tests (tied T r)) H

theorem comparison {x : Tree Prior n Key} {y : Tree Prior m Key}
    (H : Real T r n p l x) (G : Real T r m q k y) (E : priorEnv l = priorEnv k) :
    cmp (rules r T.book) (priorEnv l) n m compare x y =
      compare (BM4Open.nativeSign p) (BM4Open.nativeSign q) := by
  have D := exactSupport G
  rw [← BM4Exits.sameFloor E] at D
  exact BM4Floor.signs (exactSupport H) D (T:=T) (allStages T r n m H G E)

theorem fromWord (T : Tags) (p : Spot) (l : Cuts (lvl p) r)
    (C : col p = r) (B : ∀ i, i < p.w.length → colour p.w i ≤ r)
    (h : p.w.length - p.v ≤ n) :
    ∃ t, Real T r n p l t ∧ admitted (rules r T.book) (priorEnv l) n compare t := by
  obtain ⟨t,H⟩ := BM4Record.construct T r n p l C B h
  exact ⟨t,H,admission H⟩

-- Both inputs are original columns. No admission, placement,
-- or comparison premise, and no unspecified choice of tags.
theorem pairOfWords (p q : Spot) (l : Cuts (lvl p) r) (k : Cuts (lvl q) r)
    (E : priorEnv l = priorEnv k) (C : col p = r) (D : col q = r)
    (L : ∀ i, i < p.w.length → colour p.w i ≤ r)
    (R : ∀ i, i < q.w.length → colour q.w i ≤ r)
    (a : p.w.length - p.v ≤ n) (b : q.w.length - q.v ≤ m) :
    ∃ x y, Real Coding.tags r n p l x ∧ Real Coding.tags r m q k y ∧
      admitted (rules r Coding.tags.book) (priorEnv l) n compare x ∧
      admitted (rules r Coding.tags.book) (priorEnv k) m compare y ∧
      BM4Floor.testAt Coding.tags l p q x y = true ∧
      cmp (rules r Coding.tags.book) (priorEnv l) n m compare x y =
        compare (BM4Open.nativeSign p) (BM4Open.nativeSign q) := by
  obtain ⟨x,H,A⟩ := fromWord Coding.tags p l C L a
  obtain ⟨y,G,B⟩ := fromWord Coding.tags q k D R b
  exact ⟨x,y,H,G,A,B,allStages _ _ _ _ H G E,comparison H G E⟩

#print axioms pairOfWords

namespace Example
def word : Word := [(0,0,0),(1,1,1),(2,1,1),(3,1,1),(4,0,0)]
theorem acceptedWord : accepted word true = true := by decide +kernel
def root := point acceptedWord (v:=1) (by decide)
def cuts : Cuts (lvl root) 1 := ⟨id,rfl,fun _ _ h _ => h⟩
theorem twoEdges : BM4Stored.Calls word 1 1 2 ∧ BM4Stored.Calls word 1 2 3 := by
  unfold BM4Stored.Calls
  decide +kernel

theorem admittedRoot (T : Tags) :
    ∃ t, Real T 1 4 root cuts t ∧ admitted (rules 1 T.book) (priorEnv cuts) 4 compare t := by
  apply fromWord T root cuts rfl _ (by decide)
  have E : ∀ i : Fin 5, colour word i ≤ 1 := by decide
  exact fun i hi => E ⟨i,hi⟩
end Example
#print axioms Example.admittedRoot

namespace FreshExample
def word : Word := [(0,0,0),(1,1,1),(2,2,1),(3,1,1),(4,0,0)]
theorem acceptedWord : accepted word true = true := by decide +kernel
def root := point acceptedWord (v:=1) (by decide)
def cuts : Cuts (lvl root) 1 := ⟨id,rfl,fun _ _ h _ => h⟩
theorem returns : BM4Stored.Calls word 1 1 2 ∧ BM4Stored.Calls word 1 1 3 ∧
    (nu word 1 2).arity = 1 ∧ (nu word 1 3).arity = 0 ∧
    (names 1 (BM4Open.rawAt root)).length = 0 ∧ (names 0 (BM4Open.rawAt root)).length = 1 := by
  unfold BM4Stored.Calls
  decide +kernel
theorem admittedRoot (T : Tags) :
    ∃ t, Real T 1 4 root cuts t ∧ admitted (rules 1 T.book) (priorEnv cuts) 4 compare t := by
  apply fromWord T root cuts rfl _ (by decide)
  have E : ∀ i : Fin 5, colour word i ≤ 1 := by decide
  exact fun i hi => E ⟨i,hi⟩
end FreshExample

-- A caller chain versus a rising component with a fresh
-- argument. Use different stage bounds on the two sides.
theorem exampleOrder : ∃ x y, Real Coding.tags 1 4 Example.root Example.cuts x ∧
    Real Coding.tags 1 5 FreshExample.root FreshExample.cuts y ∧
    admitted (rules 1 Coding.tags.book) (priorEnv Example.cuts) 4 compare x ∧
    admitted (rules 1 Coding.tags.book) (priorEnv FreshExample.cuts) 5 compare y ∧
    BM4Floor.testAt Coding.tags Example.cuts Example.root FreshExample.root x y = true ∧
    cmp (rules 1 Coding.tags.book) (priorEnv Example.cuts) 4 5 compare x y = .lt := by
  have B : ∀ i : Fin 5, colour Example.word i ≤ 1 := by decide
  have C : ∀ i : Fin 5, colour FreshExample.word i ≤ 1 := by decide
  obtain ⟨x,y,h,g,L,R,V,K⟩ := BM4Fresh.pairOfWords (n:=4) (m:=5)
    Example.root FreshExample.root Example.cuts FreshExample.cuts rfl rfl rfl
    (fun i j => B ⟨i,j⟩) (fun i j => C ⟨i,j⟩) (by decide) (by decide)
  exact ⟨x,y,h,g,L,R,V,K.trans (by decide +kernel)⟩

#print axioms exampleOrder
#print axioms freshEntry
#print axioms FrameAt.highLaw
#print axioms allStages
#print axioms admission
#print axioms comparison
#print axioms fromWord

#print axioms FreshExample.admittedRoot
end BM4Fresh
