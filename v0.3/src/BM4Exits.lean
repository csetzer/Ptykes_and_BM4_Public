import BM4Floor

namespace BM4Exits
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Scan BM4Record BM4Balance
variable {r n m b a : Nat} {p q : Spot} {ks ls : List Key}

def entries (ks : List Key) : Row := ks.map Sum.inl
def exitCell (k : Key) := Raw.exit 1 (lev k) k.tail
def extract : Key → Key
  | [_,_,i,j]::t => [i]::[j]::t
  | _ => []

theorem recover (z : Spot) : extract (raw z) = native z := by
  unfold raw
  rw [originalRead (z.v,children z.w z.v) (BM4Rise.complete z.good z.v z.inside)]
  simp [pre,flat,extract,native,key]

theorem decode {xs : List Spot}
    (c : Cuts b r) (H : Together (Denotes (BM4Supply.meaning c) b) (entries ks) xs) :
    (xs.map raw).map extract = ks ∧ ∀ k ∈ ks, lev k < b ∧ [lev k]::k.tail = k := by
  induction ks generalizing xs with
  | nil => cases H; simp
  | cons k ks ih =>
    cases H with
    | @cons _ z _ zs h t =>
      obtain ⟨_,E,L⟩ := h
      change k = native z at E
      subst k
      obtain ⟨D,F⟩ := ih t
      simp only [List.map_cons,recover,D,List.forall_mem_cons]
      exact ⟨trivial,⟨L,rfl⟩,F⟩

theorem emitRow (w : Word) (b : Nat) (f : Forest)
    (H : ∀ k ∈ (BM4Tie.Side.row w f).map extract, lev k < b) :
    emit 1 (BM4Rise.view (level w) (colour w) b f) =
      ((BM4Tie.Side.row w f).map extract).map exitCell := by
  induction f with
  | nil => rfl
  | node v cs rs _ ih =>
    rw [BM4Tie.Side.row,List.map_cons,List.forall_mem_cons] at H
    have e : level w v < b := H.1
    rw [BM4Rise.view,ite_eq_left e,emit,BM4Rise.original,ih H.2]
    simp [BM4Tie.Side.row,BM4Tie.Side.root,BM4Tie.Side.serial,pre,flat,extract,exitCell,lev]

theorem rawBody (c : Cuts (lvl p) r) (B : Built c p (entries ks)) (C : col p = r) :
    BM4Open.rawAt p = .node 0 0 r :: ks.map exitCell ∧
    ∀ k ∈ ks, [lev k]::k.tail = k := by
  obtain ⟨xs,H,E⟩ := B.2.2
  obtain ⟨D,F⟩ := decode c H
  rw [E] at D
  have K := emitRow p.w (lvl p) (children p.w p.v)
    (fun k h => (F k (by rw [← D]; exact h)).1)
  unfold rowAt at D
  rw [D] at K
  have I := BM4Rise.complete p.good p.v p.inside
  have A := BM4Rise.legal p.good p.v _ _ p.inside I.shape I.fits (startAt _ _)
  refine ⟨?_,fun k h => (F k h).2⟩
  rw [BM4Open.rawAt,← exactBody p.good _ p.inside,actual,headForm,
    evaluateNested _ _ _ _ _ A,emit,emit,List.append_nil]
  rw [← C]
  exact congrArg (List.cons _) K

abbrev MapK := Key → BM4Bind.Pt
def pos (d : Nat) (R : RawBody) (u : Nat → Nat) : MapK :=
  fun k => place u (BM4Bind.cut d R k)

structure Data (r : Nat) where
  level : Nat
  c : Cuts level r
  keys : List Key
  f : MapK

namespace Data
variable (x y : Data r)
def es := entries x.keys
def old := BM4Record.prior x.c x.es
def pts := labels x.c x.es
def atKey (s : Bool) (k : Key) : Ref := (s,pt x.c x.es k)
def blk (k : Key) := (env x.c).block k

theorem mem {k} (m : k ∈ x.keys) : k ∈ x.es.flatMap BM4Record.keys :=
  List.mem_flatMap.mpr ⟨.inl k,List.mem_map.mpr ⟨k,m,rfl⟩,by simp [BM4Record.keys]⟩

theorem earlier {k} (m : k ∈ x.keys) (e : x.blk k ≠ r) : Sum.inr k ∈ x.old := by
  change (env x.c).block k ≠ r at e
  simp [old,BM4Record.prior,e]
  exact List.mem_flatMap.mp (x.mem m)

theorem later {k} (m : k ∈ x.keys) (e : x.blk k = r) : k ∈ x.pts :=
  (memLabels _).mpr ⟨x.mem m,e⟩

def Seen (e : Env Prior) (s : Bool) (w : Pair) :=
  (side w s).old = x.old.map e.info

theorem blockAt {s : Bool} {w : Pair} (h : x.Seen (priorEnv x.c) s w)
    {k} (m : k ∈ x.keys) :
    block r w (x.atKey s k) = x.blk k := by
  unfold atKey pt
  split
  · exact Eq.symm (by assumption)
  · rename_i e
    have A := x.earlier m e
    change (descriptor (side w s) (x.old.idxOf (.inr k))).1 / 2 = _
    rw [descriptor,h,List.getElem?_map,atIndexOf A]
    change (2 * x.blk k + 1) / 2 = x.blk k
    omega

structure Grid (w : Pair) : Prop where
  left : x.Seen (priorEnv x.c) false w
  right : y.Seen (priorEnv y.c) true w
  oldGrid : w.lr.earlier = grid (priorEnv x.c).entry x.old y.old
  ptGrid : w.lr.ords = grid BM4Bind.ord (x.pts.map x.f) (y.pts.map y.f)

theorem priorSign {c : Cuts b r} {d : Cuts a r} (E : priorEnv c = priorEnv d)
    (k : Key) : (env c).block k = (env d).block k := by
  have H := congrArg (fun z : Env Prior => (z.info (.inr k)).1) E
  change 2 * (env c).block k + 1 = 2 * (env d).block k + 1 at H
  omega

def Placed (d : Nat) :=
  floor x.c = d ∧ ∀ k, (lev k < d → x.f k = .inl k) ∧
    (d ≤ lev k → ∃ j, x.f k = .inr j)

theorem placed (c : Cuts b r) (ks : List Key) (R : RawBody) (u : Nat → Nat) :
    (Data.mk b c ks (pos (floor c) R u)).Placed (floor c) := by
  refine ⟨rfl,fun k => ⟨?_,?_⟩⟩
  · intro l; simp [pos,BM4Bind.cut,l,place]
  · intro l; simp [pos,BM4Bind.cut,Nat.not_lt.mpr l,place]

theorem ordSign {d : Nat} {w : Pair} (E : priorEnv x.c = priorEnv y.c)
    (X : x.Placed d) (Y : y.Placed d) (D : x.Grid y w)
    {k l} (m : k ∈ x.keys) (o : l ∈ y.keys) :
    (family r w).ord (x.atKey false k) (y.atKey true l) = BM4Bind.ord (x.f k) (y.f l) := by
  simp only [family,x.blockAt D.left m,y.blockAt D.right o]
  have A : x.blk k = r ↔ d ≤ lev k := by rw [← X.1]; exact active _ _
  have B : y.blk l = r ↔ d ≤ lev l := by rw [← Y.1]; exact active _ _
  have U : x.blk k ≤ r := blockBound _ _ _
  have V : y.blk l ≤ r := blockBound _ _ _
  by_cases K : x.blk k = r
  · obtain ⟨i,I⟩ := (X.2 k).2 (A.mp K)
    by_cases J : y.blk l = r
    · rw [K,J,Std.compare_self,Ordering.eq_then]
      change (env x.c).block k = r at K
      change (env y.c).block l = r at J
      simp only [sameOrd,atKey,pt,K,J,↓reduceIte,rect,D.ptGrid]
      exact BM4Expand.gridAt BM4Bind.ord .eq
        (by change _[List.idxOf _ (Data.pts _)]? = _; rw [List.getElem?_map,atIndexOf (x.later m K)]; rfl)
        (by change _[List.idxOf _ (Data.pts _)]? = _; rw [List.getElem?_map,atIndexOf (y.later o J)]; rfl)
    · rw [Nat.compare_eq_gt.mpr (by omega),I,(Y.2 l).1 (by omega)]; rfl
  · rw [(X.2 k).1 (by omega)]
    by_cases J : y.blk l = r
    · obtain ⟨j,L⟩ := (Y.2 l).2 (B.mp J)
      rw [Nat.compare_eq_lt.mpr (by omega),L]; rfl
    rw [(Y.2 l).1 (by omega)]
    cases e : compare (x.blk k) (y.blk l) with
    | lt =>
      have M := Nat.compare_eq_lt.mp e
      rw [blk,priorSign E] at M
      exact (BM4Expand.earlierKey (k:=k) (l:=l) (Nat.lt_of_not_ge fun g =>
        Nat.not_le_of_lt M (BM4Expand.monotone y.c.cut g r))).symm
    | gt =>
      have M := Nat.compare_eq_gt.mp e
      rw [blk,blk,priorSign E] at M
      exact show Ordering.gt = compare k l by
        rw [Std.OrientedOrd.eq_swap (a:=k) (b:=l),BM4Expand.earlierKey
          (Nat.lt_of_not_ge fun g => Nat.not_le_of_lt M (BM4Expand.monotone y.c.cut g r))]
        rfl
    | eq =>
      change (env x.c).block k ≠ r at K
      change (env y.c).block l ≠ r at J
      simp only [Ordering.eq_then,sameOrd,atKey,pt,K,J,↓reduceIte,rect,D.oldGrid]
      exact congrFun (BM4Expand.gridAt (priorEnv x.c).entry (fun _ => .eq)
        (atIndexOf (x.earlier m K)) (atIndexOf (y.earlier o J))) (fun _ _ => .eq)


def out (s : Bool) (k : Key) : Entry Ref Ref := .inl (x.atKey s k)

theorem lex {A B C : Type} (f g : A → B) (p q : A → C) (c : Cmp B) (d : Cmp C)
    (xs ys : List A) (h : ∀ i ∈ xs, ∀ j ∈ ys, c (f i) (g j) = d (p i) (q j)) :
    List.compareLex c (xs.map f) (ys.map g) = List.compareLex d (xs.map p) (ys.map q) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons i xs ih =>
    cases ys with
    | nil => rfl
    | cons j ys =>
      simp only [List.map_cons,List.compareLex_cons_cons]
      rw [h i (by simp) j (by simp),ih ys
        (fun _ z _ t => h _ (List.mem_cons_of_mem _ z) _ (List.mem_cons_of_mem _ t))]

def frameAt (T : Tags) (n : Nat) : Head Prior n BM4Bind.Pt :=
  ⟨T.number (wires x.c x.es),x.old.map id,x.pts.map x.f,[]⟩

theorem expandAt (T : Tags) (w : Pair) (s : Bool)
    (H : (side w s).tag = T.number (wires x.c x.es)) :
    expand T.book w s = x.keys.map (x.out s) := by
  rw [expand,H,T.read,wires,es,entries,List.map_map,List.map_map]; rfl
def ground (n : Nat) (z : Head Prior n BM4Bind.Pt) : Tree Prior (n+1) BM4Bind.Pt := .inr z

theorem compareAt (T : Tags) (n m : Nat) {d : Nat} (E : priorEnv x.c = priorEnv y.c)
    (X : x.Placed d) (Y : y.Placed d) :
    cmp (rules r T.book) (priorEnv x.c) (n+1) (m+1) BM4Bind.ord
      (ground n (x.frameAt T n)) (ground m (y.frameAt T m)) =
    List.compareLex BM4Bind.ord (x.keys.map x.f) (y.keys.map y.f) := by
  let P := rules r T.book
  let e := priorEnv x.c
  let l := x.frameAt T n
  let k := y.frameAt T m
  let w : Pair := ⟨BM4Section.view e l (cross e BM4Bind.ord n n (cmp P e n n (ext BM4Bind.ord)) l l),
    BM4Section.view e k (cross e BM4Bind.ord m m (cmp P e m m (ext BM4Bind.ord)) k k),
    cross e BM4Bind.ord n m (cmp P e n m (ext BM4Bind.ord)) l k,
    cross e BM4Bind.ord m n (cmp P e m n (ext BM4Bind.ord)) k l⟩
  have D : x.Grid y w := by
    refine ⟨?_,?_,?_,rfl⟩
    · change (x.old.map id).map e.info = _; simp [e]
    · change (y.old.map id).map (priorEnv x.c).info = _
      rw [E,List.map_id]
    · change grid _ (x.old.map id) (y.old.map id) = _
      simp [e]
  unfold ground
  rw [cmp]
  change signList (family r w) (expand T.book w false) (expand T.book w true) = _
  rw [x.expandAt T w false rfl,y.expandAt T w true rfl]
  exact lex _ _ _ _ _ _ _ _ (fun _ h _ g => x.ordSign y E X Y D h g)

def term (T : Tags) (n : Nat) := rowTree T x.c x.es ([] : List (Kid n))

theorem moved (T : Tags) (n : Nat) :
    BM4Section.act id (n+1) x.f (x.term T n) = ground n (x.frameAt T n) := by
  simp [ground,term,rowTree,BM4Open.Ground,BM4Section.act,frame,head,frameAt,old,pts]; rfl
end Data

variable {c : Cuts (lvl p) r} {d : Cuts (lvl q) r}
def tree (T : Tags) (c : Cuts b r) (ks : List Key) (n : Nat) :=
  rowTree T c (entries ks) ([] : List (Kid n))

theorem symbolSign (B : Built c p (entries ks)) (C : Built d q (entries ls))
    (h : col p = r) (g : col q = r) (i j : Nat) (u v : Nat → Nat) :
    reads (symbol i (BM4Open.rawAt p)) (symbol j (BM4Open.rawAt q)) (BM4Placement.mat u v) =
    List.compareLex BM4Bind.ord (ks.map (pos i (BM4Open.rawAt p) u))
      (ls.map (pos j (BM4Open.rawAt q) v)) := by
  obtain ⟨R,H⟩ := rawBody c B h
  obtain ⟨S,G⟩ := rawBody d C g
  let f := BM4Bind.encode i (BM4Open.rawAt p)
  let t := BM4Bind.encode j (BM4Open.rawAt q)
  let cmp := BM4Names.sign (fun a z => compare (u a) (v z))
  change List.compareLex cmp ((BM4Open.rawAt p).map (classify i) |>.map _)
    ((BM4Open.rawAt q).map (classify j) |>.map _) = _
  rw [List.map_map,List.map_map]
  change List.compareLex cmp ((BM4Open.rawAt p).map f) ((BM4Open.rawAt q).map t) = _
  conv => lhs; arg 2; rw [R]
  conv => lhs; arg 3; rw [S]
  rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,
    show cmp (f (.node 0 0 r)) (t (.node 0 0 r)) = .eq by
      simp [cmp,f,t,BM4Bind.encode,classify,change,BM4Names.sign,dep,payload],
    Ordering.eq_then,List.map_map,List.map_map]
  apply Data.lex
  intro k m l o
  simp only [Function.comp_apply,cmp,f,t,exitCell,BM4Bind.oneCell,H k m,G l o]
  rfl

theorem correct (T : Tags) (B : Built c p (entries ks)) (C : Built d q (entries ls))
    (h : col p = r) (g : col q = r) (E : priorEnv c = priorEnv d)
    (F : floor c = floor d) (n m : Nat) (u v : Nat → Nat) :
    BM4Placement.bodySign (rules r T.book) (priorEnv c) compare
      (BM4Bind.body (floor c) (BM4Open.rawAt p) (tree T c ks n))
      (BM4Bind.body (floor c) (BM4Open.rawAt q) (tree T d ls m)) u v =
    reads (symbol (floor c) (BM4Open.rawAt p)) (symbol (floor c) (BM4Open.rawAt q))
      (BM4Placement.mat u v) := by
  let X := Data.mk _ c ks (pos (floor c) (BM4Open.rawAt p) u)
  let Y := Data.mk _ d ls (pos (floor c) (BM4Open.rawAt q) v)
  have V : Y.Placed (floor c) := by unfold Y; rw [F]; exact Data.placed ..
  rw [symbolSign B C h g]
  unfold BM4Placement.bodySign BM4Bind.body
  rw [BM4Section.compose,BM4Section.compose]
  have A := X.moved T n
  have D := Y.moved T m
  rw [show (id ∘ id : Prior → Prior) = id from rfl]
  change cmp _ _ _ _ BM4Bind.ord (BM4Section.act id (n+1) X.f (X.term T n))
    (BM4Section.act id (m+1) Y.f (Y.term T m)) = _
  rw [A,D]
  exact X.compareAt Y T n m E (Data.placed ..) V

theorem builtReal (T : Tags) (B : Built c p (entries ks)) (h : col p = r) (n : Nat) :
    Real T r (n+1) p c (tree T c ks n) := by
  refine ⟨h,_,[],B,?_,rfl⟩
  have E : current r (entries ks) = [] := by
    have H : (entries ks).flatMap used = [] := by
      clear B
      induction ks with
      | nil => rfl
      | cons k ks ih => exact ih
    rw [current,H]; rfl
  rw [E]
  exact .nil

theorem passes (T : Tags) (B : Built c p (entries ks)) (C : Built d q (entries ls))
    (h : col p = r) (g : col q = r) (E : priorEnv c = priorEnv d)
    (F : floor c = floor d) (n m : Nat) :
    BM4Floor.testAt T c p q (tree T c ks n) (tree T d ls m) = true := by
  have H := exactSupport (builtReal T B h n)
  have G := exactSupport (builtReal T C g m)
  rw [← F] at G
  have A := (BM4Bind.full 0 H).1
  have D := (BM4Bind.full 0 G).1
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ H] at A
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ G] at D
  apply (BM4Placement.testIff ..).mpr
  exact ⟨fun i z => (BM4Names.full _ i).mp z,fun i z => (BM4Names.full _ i).mp z,
    A,D,fun u v _ _ => correct T B C h g E F n m u v⟩

theorem admittedTree (T : Tags) (B : Built c p (entries ks)) (h : col p = r) (n : Nat) :
    admitted (rules r T.book) (priorEnv c) (n+1) compare (tree T c ks n) := by
  obtain ⟨_,es,zs,D,Z,H⟩ := builtReal T B h n
  change Sum.inr _ = Sum.inr _ at H
  have J := congrArg (fun z : Head Prior n Key => z.kids) (Sum.inr.inj H)
  change [] = zs at J
  subst zs
  change admitted _ _ _ _ (tree _ _ _ _)
  have K : tree T c ks n = rowTree T c es ([] : List (Kid n)) := H
  rw [K]
  refine ⟨fun _ h => False.elim (List.not_mem_nil h),?_,fun _ h => False.elim (List.not_mem_nil h)⟩
  apply BM4Expand.Children.checked D Z
  exact ⟨childCount Z,fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

-- A purely structural sufficient condition on the original word.
def drops (p : Spot) :=
  ∀ i < p.w.length, bottom p.w i = p.v :: bottom p.w p.v → level p.w i < lvl p

def exits (p : Spot) := (rowAt p).map extract

theorem built (p : Spot) (c : Cuts (lvl p) r) (D : drops p) :
    Built c p (entries (exits p)) := by
  have H := BM4Tie.Side.children (BM4Rise.complete p.good p.v p.inside)
  obtain ⟨xs,E,L⟩ := sons p.good H (startAt _ _)
  have V (z) (m : z ∈ xs) : lvl z < lvl p := by
    obtain ⟨e,j⟩ := L z m
    unfold lvl
    rw [e]
    rw [e] at j
    exact D _ (e ▸ z.inside) j
  have W (ys : List Spot) (u : ∀ z ∈ ys, lvl z < lvl p) :
      Together (Denotes (BM4Supply.meaning c) (lvl p)) (entries (ys.map native)) ys := by
    induction ys with
    | nil => exact .nil
    | cons z zs ih =>
      rw [List.forall_mem_cons] at u
      exact .cons ⟨u.1,rfl,u.1⟩ (ih u.2)
  have A : exits p = xs.map native := by
    unfold exits rowAt
    rw [← E,List.map_map]
    exact List.map_congr_left (fun i _ => recover i)
  rw [A]
  have Z := W xs V
  refine ⟨⟨?_,(forestSorted _ Z).mpr ?_⟩,?_,xs,Z,E⟩
  · intro a m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact blockBound _ _ _
  · have U := BM4Tie.Side.orderRow p.good H
    rw [← E] at U
    exact List.pairwise_map.mp U
  · intro a m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    trivial

theorem fromWords (T : Tags) (P : drops p) (Q : drops q)
    (h : col p = r) (g : col q = r) (E : priorEnv c = priorEnv d)
    (F : floor c = floor d) (n m : Nat) :
    let x := tree T c (exits p) n
    let y := tree T d (exits q) m
    admitted (rules r T.book) (priorEnv c) (n+1) compare x ∧
    admitted (rules r T.book) (priorEnv d) (m+1) compare y ∧
    BM4Floor.testAt T c p q x y = true ∧
    cmp (rules r T.book) (priorEnv c) (n+1) (m+1) compare x y =
      compare (BM4Open.nativeSign p) (BM4Open.nativeSign q) := by
  have B := built p c P
  have C := built q d Q
  have K := passes T B C h g E F n m
  have G := exactSupport (builtReal T C g m)
  rw [← F] at G
  exact ⟨admittedTree T B h n,admittedTree T C g m,K,
    BM4Floor.signs (exactSupport (builtReal T B h n)) G K⟩


theorem sameFloor (E : priorEnv c = priorEnv d) : floor c = floor d := by
  have H (i : Nat) : floor c ≤ i ↔ floor d ≤ i := by
    change floor c ≤ lev [[i]] ↔ floor d ≤ lev [[i]]
    rw [← active,← active,Data.priorSign E]
  exact Nat.le_antisymm ((H _).mpr (Nat.le_refl _)) ((H _).mp (Nat.le_refl _))

theorem nativeOrder (T : Tags) (P : drops p) (Q : drops q)
    (h : col p = r) (g : col q = r) (E : priorEnv c = priorEnv d)
    (L : lvl p = lvl q) (n m : Nat) :
    cmp (rules r T.book) (priorEnv c) (n+1) (m+1) compare
      (tree T c (exits p) n) (tree T d (exits q) m) = treeOrder p q := by
  rw [(fromWords T P Q h g E (sameFloor E) n m).2.2.2]
  unfold lvl at L
  rw [BM4Open.nativeSign,BM4Open.nativeSign,normRead,normRead,L,equalBase,← flatRead,← flatRead]
  rfl

theorem plain {es : Row} (k : Key) (B : Built c p (.inl k :: es)) :
    ∃ ks, .inl k :: es = entries ks := by
  have V := (List.pairwise_cons.mp B.1.2).1
  suffices ∃ ks, es = entries ks by
    obtain ⟨ks,rfl⟩ := this
    exact ⟨k::ks,rfl⟩
  clear B
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    rw [List.forall_mem_cons] at V
    obtain ⟨ks,rfl⟩ := ih V.2
    cases a with
    | inl z => exact ⟨z::ks,rfl⟩
    | inr z => exact False.elim (V.1 rfl)

abbrev AppKind := Low Name Key ⊕ High Name Key
def rise : AppKind → Nat
  | .inl _ => 0
  | .inr _ => 1
def name : AppKind → Name
  | .inl a => a.sym
  | .inr a => a.sym

theorem firstNode {a : Low Name Key ⊕ High Name Key} {es : Row}
    (B : Built c p (.inr a :: es)) (C : col p = r) :
    ∃ t, BM4Open.rawAt p = .node 0 0 r :: .node 1 (rise a) (name a).1 :: t := by
  obtain ⟨xs,H,E⟩ := B.2.2
  cases H with
  | @cons _ z _ zs h _ =>
    have L : lvl p ≤ lev (extract (raw z)) := by
      rw [recover]
      change lvl p ≤ lvl z
      cases a with
      | inl _ => exact Nat.le_of_eq h.level.symm
      | inr _ => rw [h.level]; omega
    have W : lev (extract (raw z)) = lvl p + rise a ∧
        lev (extract (raw z)).tail = (name a).1 := by
      rw [recover]
      change lvl z = _ ∧ col z = _
      cases a with
      | inl _ => exact ⟨h.level,h.symbol.colour.symm⟩
      | inr _ => exact ⟨h.level,h.symbol.colour.symm⟩
    unfold rowAt at E
    have I := BM4Rise.complete p.good p.v p.inside
    have A := BM4Rise.legal p.good p.v _ _ p.inside I.shape I.fits (startAt _ _)
    rw [BM4Open.rawAt,← exactBody p.good _ p.inside,actual,headForm,
      evaluateNested _ _ _ _ _ A,emit,emit,List.append_nil]
    cases J : children p.w p.v with
    | nil => rw [J] at E; contradiction
    | node v cs rs =>
      rw [J,BM4Tie.Side.row,List.map_cons] at E
      rw [(List.cons.inj E).1] at L W
      have U : level p.w p.v ≤ level p.w v := L
      rw [BM4Rise.view,ite_eq_right (Nat.not_lt.mpr U),emit,← C]
      change level p.w v = level p.w p.v + rise a ∧ colour p.w v = (name a).1 at W
      rw [W.1,W.2,Nat.add_sub_cancel_left]
      exact ⟨_,rfl⟩

def Leaf (T : Tags) (p : Spot) (c : Cuts (lvl p) r) (n : Nat) (x : Tree Prior (n+1) Key) :=
  ∃ ks, Built c p (entries ks) ∧ x = tree T c ks n

def Node (T : Tags) (p : Spot) (c : Cuts (lvl p) r) (n : Nat) (x : Tree Prior (n+1) Key) :=
  ∃ a es zs, x = rowTree T c (.inr a :: es) zs ∧ Built c p (.inr a :: es) ∧
    ∃ t, BM4Open.rawAt p = .node 0 0 r :: .node 1 (rise a) (name a).1 :: t

theorem form {T : Tags} {x : Tree Prior (n+1) Key} (H : Real T r (n+1) p c x) :
    Leaf T p c n x ∨ Node T p c n x := by
  obtain ⟨C,es,zs,B,Z,rfl⟩ := H
  by_cases K : ∃ ks, es = entries ks
  · obtain ⟨ks,rfl⟩ := K
    have V := childCount Z
    have E : (entries ks).flatMap used = [] := by
      clear B V Z
      induction ks with
      | nil => rfl
      | cons k ks ih => exact ih
    rw [current,E] at V
    have J : zs = [] := List.eq_nil_of_length_eq_zero V
    subst zs
    exact .inl ⟨_,B,rfl⟩
  · cases es with
    | nil => exact False.elim (K ⟨[],rfl⟩)
    | cons a t =>
      cases a with
      | inl k => exact False.elim (K (plain k B))
      | inr z => exact .inr ⟨_,_,_,rfl,B,firstNode B C⟩

theorem mixedRead {R S : RawBody} (M : Matrix) (i j : Nat)
    (A : R = .node 0 0 r :: ks.map exitCell)
    (B : ∃ a b t, S = .node 0 0 r :: .node 1 a b :: t) :
    reads (symbol i R) (symbol j S) M = .lt ∧
    reads (symbol j S) (symbol i R) M = .gt := by
  obtain ⟨a,b,t,rfl⟩ := B
  subst R
  cases ks with
  | nil =>
    simp [List.compareLex_cons_cons,reads,symbol,abstractBody,classify,change,BM4Names.sign,dep,payload]
    exact ⟨rfl,rfl⟩
  | cons k t =>
    by_cases h : lev k < i <;>
      simp [List.compareLex_cons_cons,reads,symbol,abstractBody,classify,change,BM4Names.sign,dep,payload,exitCell,h]

theorem mixedCmp (T : Tags) (e : Env Prior) (r : Nat) (c : Cuts b r) (d : Cuts a r)
    (ks : List Key) (z : Low Name Key ⊕ High Name Key) (es : Row) (zs : List (Kid m))
    (n : Nat) (f g : MapK) :
    let l := BM4Section.act id (n+1) f (tree T c ks n)
    let k := BM4Section.act id (m+1) g (rowTree T d (.inr z :: es) zs)
    let P := rules r T.book
    cmp P e (n+1) (m+1) BM4Bind.ord l k = .lt ∧
    cmp P e (m+1) (n+1) BM4Bind.ord k l = .gt := by
  cases ks <;> cases z <;>
    simp only [tree,rowTree,BM4Open.Ground,head,BM4Section.act,Sum.map_inr,frame,cmp,rules,
      compareHeads,expand,side,BM4Section.view,Bool.false_eq_true,↓reduceIte,T.read,
      wires,entries,List.map_cons,List.map_nil,liftEntry,Sum.map_inl,signList,
      List.compareLex_cons_cons,order,sumCmp] <;> exact ⟨rfl,rfl⟩

variable {T : Tags} {x : Tree Prior (n+1) Key} {y : Tree Prior (m+1) Key}

theorem mixed (h : col p = r) (L : Leaf T p c n x) (N : Node T q d m y)
    (e : Env Prior) (i j : Nat) :
    BM4Placement.correct (rules r T.book) e compare
      (BM4Bind.body i (BM4Open.rawAt p) x) (BM4Bind.body j (BM4Open.rawAt q) y)
      (symbol i (BM4Open.rawAt p)) (symbol j (BM4Open.rawAt q)) ∧
    BM4Placement.correct (rules r T.book) e compare
      (BM4Bind.body j (BM4Open.rawAt q) y) (BM4Bind.body i (BM4Open.rawAt p) x)
      (symbol j (BM4Open.rawAt q)) (symbol i (BM4Open.rawAt p)) := by
  obtain ⟨ks,B,rfl⟩ := L
  obtain ⟨z,es,zs,rfl,_,t,W⟩ := N
  have H : ∃ a b t, BM4Open.rawAt q = .node 0 0 r :: .node 1 a b :: t := ⟨_,_,_,W⟩
  have K := (rawBody _ B h).1
  constructor
  · intro u v _ _
    unfold BM4Placement.bodySign BM4Bind.body
    rw [BM4Section.compose,BM4Section.compose]
    exact (mixedCmp T e r c d ks z es zs n (pos i _ u) (pos j _ v)).1.trans
      (mixedRead _ i j K H).1.symm
  · intro u v _ _
    unfold BM4Placement.bodySign BM4Bind.body
    rw [BM4Section.compose,BM4Section.compose]
    exact (mixedCmp T e r c d ks z es zs n (pos i _ v) (pos j _ u)).2.trans
      (mixedRead _ i j K H).2.symm

theorem reducePair (H : Real T r (n+1) p c x) (G : Real T r (m+1) q d y)
    (E : priorEnv c = priorEnv d)
    (step : Node T p c n x → Node T q d m y → BM4Floor.testAt T c p q x y = true) :
    BM4Floor.testAt T c p q x y = true := by
  have F := sameFloor E
  have A := exactSupport H
  have B := exactSupport G
  rw [← F] at B
  have P := (BM4Floor.oneFloor (rules r T.book) (priorEnv c) A B).mpr
  rcases form H with l|l <;> rcases form G with k|k
  · obtain ⟨ks,U,rfl⟩ := l
    obtain ⟨ls,V,rfl⟩ := k
    exact passes T U V H.1 G.1 E F n m
  · exact P fun i j _ _ => (mixed H.1 l k _ i j).1
  · exact P fun i j _ _ => (mixed G.1 k l _ j i).2
  · exact step l k


def tagSign (z w : AppKind) :=
  (compare (rise z) (rise w)).then (compare (name z).1 (name w).1)

theorem firstRead {R S : RawBody} (M : Matrix) (i j : Nat) (z w : AppKind)
    (A : ∃ t, R = .node 0 0 r :: .node 1 (rise z) (name z).1 :: t)
    (B : ∃ t, S = .node 0 0 r :: .node 1 (rise w) (name w).1 :: t)
    (N : tagSign z w ≠ .eq) :
    reads (symbol i R) (symbol j S) M = tagSign z w := by
  obtain ⟨_,rfl⟩ := A
  obtain ⟨_,rfl⟩ := B
  simp [List.compareLex_cons_cons,reads,symbol,abstractBody,classify,change,
    BM4Names.sign,dep,payload]
  unfold tagSign at N ⊢
  cases e : (compare (rise z) (rise w)).then (compare (name z).1 (name w).1) with
  | eq => contradiction
  | lt | gt => rfl

theorem colourAt {z : AppKind} {es : Row} (B : Built c p (.inr z :: es))
    (W : Pair) (s : Bool)
    (V : (side W s).old = (BM4Record.prior c (.inr z :: es)).map (priorEnv c).info) :
    block r W (s,gen c (.inr z :: es) (name z)) = (name z).1 := by
  have H : name z ∈ (.inr z :: es).flatMap used := by
    cases z <;> simp [name,used]
  unfold gen
  split
  · exact Eq.symm (by assumption)
  · rename_i e
    have m : Sum.inl (name z) ∈ BM4Record.prior c (.inr z :: es) := by
      simp only [BM4Record.prior,List.mem_append,List.mem_map]
      exact .inl ⟨_,by simpa [e] using H,rfl⟩
    simp only [block,descriptor,V,List.getElem?_map,atIndexOf m]
    change (2 * (name z).1) / 2 = _
    omega

def top (c : Cuts b r) (s : Bool) (z : AppKind) (es : Row) :=
  liftEntry (Prod.mk s) (Prod.mk s)
    (liftEntry (gen c (.inr z :: es)) (pt c (.inr z :: es)) (.inr z))

theorem thenNe (i j : Ordering) (h : i ≠ .eq) : i.then j = i := by cases i <;> first | rfl | contradiction

theorem firstOrder {z w : AppKind} {es fs : Row} (W : Pair)
    (B : Built c p (.inr z :: es)) (C : Built d q (.inr w :: fs))
    (V : W.left.old = (BM4Record.prior c (.inr z :: es)).map (priorEnv c).info)
    (U : W.right.old = (BM4Record.prior d (.inr w :: fs)).map (priorEnv d).info)
    (N : tagSign z w ≠ .eq) :
    order (family r W) (top c false z es) (top d true w fs) = tagSign z w := by
  have L := colourAt B W false V
  have R := colourAt C W true U
  cases z <;> cases w <;> try rfl
  all_goals
    simp only [tagSign,rise,Std.compare_self,Ordering.eq_then] at N ⊢
    simp only [name] at L R N ⊢
    simp only [top,liftEntry,Sum.map_inr,Sum.map_inl,order,sumCmp,lowCmp,highCmp,
      evalCmp,raiseHigh,liftApp,family,L,R]
    exact thenNe _ _ N

theorem firstCmp {z w : AppKind} {es fs : Row} (zs : List (Kid n)) (ws : List (Kid m))
    (B : Built c p (.inr z :: es)) (C : Built d q (.inr w :: fs))
    (E : priorEnv c = priorEnv d) (N : tagSign z w ≠ .eq)
    (T : Tags) (f g : MapK) :
    cmp (rules r T.book) (priorEnv c) (n+1) (m+1) BM4Bind.ord
      (BM4Section.act id (n+1) f (rowTree T c (.inr z :: es) zs))
      (BM4Section.act id (m+1) g (rowTree T d (.inr w :: fs) ws)) = tagSign z w := by
  let P := rules r T.book
  let e := priorEnv c
  let l := headMap id n f (head T c (.inr z :: es) zs)
  let k := headMap id m g (head T d (.inr w :: fs) ws)
  let W : Pair := ⟨BM4Section.view e l (cross e BM4Bind.ord n n (cmp P e n n (ext BM4Bind.ord)) l l),
    BM4Section.view e k (cross e BM4Bind.ord m m (cmp P e m m (ext BM4Bind.ord)) k k),
    cross e BM4Bind.ord n m (cmp P e n m (ext BM4Bind.ord)) l k,
    cross e BM4Bind.ord m n (cmp P e m n (ext BM4Bind.ord)) k l⟩
  have H := firstOrder W B C (by simp [W,l,headMap,frame,head,BM4Section.view,e])
    (by simp [W,k,headMap,frame,head,BM4Section.view,e,E]) N
  change cmp P e (n+1) (m+1) BM4Bind.ord (.inr l) (.inr k) = _
  rw [cmp]
  change signList (family r W) (expand T.book W false) (expand T.book W true) = _
  have L : (side W false).tag = T.number (wires c (.inr z :: es)) := rfl
  have R : (side W true).tag = T.number (wires d (.inr w :: fs)) := rfl
  simp only [signList,expand,L,R,T.read,wires,List.map_cons,List.compareLex_cons_cons]
  exact (congrArg (fun o => Ordering.then o _) H).trans (thenNe _ _ N)

def Tied (T : Tags) (p : Spot) (c : Cuts (lvl p) r) (n : Nat) (x : Tree Prior (n+1) Key)
    (q : Spot) (d : Cuts (lvl q) r) (m : Nat) (y : Tree Prior (m+1) Key) :=
  ∃ z w es fs zs ws, x = rowTree T c (.inr z :: es) zs ∧
    y = rowTree T d (.inr w :: fs) ws ∧ Built c p (.inr z :: es) ∧
    Built d q (.inr w :: fs) ∧ tagSign z w = .eq

def Both (T : Tags) (r : Nat) :=
  ∀ {i j p q c d x y}, Real T r (i+1) p c x → Real T r (j+1) q d y →
    priorEnv c = priorEnv d → Tied T p c i x q d j y →
    BM4Floor.testAt T c p q x y = true

theorem reduceTie (A : Both T r) (H : Real T r (n+1) p c x) (G : Real T r (m+1) q d y)
    (E : priorEnv c = priorEnv d) (L : Node T p c n x) (R : Node T q d m y) :
    BM4Floor.testAt T c p q x y = true := by
  obtain ⟨z,es,zs,rfl,B,U⟩ := L
  obtain ⟨w,fs,ws,rfl,C,V⟩ := R
  by_cases N : tagSign z w = .eq
  · exact A H G E ⟨z,w,es,fs,zs,ws,rfl,rfl,B,C,N⟩
  have K := exactSupport G
  rw [← sameFloor E] at K
  apply (BM4Floor.oneFloor _ _ (exactSupport H) K).mpr
  intro i j _ _ u v _ _
  unfold BM4Placement.bodySign BM4Bind.body
  rw [BM4Section.compose,BM4Section.compose]
  exact (firstCmp zs ws B C E N T (pos i _ u) (pos j _ v)).trans
    (firstRead _ i j z w U V N).symm
theorem allPairs (A : Both T r) {x : Tree Prior n Key} {y : Tree Prior m Key}
    (H : Real T r n p c x) (G : Real T r m q d y) (E : priorEnv c = priorEnv d) :
    BM4Floor.testAt T c p q x y = true := by
  cases n with
  | zero => contradiction
  | succ i =>
    cases m with
    | zero => contradiction
    | succ j => exact reducePair H G E (reduceTie A H G E)

theorem tests (A : Both T r) : BM4Floor.Tests T r := by
  constructor
  · intro i a c es zs _ _ p q x y l k X Y _ _ _ _
    have P := BM4Expand.fixedPrior c (lvl p) l
    have Q := BM4Expand.fixedPrior c (lvl q) k
    have U := allPairs A X Y (P.trans Q.symm)
    unfold BM4Floor.testAt at U
    rw [P,stableFloor c (lvl p) l] at U
    exact U
  · intro i a c t p x l H G _ _
    have P := BM4Expand.fixedPrior c (lvl p) l
    have U := allPairs A G H P
    unfold BM4Floor.testAt at U
    rw [P,stableFloor c (lvl p) l] at U
    exact U

theorem transfer (A : Both T r) {x : Tree Prior n Key} {y : Tree Prior m Key}
    (H : Real T r n p c x) (G : Real T r m q d y) (E : priorEnv c = priorEnv d) :
    admitted (rules r T.book) (priorEnv c) n compare x ∧
    admitted (rules r T.book) (priorEnv d) m compare y ∧
    cmp (rules r T.book) (priorEnv c) n m compare x y =
      compare (BM4Open.nativeSign p) (BM4Open.nativeSign q) := by
  have K := exactSupport G
  rw [← sameFloor E] at K
  exact ⟨BM4Floor.admit (tests A) H,BM4Floor.admit (tests A) G,
    BM4Floor.signs (exactSupport H) K (allPairs A H G E)⟩

#print axioms rawBody
#print axioms Data.compareAt
#print axioms correct
#print axioms passes
#print axioms fromWords
#print axioms nativeOrder
#print axioms reducePair
#print axioms transfer
end BM4Exits
