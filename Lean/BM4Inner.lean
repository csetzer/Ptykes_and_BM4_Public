import BM4Fresh

namespace BM4Inner
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Record BM4Balance BM4Scan
variable {r n m b u : Nat} {p q : Spot} {T : Tags}

-- Only earlier parameters can be imported through a section.
def early (r d : Nat) : Prior → Prop
  | .inl s => s.1 < r
  | .inr k => lev k < d

theorem earlier {l : Cuts (lvl p) r} {x : Tree Prior n Key}
    (H : Real T r n p l x) :
    covers (early r (floor l)) n (fun _ => True) x := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨_,es,zs,D,Z,rfl⟩ := H
    change (∀ a ∈ BM4Record.prior l es, early r (floor l) a) ∧
      (∀ _ ∈ labels l es, True) ∧
      ∀ z ∈ zs, covers (early r (floor l)) n (skip (fun _ => True)) z.2
    refine ⟨?_,by simp,?_⟩
    · intro a h
      rw [BM4Record.prior,List.mem_append] at h
      rcases h with m|m
      · obtain ⟨s,t,rfl⟩ := List.mem_map.mp m
        obtain ⟨j,f⟩ := List.mem_filter.mp (memDistinct.mp t)
        exact Nat.lt_of_le_of_ne (usedBound l D.1 j) (bne_iff_ne.mp f)
      · obtain ⟨k,t,rfl⟩ := List.mem_map.mp m
        obtain ⟨_,f⟩ := List.mem_filter.mp (memDistinct.mp t)
        exact Nat.lt_of_not_ge (fun h => (bne_iff_ne.mp f) ((active l k).mpr h))
    intro z hz
    obtain ⟨_,_,v,hv,j,x,_,_,_,rfl,R⟩ := memberOfPair Z hz
    have G := ih R
    rw [stableFloor l (lvl (point p.good hv)) j] at G
    have K : skip (fun _ : Key => True) = fun _ => True := by funext a; cases a <;> rfl
    simp only [edge,BM4Bind.body,K,covMap]
    exact G

theorem both {X A : Type} {P : A → Prop} {Q : X → Prop} {x : Tree A n X}
    (a : covers P n (fun _ => True) x) (h : covers (fun _ => True) n Q x) :
    covers P n Q x := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    cases x with
    | inl => exact h
    | inr x =>
      rw [covers] at a h ⊢
      refine ⟨a.1,h.2.1,fun z hz => ih ?_ (h.2.2 z hz)⟩
      have K : skip (fun _ : X => True) = fun _ => True := by funext t; cases t <;> rfl
      rw [← K]
      exact a.2.2 z hz

variable (c : Cuts b r)
def nextCuts : Cuts (b+1) (r+1) where
  cut i := if i ≤ r then c.cut i else b+1
  top := by simp [Nat.not_succ_le_self]
  mono := by
    intro i j ij jr
    have := c.top
    split <;> split
    · exact c.mono i j ij (by assumption)
    · have := c.mono i r (by assumption) (Nat.le_refl _)
      omega
    · omega
    · exact Nat.le_refl _

theorem floorNext : floor (nextCuts c) = b := by simp [floor,nextCuts,c.top]

theorem blocks (k : Key) (h : lev k < b) :
    (env (nextCuts c)).block k = (env c).block k := by
  have E (i) (l : i ≤ r) : locate (nextCuts c).cut (lev k) i = locate c.cut (lev k) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [locate,locate,ih (by omega)]
      simp [nextCuts,show i ≤ r by omega]
  change locate (nextCuts c).cut (lev k) (r+1) = _
  rw [locate,E r (Nat.le_refl _)]
  simp [nextCuts,c.top,Nat.not_le.mpr h,env]

abbrev Old (r b : Nat) := {a // early (r+1) b a}
def restricted : Env (Old r b) where
  info a := (priorEnv c).info a.val
  entry a a' := (priorEnv c).entry a.val a'.val

theorem outer : Same (restricted c) (priorEnv c) Subtype.val :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem inner : Same (restricted c) (priorEnv (nextCuts c)) Subtype.val := by
  refine ⟨?_,fun a b => ?_⟩
  · rintro ⟨s|k,h⟩
    · rfl
    · change (2 * (env (nextCuts c)).block k + 1,0) = (2 * (env c).block k + 1,0)
      rw [blocks c k h]
  · rcases a with ⟨_|_,_⟩ <;> rcases b with ⟨_|_,_⟩ <;> rfl

structure Label where
  z : Spot
  a : Point (env c) r
  represents : LowAt (BM4Supply.meaning c) b a.val z

variable {c}
def keyOf (x : Label c) := native x.z
def ord (x y : Label c) := compare (keyOf x) (keyOf y)

theorem lowOrder : carries (ord (c:=c)) (pointCmp (env c) r) Label.a :=
  fun x y => lowSign (BM4Supply.meaning c) x.represents y.represents

def guarded (w : Word) (u : Nat) (x : Label c) :=
  guard r w u x.a.val.sym

variable (c)
def atRise (l : lvl p = b+1) : Cuts (lvl p) (r+1) :=
  l.symm ▸ nextCuts c

theorem atFloor (l : lvl p = b+1) : floor (atRise c l) = b := by
  have E (a : Nat) (h : a = b+1) : floor (h.symm ▸ nextCuts c : Cuts a (r+1)) = b := by
    subst a; exact floorNext c
  exact E _ l

theorem atPrior (l : lvl p = b+1) : priorEnv (atRise c l) = priorEnv (nextCuts c) := by
  have E (a : Nat) (h : a = b+1) :
      priorEnv (h.symm ▸ nextCuts c : Cuts a (r+1)) = priorEnv (nextCuts c) := by
    subst a; rfl
  exact E _ l

abbrev Core (c : Cuts b r) (n : Nat) := Tree (Old r b) n (Label c)
def source (c : Cuts b r) (x : Core c n) :=
  act Subtype.val n keyOf x
def actual (c : Cuts b r) (x : Core c n) : Section (env c) r n :=
  act Subtype.val n Label.a x

def Represents (T : Tags) (u : Nat) (p : Spot) (n : Nat) (j : Section (env c) r n) :=
  ∃ (l : lvl p = b+1) (x : Core c n),
    Real T (r+1) n p (atRise c l) (source c x) ∧
    BM4Bind.allOf (guarded p.w u) x ∧ j = actual c x

theorem exactKeys (l : lvl p = b+1) {x : Tree Prior n Key}
    (H : Real T (r+1) n p (atRise c l) x) :
    ∀ Q, BM4Bind.allOf Q x ↔ ∀ k ∈ tails b p, Q k := by
  have A := exactSupport H
  rw [atFloor c l] at A
  intro Q
  rw [A Q,BM4Floor.floorNames]
  have E : names b (BM4Open.rawAt p) = tails b p := riseTuple p.good p.v b p.inside l
  rw [E]

theorem liftBody (par : Parent b r u p) (l : lvl p = b+1) {x : Tree Prior n Key}
    (H : Real T (r+1) n p (atRise c l) x) :
    ∃ j, Represents c T u p n j ∧ ∃ y : Core c n, j = actual c y ∧ source c y = x := by
  let G := {z : Label c // guarded p.w u z}
  let f : G → Key := fun z => keyOf z.val
  have F : BM4Bind.allOf (imageOf f) x := by
    apply (exactKeys c l H _).mpr
    intro k m
    obtain ⟨z,L,C,E,V⟩ := tailGuard c par l m
    obtain ⟨a,A,S,Z⟩ := low c C L
    exact ⟨⟨⟨z,⟨a,Z⟩,A⟩,show guard r p.w u a.sym by rw [S];exact V⟩,E⟩
  have K := earlier H
  rw [atFloor c l] at K
  have B := both K F
  have I : imageOf (@Subtype.val Prior (early (r+1) b)) = early (r+1) b := by
    funext y
    exact propext ⟨by rintro ⟨z,rfl⟩;exact z.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩
  rw [← I] at B
  obtain ⟨t,rfl⟩ := (rawImage _ _ _ _).mpr B
  let y : Core c n := act id n (@Subtype.val (Label c) (guarded p.w u)) t
  refine ⟨actual c y,⟨l,y,?_,?_,rfl⟩,y,rfl,by unfold source y; rw [compose];rfl⟩
  · unfold source y
    rw [compose]
    exact H
  · unfold BM4Bind.allOf y
    rw [covMap]
    have V : covers (fun _ : Old r b => True) n (fun _ : G => True) t := by
      have U := (rawImage (id : Old r b → Old r b) n (id : G → G) _).mp
        (show imageOf (act id n (id : G → G)) (act id n (id : G → G) t) from ⟨t,rfl⟩)
      rw [covMap] at U
      simpa [imageOf,Function.comp_def] using U
    have e : guarded p.w u ∘ (@Subtype.val (Label c) (guarded p.w u)) = fun _ => True := by
      funext a;exact propext ⟨fun _ => trivial,fun _ => a.property⟩
    rw [e];exact V

def Jsign (T : Tags) (x : Section (env c) r n) (y : Section (env c) r m) :=
  cmp (rules (r+1) T.book) (priorEnv c) n m (pointCmp (env c) r) x y

theorem certified {j : Section (env c) r n} (H : Represents c T u p n j) :
    valid (rules (r+1) T.book) (env c) r n j ∧
    BM4Bind.allOf (fun a => guard r p.w u a.val.sym) j := by
  obtain ⟨l,x,R,G,rfl⟩ := H
  have B := BM4Fresh.admission R
  rw [atPrior c l] at B
  have L : carries (ord (c:=c)) compare keyOf := fun _ _ => rfl
  have A := (BM4Section.admission _ (inner c) n L x).mp B
  refine ⟨(BM4Section.admission _ (outer c) n lowOrder x).mpr A,?_⟩
  unfold BM4Bind.allOf actual
  rw [covMap]
  exact G

theorem compareJ {v : Nat} {j : Section (env c) r n} {k : Section (env c) r m}
    (H : Represents c T u p n j) (G : Represents c T v q m k) :
    Jsign c T j k = treeOrder p q := by
  obtain ⟨l,x,R,_,rfl⟩ := H
  obtain ⟨e,y,S,_,rfl⟩ := G
  have L : carries (ord (c:=c)) compare keyOf := fun _ _ => rfl
  have B := BM4Fresh.comparison R S ((atPrior c l).trans (atPrior c e).symm)
  rw [atPrior c l] at B
  refine (BM4Section.comparison _ (outer c) n m lowOrder x y).trans
    ((BM4Section.comparison _ (inner c) n m L x y).symm.trans (B.trans ?_))
  unfold BM4Open.nativeSign treeOrder
  unfold lvl at l e
  rw [normRead,normRead,l,e,equalBase,flatRead,flatRead]

#print axioms compareJ

abbrev Item (c : Cuts b r) (n : Nat) := Entry Name Key ⊕ Section (env c) r n

def order (T : Tags) (n m : Nat) : Item c n → Item c m → Ordering
  | .inl a,.inl z => BM4Last.order (env c) a z
  | .inl _,.inr _ => .lt
  | .inr _,.inl _ => .gt
  | .inr a,.inr z => Jsign c T a z

def ItemAt (T : Tags) (u n : Nat) : Item c n → Spot → Prop
  | .inl a,x => Denotes (BM4Supply.meaning c) b a x ∧ BM4Last.legal (env c) r a ∧
      guards r x.w u a
  | .inr j,x => Represents c T u x n j

theorem top {j : Section (env c) r n} (H : Represents c T u p n j) :
    lvl p = b+1 ∧ col p = r+1 := by
  obtain ⟨l,x,R,_⟩ := H
  cases n with
  | zero => contradiction
  | succ n => exact ⟨l,R.1⟩

theorem before {e : Entry Name Key} (D : Denotes (BM4Supply.meaning c) b e p)
    (L : lvl q = b+1) (C : col q = r+1) : treeOrder p q = .lt := by
  rw [treeOrder,← originalKey]
  rcases e with e|e|e
  · exact earlierRoot (Nat.lt_trans D.2.2 (by omega))
  · exact earlierRoot (by rw [D.level,L]; omega)
  · have h : e.sym.1 ≤ r := D.symbol.ok
    have d : e.sym.1 = col p := D.symbol.colour
    rw [rootSign (D.level.trans L.symm) (by omega)]
    exact Nat.compare_eq_lt.mpr (by omega)

theorem itemSign {v : Nat} {s : Item c n} {t : Item c m}
    (H : ItemAt c T u n s p) (G : ItemAt c T v m t q) :
    order c T n m s t = treeOrder p q := by
  cases s <;> cases t
  · exact (entrySign (BM4Supply.meaning c) H.1 G.1).trans (originalKey p q)
  · exact (before c H.1 (top c G).1 (top c G).2).symm
  · have B := before c G.1 (top c H).1 (top c H).2
    unfold treeOrder at B ⊢
    rw [Std.OrientedOrd.eq_swap,B];rfl
  · exact compareJ c H G

def rowSign (T : Tags) (n m : Nat) : List (Item c n) → List (Item c m) → Ordering
  | [],[] => .eq
  | [],_::_ => .lt
  | _::_,[] => .gt
  | a::as,z::zs => (order c T n m a z).then (rowSign T n m as zs)

def RowAt (T : Tags) (n : Nat) (p : Spot) (es : List (Item c n)) :=
  lvl p = b ∧ col p = r ∧ ∃ xs, Together (ItemAt c T p.v n) es xs ∧
    xs.map raw = rowAt p ∧ ∀ z ∈ xs, Son p.w p.v z

theorem sorted {es : List (Item c n)} {xs : List Spot}
    (H : Together (ItemAt c T u n) es xs) :
    es.Pairwise (fun a z => order c T n n a z ≠ .lt) ↔
      xs.Pairwise (fun a z => treeOrder a z ≠ .lt) := by
  have E {a x} (h : ItemAt c T u n a x) {j ys} (k : Together (ItemAt c T u n) j ys) :
      (∀ z ∈ j, order c T n n a z ≠ .lt) ↔ (∀ w ∈ ys, treeOrder x w ≠ .lt) := by
    induction k with
    | nil => simp
    | cons e _ ih =>
      rw [List.forall_mem_cons,List.forall_mem_cons,ih,itemSign c h e]
  induction H with
  | nil => simp
  | cons e t ih => exact List.pairwise_cons.trans ((and_congr (E e t) ih).trans
      (List.pairwise_cons (R:=fun a z => treeOrder a z ≠ .lt)).symm)

def regular (T : Tags) (n : Nat) : Item c n → Prop
  | .inl a => BM4Last.legal (env c) r a
  | .inr j => valid (rules (r+1) T.book) (env c) r n j

def checked (T : Tags) (n : Nat) (es : List (Item c n)) :=
  (∀ a ∈ es, regular c T n a) ∧ es.Pairwise (fun i j => order c T n n i j ≠ .lt)

theorem legalRow {es : List (Item c n)} (H : RowAt c T n p es) : checked c T n es := by
  obtain ⟨_,_,xs,K,E,_⟩ := H
  constructor
  · intro a ha
    obtain ⟨z,_,L⟩ := memberOfPair K ha
    cases a with
    | inl a => exact L.2.1
    | inr j => exact (certified c L).1
  · apply (sorted c K).mpr
    have B := BM4Tie.Side.orderRow p.good (BM4Tie.Side.children (complete p.good p.v p.inside))
    unfold rowAt at E
    rw [← E] at B
    exact List.pairwise_map.mp B

theorem compareRows {es : List (Item c n)} {fs : List (Item c m)}
    (H : RowAt c T n p es) (G : RowAt c T m q fs) :
    rowSign c T n m es fs = treeOrder p q := by
  obtain ⟨a,i,xs,A,E,aa⟩ := H
  obtain ⟨b,j,ys,B,F,bb⟩ := G
  have O : compare (rowAt p) (rowAt q) = treeOrder p q := by
    rw [treeOrder,← originalKey]
    have V := BM4Tie.Side.forestSign p.w q.w (children p.w p.v) (children q.w q.v)
      1 [] [] (by intro i j m; contradiction) (by intro i j m; contradiction)
    have L := a.trans b.symm
    have D := i.trans j.symm
    unfold lvl at L
    unfold col at D
    simp [BM4Tie.Side.serial,flat] at V
    simp [native,key,L,D,rowAt,V]
  rw [← O,← E,← F]
  clear E F aa bb
  induction A generalizing fs ys with
  | nil => cases B <;> rfl
  | cons h _ ih =>
    cases B with
    | nil => rfl
    | cons g k =>
      rw [rowSign,List.map_cons,List.map_cons,List.compare_cons_cons,itemSign c h g,ih _ k]
      rfl

theorem sameStage (T : Tags) (es fs : List (Item c n)) :
    rowSign c T n n es fs = List.compareLex (order c T n n) es fs := by
  induction es generalizing fs with
  | nil => cases fs <;> rfl
  | cons a es ih =>
    cases fs with
    | nil => rfl
    | cons z fs => rw [rowSign,List.compareLex_cons_cons,ih]

#print axioms compareRows

-- Parameter tests pass unchanged through the two interpretations.
theorem trace (x : Core c n) (R : Prior → Prop) :
    covers R n (fun _ => True) (actual c x) ↔
      covers R n (fun _ => True) (source c x) := by
  rw [actual,source,covMap,covMap];rfl

theorem returnSupport (l : lvl p = b+1) (x : Core c n)
    (H : Real T (r+1) n p (atRise c l) (source c x)) (Q : Key → Prop) :
    BM4Bind.allOf (Q ∘ keyOf) x ↔ ∀ k ∈ tails b p, Q k := by
  rw [← exactKeys c l H Q]
  unfold BM4Bind.allOf source
  rw [covMap];rfl

namespace Example
def word : Word := [(0,0,0),(1,1,1),(2,2,0),(3,1,0)]
theorem good : accepted word true = true := by decide +kernel
def spot (i : Nat) (h : i < word.length) := point good h
def up := spot 1 (by decide)
def highNode := spot 2 (by decide)
def back := spot 3 (by decide)
def outerCuts : Cuts 0 0 := ⟨id,rfl,fun _ _ h _ => h⟩
def cuts := atRise (p:=up) outerCuts rfl
def lo : Low Name Key := ⟨sym cuts back,[]⟩
def hi : High Name Key := ⟨sym cuts highNode,[.inr lo]⟩
def row : Row := [.inr (.inr hi)]

theorem supplied : Built cuts up row := by
  refine ⟨⟨?_,by simp [row]⟩,?_,[highNode],.cons ?_ .nil,rfl⟩
  · simp only [row,List.forall_mem_singleton]
    change highOk (env cuts) 1 hi
    refine ⟨Nat.zero_le _,⟨by decide +kernel,by simp [hi]⟩,?_⟩
    simp only [hi,List.forall_mem_singleton]
    exact ⟨Nat.zero_le _,⟨by decide +kernel,.nil⟩,by simp [lo]⟩
  · simp only [row,List.forall_mem_singleton,guards,hi,List.forall_mem_singleton]
    exact ⟨fun h => False.elim (Nat.zero_ne_one h),fun h => False.elim (Nat.zero_ne_one h)⟩
  · refine ⟨rfl,named cuts (x:=highNode) (Nat.zero_le _),?_⟩
    change Together (ArgAt (BM4Supply.meaning cuts) 1) hi.vals (localCall word 0 1 2).values
    rw [show (localCall word 0 1 2).values = [native back] by decide +kernel]
    refine .cons ⟨back,⟨rfl,named cuts (x:=back) (Nat.zero_le _),?_⟩,rfl⟩ .nil
    change Together _ [] (localCall word 0 1 3).values
    rw [show (localCall word 0 1 3).values = [] by decide +kernel]
    exact .nil

def port (v : Nat) : Prior := .inl (0,nu word 0 v)

theorem priorList : BM4Record.prior cuts row = [port 2,port 3] ∨
    BM4Record.prior cuts row = [port 3,port 2] := by decide +kernel

theorem hidden (T : Tags) :
    ∃ j, Represents outerCuts T 0 up 1 j ∧
      valid (rules 1 T.book) (env outerCuts) 0 1 j ∧
      BM4Bind.allOf (fun _ => False) j ∧
      ∀ R, covers R 1 (fun _ => True) j ↔ R (port 2) ∧ R (port 3) := by
  have P : Parent 0 0 0 up := ⟨rfl,rfl,rfl⟩
  have U : BM4Stored.stored 1 row := by
    simp [BM4Stored.stored,row,used,hi,usedArg]
    decide +kernel
  have H := BM4Stored.real T 0 supplied U (show col up = 1 from rfl)
  obtain ⟨j,G,y,Y,X⟩ := liftBody outerCuts P rfl H
  refine ⟨j,G,(certified _ G).1,?_⟩
  obtain ⟨l,x,R,_,rfl⟩ := G
  constructor
  · have N := (returnSupport _ l x R (fun _ => False)).mpr
      (by rw [show tails 0 up = [] by decide +kernel];simp)
    unfold BM4Bind.allOf actual
    rw [covMap]
    exact N
  · intro Q
    rw [Y,trace,X]
    rcases priorList with L|L <;> simp [BM4Stored.term,rowTree,BM4Open.Ground,covers,head,L,and_comm]

theorem directCalls :
    caller word 2 = some 0 ∧ caller word 3 = some 0 ∧
    (nu word 0 2).arity = 1 ∧ (nu word 0 3).arity = 0 ∧
    passes (nu word 0 2) (nu word 0 0) = true ∧
    passes (nu word 0 3) (nu word 0 0) = true := by decide +kernel

theorem beyondOne : ¬BM4Supply.guard 0 word 0 (0,nu word 0 2) := by
  intro H
  obtain ⟨_,v,_,h,_,step,call,E⟩ := H rfl
  have K : ∀ i : Fin 4, caller word i = some 0 →
      (level word i = level word 0 ∨ level word i = level word 0 + 1) →
      nu word 0 2 ≠ nu word 0 i := by decide +kernel
  exact K ⟨v,h⟩ call step E

#print axioms hidden
#print axioms beyondOne
end Example
end BM4Inner
