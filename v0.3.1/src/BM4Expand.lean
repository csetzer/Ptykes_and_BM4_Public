import BM4Balance

namespace BM4Expand
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Scan BM4Record BM4Balance
variable {b r n : Nat} {c : Cuts b r} {es : Row} {p : Spot}

-- Only the used places have to be interpreted.
structure Layout (c : Cuts b r) (es : Row) (q : Family Ref Ref) where
  d : Meaning q
  F : Name → Ref
  G : Key → Ref
  cuts : d.cut = c.cut
  symb : ∀ s ∈ es.flatMap used,
    d.gen (F s) ∧ d.name (F s) = s.2 ∧ q.gen (F s) = s.1 ∧ q.tab.arity (F s) = s.2.arity
  key : ∀ k ∈ es.flatMap keys,
    d.label (G k) ∧ d.old (G k) = k ∧ q.block (G k) = (env c).block k

theorem along {A B D : Type} {R : A → B → Prop} {S : D → B → Prop}
    {xs ys} (H : Together R xs ys) (f : A → D)
    (h : ∀ x ∈ xs, ∀ y, R x y → S (f x) y) : Together S (xs.map f) ys := by
  induction H with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h _ (by simp) _ a) (ih fun x m => h x (by simp [m]))

namespace Layout
variable {q : Family Ref Ref} (L : Layout c es q)

theorem namedAt {s x} (m : s ∈ es.flatMap used)
    (h : Named (BM4Supply.meaning c) b s x) : Named L.d b (L.F s) x := by
  obtain ⟨g,e,t,_⟩ := L.symb _ m
  refine ⟨g,?_,t.trans h.colour,?_⟩
  · rw [L.cuts,t]; exact h.le
  · rw [e,L.cuts,t]; exact h.head

theorem oldAt {k x} (m : k ∈ es.flatMap keys)
    (h : OldAt (BM4Supply.meaning c) b k x) : OldAt L.d b (L.G k) x :=
  ⟨(L.key _ m).1,(L.key _ m).2.1.trans h.2.1,h.2.2⟩

theorem delay {s k} (u : s ∈ es.flatMap used) (m : k ∈ es.flatMap keys)
    (h : later (env c) r s k) : later q r (L.F s) (L.G k) := by
  unfold later
  rw [(L.symb _ u).2.2.1,(L.key _ m).2.2]
  exact h

theorem lower {a : Low Name Key} {x} (u : a.sym ∈ es.flatMap used)
    (m : ∀ k ∈ a.vals, k ∈ es.flatMap keys)
    (h : LowAt (BM4Supply.meaning c) b a x) (v : lowOk (env c) r a) :
    LowAt L.d b (liftApp L.F L.G a) x ∧ lowOk q r (liftApp L.F L.G a) := by
  obtain ⟨_,_,t,z⟩ := L.symb _ u
  have E := along (S:=OldAt L.d b) h.args L.G fun k j _ => L.oldAt (m k j)
  have f : fits a.sym.2 (call (c.cut a.sym.1) b x).values := by
    have H : a.sym.2 = (call (c.cut a.sym.1) b x).head := h.symbol.head
    rw [H]
    exact callOk x.good _ b x.v h.symbol.le x.inside (.inl h.level)
  refine ⟨⟨h.level,L.namedAt u h.symbol,?_⟩,?_,?_,?_⟩
  · simp only [liftApp,L.cuts,t]; exact E
  · rw [show (liftApp L.F L.G a).sym = L.F a.sym from rfl,t]; exact v.1
  · simp only [okApp,liftApp,z]; exact okTransfer (R:=OldAt L.d b) (cmp:=q.ord) (oldSign L.d) E _ f
  · simp only [liftApp,List.forall_mem_map]
    exact fun k j => L.delay u (m k j) (v.2.2 k j)

theorem transfer {a : Entry Name Key} {x} (m : a ∈ es)
    (h : Denotes (BM4Supply.meaning c) b a x) (v : legal (env c) r a) :
    Denotes L.d b (liftEntry L.F L.G a) x ∧ legal q r (liftEntry L.F L.G a) := by
  have U : ∀ s ∈ used a, s ∈ es.flatMap used :=
    fun _ j => List.mem_flatMap.mpr ⟨_,m,j⟩
  have K : ∀ k ∈ keys a, k ∈ es.flatMap keys :=
    fun _ j => List.mem_flatMap.mpr ⟨_,m,j⟩
  rcases a with k|l|a
  · obtain ⟨g,e,t⟩ := L.key k (K _ (by simp [keys]))
    exact ⟨⟨g,e.trans h.2.1,h.2.2⟩,Nat.le_trans (Nat.le_of_eq t) v⟩
  · exact L.lower (U _ (by simp [used])) K h v
  change HighAt _ _ a x at h
  change highOk _ _ a at v
  have u := U a.sym (by simp [used])
  obtain ⟨_,_,t,z⟩ := L.symb _ u
  have A (i) (j : i ∈ a.vals) (k) (e : ArgAt (BM4Supply.meaning c) b i k) :
      ArgAt L.d b (raiseArgs L.F L.G i) k ∧
      argOk q r (L.F a.sym) (raiseArgs L.F L.G i) := by
    have V := v.2.2 _ j
    cases i with
    | inl y =>
      have M := K y (List.mem_flatMap.mpr ⟨_,j,by simp [keysArg]⟩)
      exact ⟨L.oldAt M e,L.delay u M V⟩
    | inr y =>
      obtain ⟨s,w,rfl⟩ := e
      have M := U y.sym (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,j,by simp [usedArg]⟩))
      obtain ⟨D,O⟩ := L.lower M (fun _ J => K _ (List.mem_flatMap.mpr ⟨_,j,J⟩)) w V
      exact ⟨⟨s,D,rfl⟩,O⟩
  have E := along (S:=ArgAt L.d b) h.args (raiseArgs L.F L.G)
    fun i j k e => (A i j k e).1
  have f : fits a.sym.2 (call (c.cut a.sym.1) b x).values := by
    have H : a.sym.2 = (call (c.cut a.sym.1) b x).head := h.symbol.head
    rw [H]
    exact callOk x.good _ b x.v h.symbol.le x.inside (.inr h.level)
  change HighAt L.d b (raiseHigh L.F L.G a) x ∧ highOk q r (raiseHigh L.F L.G a)
  refine ⟨⟨h.level,L.namedAt u h.symbol,?_⟩,?_,?_,?_⟩
  · simp only [raiseHigh,liftApp,L.cuts,t]; exact E
  · simp only [raiseHigh,liftApp,t]; exact v.1
  · simp only [okApp,raiseHigh,liftApp,z]; exact okTransfer (R:=ArgAt L.d b) (cmp:=highArgs q) (argSign L.d) E _ f
  · simp only [raiseHigh,liftApp,List.forall_mem_map]
    intro i j
    obtain ⟨k,_,e⟩ := memberOfPair h.args j
    exact (A i j k e).2

theorem row (B : Built c p es) :
    allowed q r (es.map (liftEntry L.F L.G)) ∧
    ∃ xs, Together (Denotes L.d b) (es.map (liftEntry L.F L.G)) xs ∧ xs.map raw = rowAt p := by
  obtain ⟨xs,H,E⟩ := B.2.2
  have D := along (S:=Denotes L.d b) H (liftEntry L.F L.G)
    fun a j _ h => (L.transfer j h (B.1.1 a j)).1
  refine ⟨⟨?_,(forestSorted L.d D).mpr ((forestSorted _ H).mp B.1.2)⟩,xs,D,E⟩
  rw [List.forall_mem_map]
  intro a j
  obtain ⟨_,_,h⟩ := memberOfPair H j
  exact (L.transfer j h (B.1.1 a j)).2
end Layout

theorem earlierKey {k l : Key} (h : lev k < lev l) : compare k l = .lt := by
  match l with
  | [] | []::_ => simp [lev] at h
  | (j::_)::_ =>
    match k with
    | [] => rfl
    | []::_ => rw [List.compare_cons_cons]; rfl
    | (i::_)::_ =>
      simp only [List.compare_cons_cons,Nat.compare_eq_lt.mpr (show i < j from h)]
      rfl

theorem monotone (a : Nat → Nat) {i j : Nat} (h : i ≤ j) (r : Nat) :
    locate a i r ≤ locate a j r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    simp only [locate]
    have := blockBound a i r
    split <;> split <;> omega

theorem gridAt {X Y D : Type} (f : X → Y → D) (d : D)
    {xs : List X} {ys : List Y} {x y i j} (h : xs[i]? = some x) (g : ys[j]? = some y) :
    lookup (grid f xs ys) i j d = f x y := by
  simp [lookup,grid,h,g]

variable (T : Tags) (c : Cuts b r) (es : Row) (zs : List (Kid n))
def viewOf := inspect (rules r T.book) (priorEnv c) (head T c es zs)
def frame := selfPair (viewOf T c es zs)
def G (k : Key) : Ref := (false,pt c es k)
def F (s : Name) : Ref := (false,gen c es s)

theorem sizes (h : zs.length = (current r es).length) :
    Sizes c es (viewOf T c es zs) :=
  ⟨rfl,(List.length_map Prod.fst).trans h,by simp [viewOf,inspect,head,BM4Section.view,cross,grid]⟩

theorem pointInfo (h : zs.length = (current r es).length) {k} (m : k ∈ es.flatMap keys) :
    block r (frame T c es zs) (G c es k) = (env c).block k := by
  unfold G pt
  split
  · exact Eq.symm (by assumption)
  · rename_i e
    have H : Sum.inr k ∈ BM4Record.prior c es := by simp [BM4Record.prior,e]; exact List.mem_flatMap.mp m
    change (descriptor (viewOf T c es zs) _).1 / 2 = _
    rw [desc (sizes T c es zs h) H]
    change (2 * (env c).block k + 1) / 2 = _
    omega

theorem points (h : zs.length = (current r es).length) {k l}
    (m : k ∈ es.flatMap keys) (o : l ∈ es.flatMap keys) :
    (family r (frame T c es zs)).ord (G c es k) (G c es l) = compare k l := by
  simp only [family,pointInfo T c es zs h m,pointInfo T c es zs h o]
  cases e : compare ((env c).block k) ((env c).block l) with
  | lt =>
    have a := Nat.compare_eq_lt.mp e
    exact (earlierKey (k:=k) (l:=l) (Nat.lt_of_not_ge fun g =>
      Nat.not_le_of_lt a (monotone c.cut g r))).symm
  | gt =>
    have a := Nat.compare_eq_gt.mp e
    rw [Std.OrientedOrd.eq_swap (a:=k) (b:=l),earlierKey (k:=l) (l:=k)
      (Nat.lt_of_not_ge fun g => Nat.not_le_of_lt a (monotone c.cut g r))]
    rfl
  | eq =>
    have E := Std.LawfulEqOrd.compare_eq_iff_eq.mp e
    unfold G pt
    rw [E]
    split
    · rename_i t
      exact gridAt compare .eq (atIndexOf ((memLabels c).mpr ⟨m,E.trans t⟩))
        (atIndexOf ((memLabels c).mpr ⟨o,t⟩))
    · rename_i t
      have A : Sum.inr k ∈ BM4Record.prior c es := by
        simp [BM4Record.prior,E,t]; exact List.mem_flatMap.mp m
      have B : Sum.inr l ∈ BM4Record.prior c es := by
        simp [BM4Record.prior,t]; exact List.mem_flatMap.mp o
      exact congrFun (gridAt (priorEnv c).entry (fun _ => .eq) (atIndexOf A) (atIndexOf B))
        (fun _ _ => .eq)


variable {T c es zs}
structure Children (T : Tags) (c : Cuts b r) (es : Row) (zs : List (Kid n)) : Prop where
  size : zs.length = (current r es).length
  width : ∀ i (h : i < zs.length) (g : i < (current r es).length),
    zs[i].1 = (current r es)[i].2.arity
  agree : ∀ i j (hi : i < zs.length) (hj : j < zs.length)
    (u : i < (current r es).length) (v : j < (current r es).length)
    (f g : Nat → Nat), inc (current r es)[i].2.arity f → inc (current r es)[j].2.arity g →
    BM4Placement.bodySign (rules r T.book) (priorEnv c) compare zs[i].2 zs[j].2 f g =
      reads (current r es)[i].2 (current r es)[j].2 (BM4Placement.mat f g)

namespace Children
variable (C : Children T c es zs)
include C

theorem info {s} (m : s ∈ es.flatMap used) :
    block r (frame T c es zs) (F c es s) = s.1 ∧
    arity (frame T c es zs) (F c es s) = s.2.arity := by
  unfold F gen
  split
  · rename_i e
    have H := (memCurrent (es:=es)).mpr ⟨m,e⟩
    have i := List.idxOf_lt_length_iff.mpr H
    have j : (current r es).idxOf s < zs.length := by rw [C.size]; exact i
    refine ⟨e.symm,?_⟩
    change ((zs.map Prod.fst)[(current r es).idxOf s]?).getD 0 = _
    rw [List.getElem?_map,List.getElem?_eq_getElem j,Option.map_some,Option.getD_some,
      C.width _ j i,List.getElem_idxOf i]
  · rename_i e
    have H : Sum.inl s ∈ BM4Record.prior c es := by simp [BM4Record.prior,e]; exact List.mem_flatMap.mp m
    change (descriptor (viewOf T c es zs) _).1 / 2 = _ ∧
      (descriptor (viewOf T c es zs) _).2 = _
    rw [desc (sizes T c es zs C.size) H]
    exact ⟨show (2 * s.1) / 2 = s.1 by omega,rfl⟩

theorem sign {s t} (m : s ∈ es.flatMap used) (o : t ∈ es.flatMap used)
    (E : s.1 = t.1) (xs ys) (l : fits s.2 xs) (k : fits t.2 ys) :
    let M := diagramOf compare xs ys
    let a := (family r (frame T c es zs)).tab.entry (F c es s) (F c es t) M
    a = reads s.2 t.2 M ∨ a = reads s.2 t.2 (numbered s.2.arity t.2.arity M) := by
  simp only [family,(C.info m).1,(C.info o).1,E,Std.compare_self,Ordering.eq_then]
  by_cases e : t.1 = r
  · right
    have A := (memCurrent (es:=es)).mpr ⟨m,E.trans e⟩
    have B := (memCurrent (es:=es)).mpr ⟨o,e⟩
    have i := List.idxOf_lt_length_iff.mpr A
    have j := List.idxOf_lt_length_iff.mpr B
    have u : (current r es).idxOf s < zs.length := by rw [C.size]; exact i
    have v : (current r es).idxOf t < zs.length := by rw [C.size]; exact j
    let R := rank s.2.arity t.2.arity (diagramOf compare xs ys)
    have H := C.agree _ _ u v i j (R ∘ Sum.inl) (R ∘ Sum.inr)
    rw [List.getElem_idxOf i,List.getElem_idxOf j] at H
    have I := ranksIncrease l k
    have D := H I.1 I.2
    have M : BM4Placement.mat (R ∘ Sum.inl) (R ∘ Sum.inr) =
        numbered s.2.arity t.2.arity (diagramOf compare xs ys) := by
      funext a b; cases a <;> cases b <;> rfl
    rw [M] at D
    simp only [sameGen,(C.info m).2,(C.info o).2]
    simp only [F,gen,E,e,↓reduceIte,rect,frame,selfPair,viewOf,inspect,
      BM4Section.view,cross,head]
    rw [BM4Placement.gridLookup _ _ _ _ _ _ u v]
    exact D
  · left
    have A : Sum.inl s ∈ BM4Record.prior c es := by
      simp [BM4Record.prior,E,e]; exact List.mem_flatMap.mp m
    have B : Sum.inl t ∈ BM4Record.prior c es := by
      simp [BM4Record.prior,e]; exact List.mem_flatMap.mp o
    simp only [F,gen,E,e,↓reduceIte]
    have H := congrFun (gridAt (priorEnv c).entry (fun _ => .eq) (atIndexOf A) (atIndexOf B))
      (diagramOf compare xs ys)
    change lookup (grid (priorEnv c).entry _ _) _ _ _ _ = _
    refine H.trans ?_
    simp [priorEnv,BM4Section.prior,env,E]


def semantics (C : Children T c es zs) : Meaning (family r (frame T c es zs)) where
  old := fun i => backP c es i.2
  name := fun i => (backG c es i.2).2
  cut := c.cut
  label := fun i => ∃ k ∈ es.flatMap keys, i = G c es k
  gen := fun i => ∃ s ∈ es.flatMap used, i = F c es s
  ord := by
    rintro _ _ ⟨k,m,rfl⟩ ⟨l,o,rfl⟩
    rw [points T c es zs C.size m o]
    simp only [G,backPt c m,backPt c o]
  tag := by
    intro s t e M
    change block r (frame T c es zs) s ≠ block r (frame T c es zs) t at e
    simp only [family]
    cases a : compare (block r (frame T c es zs) s) (block r (frame T c es zs) t) with
    | gt | lt => rfl
    | eq => exact False.elim (e (Std.LawfulEqOrd.compare_eq_iff_eq.mp a))
  entry := by
    rintro _ _ ⟨s,m,rfl⟩ ⟨t,o,rfl⟩ E
    change block r _ _ = block r _ _ at E
    rw [(C.info m).1,(C.info o).1] at E
    simp only [F,backGen c m,backGen c o]
    exact C.sign m o E

def layout (C : Children T c es zs) : Layout c es (family r (frame T c es zs)) where
  d := C.semantics
  F := F c es
  G := G c es
  cuts := rfl
  symb := fun s m => ⟨⟨s,m,rfl⟩,congrArg Prod.snd (backGen c m),C.info m⟩
  key := fun k m => ⟨⟨k,m,rfl⟩,backPt c m,pointInfo T c es zs C.size m⟩

omit C in
theorem expansion (T : Tags) (c : Cuts b r) (es : Row) (zs : List (Kid n)) :
    expand T.book (frame T c es zs) false = es.map (liftEntry (F c es) (G c es)) := by
  change (T.book (T.number (wires c es))).map _ = _
  rw [T.read,wires,List.map_map]
  apply List.map_congr_left
  rintro (k|l|a) _
  · rfl
  · simp [Function.comp_def,liftEntry,liftApp,F,G]
  · simp [Function.comp_def,liftEntry,raiseHigh,liftApp,raiseArgs,F]
    intro x _
    cases x <;> simp [liftApp,F,G]

theorem allowedRow (B : Built c p es) :
    allowed (family r (frame T c es zs)) r (expand T.book (frame T c es zs) false) := by
  rw [expansion]
  exact (C.layout.row B).1

omit C in
theorem checked {c : Cuts (lvl p) r} (B : Built c p es)
    (Z : Together (Match p c (Real T r n)) zs (current r es))
    (H : Children T c es zs) :
    candidate (rules r T.book) (priorEnv c) compare n (head T c es zs) := by
  apply (checks _ _ _).mpr
  refine ⟨actualShape T c zs B Z ?_,H.allowedRow B⟩
  intro i j hi hj u v _ _
  exact H.agree i j hi hj u v id id (fun _ _ lt _ => lt) (fun _ _ lt _ => lt)
end Children

theorem fixedPrior (c : Cuts b r) (d : Nat) (h : b ≤ d) :
    priorEnv (raiseCut c d h) = priorEnv c := by
  have E (k i : Nat) (hi : i ≤ r) :
      locate (raiseCut c d h).cut k i = locate c.cut k i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ne : i ≠ r := by omega
      simp only [locate,ih (by omega),show (raiseCut c d h).cut i = c.cut i by simp [raiseCut,ne]]
  have B : (env (raiseCut c d h)).block = (env c).block := by
    funext k; exact E _ _ (Nat.le_refl _)
  have V : env (raiseCut c d h) = env c := by
    unfold env at B ⊢
    exact congrArg (fun f => {env c with block := f}) B
  rw [priorEnv,V]; rfl

-- Comparisons of smaller bodies, including a body with itself
-- at two different placements.
def BodyLaw (T : Tags) (r : Nat) :=
  ∀ {i q d xs} {ys : List (Kid i)}, Built d q xs →
    Together (Match q d (Real T r i)) ys (current r xs) →
    ∀ a z (ha : a < ys.length) (hz : z < ys.length)
      (u : a < (current r xs).length) (v : z < (current r xs).length)
      (f g : Nat → Nat), inc (current r xs)[a].2.arity f → inc (current r xs)[z].2.arity g →
      BM4Placement.bodySign (rules r T.book) (priorEnv d) compare ys[a].2 ys[z].2 f g =
        reads (current r xs)[a].2 (current r xs)[z].2 (BM4Placement.mat f g)

theorem candidateFromBodies {c : Cuts (lvl p) r}
    (law : BodyLaw T r) (B : Built c p es)
    (Z : Together (Match p c (Real T r n)) zs (current r es)) :
    candidate (rules r T.book) (priorEnv c) compare n (head T c es zs) := by
  apply Children.checked B Z
  refine ⟨childCount Z,?_,law B Z⟩
  intro i hi g
  have m := atIndex Z i
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem g] at m
  cases m with
  | some a =>
    obtain ⟨_,_,_,_,_,_,N,U,_⟩ := a
    rw [U,N]; rfl

theorem admission {c : Cuts (lvl p) r}
    (law : BodyLaw T r)
    (sign : ∀ {i q d t} {y u} {l : lvl q ≤ lvl y},
      Real T r (i+1) q d t →
      Real T r i y (raiseCut d _ l) u →
      y.w = q.w → caller q.w y.v = some q.v →
      cmp (rules r T.book) (priorEnv d) i (i+1) compare u t =
        compare (BM4Open.nativeSign y) (BM4Open.nativeSign q))
    {t : Tree Prior n Key} (H : Real T r n p c t) :
    admitted (rules r T.book) (priorEnv c) n compare t := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    have root := exactSupport H
    have H' := H
    obtain ⟨_,es,zs,E,Z,rfl⟩ := H'
    let P := rules r T.book
    let e := priorEnv c
    have part (z) (hz : z ∈ zs) :
        fullBlock n z.1 z.2 ∧ admitted P e n BM4Bind.ord z.2 ∧
        BM4Section.opening P e compare n z.2 (head T c es zs) := by
      obtain ⟨s,m,v,hv,l,u,_,Q,N,R,U⟩ := memberOfPair Z hz
      have K := exactSupport U
      rw [stableFloor c (lvl (point p.good hv)) l] at K
      have G := raisedBlock P e p (point p.good hv) c K
      obtain ⟨k,i⟩ := memCurrent.mp m
      have O := localOpening P e p (point p.good hv) c K root
      have F := sign H U rfl Q
      have A := ih U
      rw [fixedPrior c (lvl (point p.good hv)) l] at A
      rw [R]
      exact ⟨G.1,G.2.mpr A,O.trans (F.trans (BM4Open.named E k i v hv N))⟩
    exact ⟨fun z hz => ⟨(part z hz).1,(part z hz).2.1⟩,candidateFromBodies law E Z,
      fun z hz => (part z hz).2.2⟩

#print axioms Layout.row
#print axioms Children.allowedRow
#print axioms candidateFromBodies
#print axioms fixedPrior
#print axioms admission
end BM4Expand
