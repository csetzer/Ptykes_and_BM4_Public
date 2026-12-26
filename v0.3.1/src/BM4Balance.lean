import BM4Record
/- The exits visible to the caller are exactly the point labels
   and the retained support of the current generator names.
   Earlier blocks are parameters. No admission is assumed. -/

namespace BM4Balance
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Scan BM4Record
open BM4Joint (unpack unflat unflatFlat one)
variable {b r : Nat} {p : Spot} {k : Key}

def sees (b : Nat) (z k : Key) :=
  k ∈ names 0 (pack (mark b clear (unpack z)))

def fromRaw (b : Nat) (z k : Key) :=
  k ∈ names 0 (pack (mark b clear (unflat z)))

def context (w : Word) (b : Nat) : BM4Joint.Side :=
  ⟨level w,colour w,b,0,fun _ => 0⟩

def stops (w : Word) (a : Nat) (f : Forest) :=
  BM4Joint.exits (context w a) 0 f

def label (w : Word) := key (level w) (colour w)

theorem stopped (w : Word) (a : Nat) (i : Nat) (cs rs : Forest) :
    stops w a (.node i cs rs) =
      (if level w i < a then [(i,cs)] else stops w a cs) ++ stops w a rs := by
  rfl

theorem single (w : Word) (q : Branch) :
    unpack (label w q) = pre (level w) (colour w) 0 (one q) := by
  simp [unpack,label,key,unflatFlat,one,pre]

theorem seeLabel (w : Word) (b : Nat) (q : Branch) (k : Key) :
    sees b (label w q) k ↔ ∃ z ∈ stops w b (one q), label w z = k := by
  have E := packView (level w) (colour w) b 0 (one q) [] (by intro i j m; contradiction)
  rw [List.append_nil,mark,pack,List.append_nil] at E
  rw [sees,single,E]
  have F := BM4Joint.inSlice (context w b) (a:=0) (d:=0) (f:=one q) (k:=k)
  simpa only [Nat.zero_le,true_and] using! F

theorem atSpot (p : Spot) (k : Key) :
    k ∈ names 0 (BM4Open.rawAt p) ↔
      ∃ z ∈ stops p.w (lvl p) (BM4Joint.root p), label p.w z = k := by
  have F := BM4Joint.inSlice (context p.w (lvl p)) (a:=0) (d:=0)
    (f:=BM4Joint.root p) (k:=k)
  rw [BM4Joint.rootSlice _ p _ rfl rfl rfl] at F
  simpa only [Nat.zero_le,true_and] using! F


theorem under (p : Spot) (h : lvl p < b) :
    sees b (native p) k ↔ native p = k := by
  rw [show native p = label p.w (p.v,children p.w p.v) from rfl,seeLabel]
  unfold lvl at h
  simp [one,stopped,h,show stops p.w b .nil = [] from rfl]

theorem same (p : Spot) (h : lvl p = b) :
    sees b (native p) k ↔ k ∈ names 0 (BM4Open.rawAt p) := by
  rw [show native p = label p.w (p.v,children p.w p.v) from rfl,seeLabel,atSpot,h]
  rfl

theorem refineStops (w : Word) (b a : Nat) (l : b ≤ a) (f : Forest) (q : Branch) :
    q ∈ stops w b f ↔ ∃ z ∈ stops w a f, q ∈ stops w b (one z) := by
  induction f with
  | nil => simp [show ∀ j, stops w j .nil = [] from fun _ => rfl]
  | node i u t hu ht =>
    rw [stopped,stopped]
    by_cases h : level w i < a
    · rw [ite_eq_left h]
      have E : stops w b (one (i,u)) =
          if level w i < b then [(i,u)] else stops w b u := by
        simp [one,stopped,show stops w b .nil = [] from rfl]
      rw [List.mem_append,ht,← E,List.singleton_append]
      simp only [List.mem_cons]
      grind
    · rw [ite_eq_right h,ite_eq_right (show ¬level w i < b by omega),
        List.mem_append,hu,ht]
      simp only [List.mem_append]
      grind

theorem through (p : Spot) (h : b ≤ lvl p) :
    sees b (native p) k ↔ ∃ z ∈ names 0 (BM4Open.rawAt p), sees b z k := by
  rw [show native p = label p.w (p.v,children p.w p.v) from rfl,seeLabel]
  constructor
  · rintro ⟨q,m,e⟩
    obtain ⟨z,hz,g⟩ := (refineStops p.w b _ h (BM4Joint.root p) q).mp m
    exact ⟨_,(atSpot ..).mpr ⟨z,hz,rfl⟩,(seeLabel ..).mpr ⟨q,g,e⟩⟩
  · rintro ⟨z,m,g⟩
    obtain ⟨t,ht,rfl⟩ := (atSpot ..).mp m
    obtain ⟨q,hq,e⟩ := (seeLabel ..).mp g
    exact ⟨q,(refineStops p.w b _ h (BM4Joint.root p) q).mpr ⟨t,ht,hq⟩,e⟩


theorem keyRaw (p : Spot) (b : Nat) (k : Key) :
    fromRaw b (raw p) k ↔ sees b (native p) k := by
  unfold raw fromRaw sees
  rw [originalRead (p.v,children p.w p.v) (BM4Rise.complete p.good p.v p.inside),
    unflatFlat,show native p = label p.w (p.v,children p.w p.v) from rfl,single]
  rfl

theorem forest (w : Word) (b : Nat) (f : Forest) (k : Key) :
    (∃ z ∈ BM4Tie.Side.row w f, fromRaw b z k) ↔
      ∃ q ∈ stops w b f, label w q = k := by
  induction f with
  | nil => simp [BM4Tie.Side.row,show stops w b .nil = [] from rfl]
  | node i u t _ ih =>
    have E : fromRaw b (BM4Tie.Side.root w i u) k ↔ sees b (label w (i,u)) k := by
      unfold fromRaw BM4Tie.Side.root BM4Tie.Side.serial sees
      rw [unflatFlat,single]
      rfl
    have H : stops w b (.node i u t) = stops w b (one (i,u)) ++ stops w b t := by
      simp [one,stopped,show stops w b .nil = [] from rfl]
    rw [BM4Tie.Side.row,H]
    simp only [List.mem_cons,List.mem_append,or_and_right,exists_or,exists_eq_left,E,seeLabel,ih]

theorem rowRead (p : Spot) (k : Key) :
    (∃ z ∈ rowAt p, fromRaw (lvl p) z k) ↔ k ∈ names 0 (BM4Open.rawAt p) := by
  rw [rowAt,forest,atSpot]
  simp [BM4Joint.root,one,stopped,lvl,show ∀ a, stops p.w a .nil = [] from fun _ => rfl]


def live (r : Nat) (s : Name) (k : Key) := s.1 = r ∧ k ∈ free s.2.code

theorem exitBelow (p : Spot) {z : Key} (m : z ∈ names 0 (BM4Open.rawAt p)) :
    lev z < lvl p ∧ ∃ q : Spot, lvl q = lev z ∧ native q = z := by
  obtain ⟨_,_,_,e,_,rfl⟩ := (memNames ..).mp m
  exact exitPoint p e

theorem lowerCut (c : Cuts b r) (s : Name) (h : s.1 ≤ r) (l : s.1 ≠ r) :
    c.cut s.1 ≤ floor c := by
  have E := c.mono s.1 (r-1) (by omega) (by omega)
  simpa [floor,show r ≠ 0 by omega] using E

theorem application (c : Cuts b r) {s : Name}
    (N : Named (meaning c) b s p) (L : BM4Last.step b p) (H : floor c ≤ lev k) :
    sees b (native p) k ↔ live r s k ∨
      ∃ z ∈ (call (c.cut s.1) b p).values, sees b z k := by
  have l : c.cut s.1 ≤ b := N.le
  have j : s.1 ≤ r := N.ok
  have e : s.2 = (call (c.cut s.1) b p).head := N.head
  have f : call (c.cut s.1) b p = ⟨symbol (c.cut s.1) (BM4Open.rawAt p),
      names (c.cut s.1) (BM4Open.rawAt p)⟩ :=
    localExact p.good _ _ _ l p.inside L
  rw [f] at e
  rw [through p (show b ≤ lvl p by unfold BM4Last.step at L; omega),live,e,f]
  simp only [freeSymbol]
  constructor
  · rintro ⟨z,m,g⟩
    by_cases v : c.cut s.1 ≤ lev z
    · exact .inr ⟨z,(BM4Bind.member ..).mpr ⟨m,v⟩,g⟩
    obtain ⟨_,q,t,rfl⟩ := exitBelow p m
    have eq := (under q (show lvl q < b by omega)).mp g
    subst k
    have u : s.1 = r := by
      by_cases d : s.1 = r
      · exact d
      have := lowerCut c s j d
      omega
    exact .inl ⟨u,m,by omega⟩
  · rintro (⟨_,m,h⟩|⟨z,m,g⟩)
    · obtain ⟨_,q,t,rfl⟩ := exitBelow p m
      exact ⟨_,m,(under q (show lvl q < b by omega)).mpr rfl⟩
    · exact ⟨_,((BM4Bind.member ..).mp m).1,g⟩

theorem transfer {X : Type} {xs : List X} {zs : List Key} {R : X → Key → Prop}
    (D : X → Prop) (T : Together R xs zs)
    (h : ∀ i z, R i z → (D i ↔ sees b z k)) :
    (∃ i ∈ xs, D i) ↔ ∃ z ∈ zs, sees b z k := by
  constructor
  · rintro ⟨i,m,g⟩
    obtain ⟨z,hz,e⟩ := memberOfPair T m
    exact ⟨_,hz,(h i z e).mp g⟩
  · rintro ⟨z,hz,g⟩
    obtain ⟨i,m,e⟩ := eachPair T hz
    exact ⟨_,m,(h i z e).mpr g⟩


theorem earlier (c : Cuts b r) (i z : Key) (m : OldAt (meaning c) b i z) :
    i = k ↔ sees b z k := by
  obtain ⟨_,e,q,l,rfl⟩ := m
  change i = native q at e
  rw [e,under q l]

theorem low (c : Cuts b r) {x : Low Name Key}
    (m : LowAt (meaning c) b x p) (H : floor c ≤ lev k) :
    sees b (native p) k ↔ live r x.sym k ∨ k ∈ x.vals := by
  rw [application c m.symbol (.inl m.level) H]
  have F := transfer (b:=b) (k:=k) (· = k) m.args (earlier c)
  simp only [exists_eq_right] at F
  exact or_congr_right F.symm

def readsArg (r : Nat) (k : Key) (x : Key ⊕ Low Name Key) :=
  k ∈ keysArg x ∨ ∃ s ∈ usedArg x, live r s k

theorem arg (c : Cuts b r) (H : floor c ≤ lev k)
    (x : Key ⊕ Low Name Key) (z : Key) (m : ArgAt (meaning c) b x z) :
    readsArg r k x ↔ sees b z k := by
  cases x with
  | inl i =>
    simp [readsArg,keysArg,usedArg]
    exact Eq.comm.trans (earlier c i z m)
  | inr i =>
    obtain ⟨q,h,rfl⟩ := m
    rw [low c h H]
    simp [readsArg,keysArg,usedArg,or_comm]

theorem entry (c : Cuts b r) (H : floor c ≤ lev k) {x : Entry Name Key}
    (m : Denotes (meaning c) b x p) :
    (k ∈ keys x ∨ ∃ s ∈ used x, live r s k) ↔ sees b (native p) k := by
  rcases x with i|l|a
  · obtain ⟨_,e,h⟩ := m
    change i = native p at e
    simp [keys,used,e,under p h,eq_comm]
  · change LowAt _ _ _ _ at m
    rw [low c m H]
    simp [keys,used,or_comm]
  · change HighAt _ _ _ _ at m
    rw [application c m.symbol (.inr m.level) H]
    have W := transfer (readsArg r k) m.args (arg c H)
    change _ ↔ ∃ z ∈ (call (c.cut a.sym.1) b p).values, sees b z k at W
    rw [← W]
    simp only [keys,used,List.mem_flatMap,List.mem_cons,readsArg]
    grind


theorem unionKeys (c : Cuts b r) (es : Row) (k : Key) :
    k ∈ localKeys c es ↔
      (∃ x ∈ es, k ∈ keys x ∨ ∃ s ∈ used x, live r s k) ∧ floor c ≤ lev k := by
  rw [localKeys,List.mem_append,memLabels,active]
  simp only [List.mem_flatMap,List.mem_filter,memCurrent,decide_eq_true_eq,live]
  grind

theorem balance (r : Nat) : Balance r := by
  intro p c es _ B k
  obtain ⟨_,_,xs,T,E⟩ := B
  rw [unionKeys,← rowRead,← E]
  apply and_congr_left
  intro H
  constructor
  · rintro ⟨x,m,g⟩
    obtain ⟨q,h,d⟩ := memberOfPair T m
    exact ⟨_,List.mem_map.mpr ⟨q,h,rfl⟩,(keyRaw ..).mpr ((entry c H d).mp g)⟩
  · rintro ⟨z,m,g⟩
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,j,d⟩ := eachPair T h
    exact ⟨x,j,(entry c H d).mpr ((keyRaw ..).mp g)⟩

theorem exactSupport {T : Tags} {n : Nat} {c : Cuts (lvl p) r}
    {t : Tree Prior n Key} (H : Real T r n p c t) : Accurate (floor c) p t :=
  balanced (balance r) n p c t H


theorem blocks {T : Tags} {n : Nat} {c : Cuts (lvl p) r}
    {h : Head Prior n Key} (H : Real T r (n+1) p c (BM4Open.Ground Prior n h)) :
    ∀ z ∈ h.kids, fullBlock n z.1 z.2 := by
  obtain ⟨_,es,zs,_,Z,E⟩ := H
  change Sum.inr h = Sum.inr (head T c es zs) at E
  cases E
  intro z hz
  obtain ⟨_,_,v,hv,l,u,_,_,_,F,U⟩ := memberOfPair Z (show z ∈ zs from hz)
  have K := exactSupport U
  rw [stableFloor c (lvl (point p.good hv)) l] at K
  rw [F]
  rw [Accurate] at K
  have B := BM4Bind.full (lvl p) K
  rw [sameBody (floorLe c),sameNames (floorLe c)] at B
  exact B

theorem admitFromTwo {T : Tags} {n : Nat} {c : Cuts (lvl p) r}
    (e : Env Prior)
    (check : ∀ {i q d} {h : Head Prior i Key},
      Real T r (i+1) q d (BM4Open.Ground Prior i h) →
      candidate (rules r T.book) e compare i h)
    (sign : ∀ {i q d t} {y u} {l : lvl q ≤ lvl y},
      Real T r (i+1) q d t →
      Real T r i y (raiseCut d _ l) u →
      y.w = q.w → caller q.w y.v = some q.v →
      cmp (rules r T.book) e i (i+1) compare u t =
        compare (BM4Open.nativeSign y) (BM4Open.nativeSign q))
    {t : Tree Prior n Key} (H : Real T r n p c t) :
    admitted (rules r T.book) e n compare t :=
  BM4Record.admission ⟨balance r,check,sign⟩ n p c t H

#print axioms through
#print axioms balance
#print axioms exactSupport
#print axioms blocks
#print axioms admitFromTwo

variable {es : Row} {n : Nat}
theorem usedBound (c : Cuts b r) (A : allowed (env c) r es)
    {s : Name} (m : s ∈ es.flatMap used) : s.1 ≤ r := by
  obtain ⟨x,h,t⟩ := List.mem_flatMap.mp m
  have E := A.1 x h
  rcases x with k|l|a
  · contradiction
  · obtain rfl := List.mem_singleton.mp t
    exact E.1
  · rcases List.mem_cons.mp t with e|z
    · subst s; exact E.1
    obtain ⟨v,j,u⟩ := List.mem_flatMap.mp z
    cases v with
    | inl => contradiction
    | inr i =>
      obtain rfl := List.mem_singleton.mp u
      exact (show lowOk (env c) r i from E.2.2 _ j).1

def priorEnv (c : Cuts b r) := BM4Section.prior (env c)

structure Sizes (c : Cuts b r) (es : Row) (v : View) : Prop where
  old : v.old = (BM4Record.prior c es).map (priorEnv c).info
  kids : v.arities.length = (current r es).length
  pts : v.own.ords.length = (labels c es).length

theorem desc {c : Cuts b r} {v : View} (L : Sizes c es v)
    {z : Prior} (m : z ∈ BM4Record.prior c es) :
    descriptor v ((BM4Record.prior c es).idxOf z) = (priorEnv c).info z := by
  rw [descriptor,L.old,List.getElem?_map,atIndexOf m]; rfl

theorem wellTyped {c : Cuts b r} {v : View} (L : Sizes c es v)
    (A : allowed (env c) r es) (i : Bool × Place) (hi : i ∈ (wires c es).flatMap refs) :
    definedAt r v i = true := by
  rcases (mentions ..).mp hi with ⟨s,h,rfl⟩|⟨k,h,rfl⟩
  · unfold gen
    split
    · rename_i e
      simp only [definedAt,decide_eq_true_eq,L.kids]
      exact List.idxOf_lt_length_iff.mpr (memCurrent.mpr ⟨h,e⟩)
    · rename_i e
      have m : Sum.inl s ∈ BM4Record.prior c es := by
        simp [BM4Record.prior,e]; exact List.mem_flatMap.mp h
      have l := List.idxOf_lt_length_iff.mpr m
      have t := usedBound c A h
      simp only [definedAt,desc L m,L.old,List.length_map,priorEnv,BM4Section.prior,
        env,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      exact ⟨⟨l,by omega⟩,by simp⟩
  · unfold pt
    split
    · rename_i e
      simp only [definedAt,decide_eq_true_eq,L.pts]
      exact List.idxOf_lt_length_iff.mpr ((memLabels c).mpr ⟨h,e⟩)
    · rename_i e
      have m : Sum.inr k ∈ BM4Record.prior c es := by
        simp [BM4Record.prior,e]; exact List.mem_flatMap.mp h
      have l := List.idxOf_lt_length_iff.mpr m
      have t : (env c).block k ≤ r := blockBound _ _ _
      change locate c.cut (lev k) r ≤ r at t
      change locate c.cut (lev k) r ≠ r at e
      simp only [definedAt,desc L m,L.old,List.length_map,priorEnv,BM4Section.prior,
        env,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      exact ⟨⟨l,by omega⟩,by simp⟩


theorem idSign (s t : Symbol) (a : s.arity = t.arity)
    (h : reads s t (BM4Placement.mat id id) = .eq) : s = t := by
  have E (x y : Cell Nat) : BM4Names.sign (fun i j => compare i j) x y = .eq ↔ x = y := by
    cases x <;> cases y <;> simp [BM4Names.sign,dep,payload,Ordering.then_eq_eq] <;> grind
  have G (xs ys : List (Cell Nat)) :
      List.compareLex (BM4Names.sign (fun i j => compare i j)) xs ys = .eq ↔ xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [List.compareLex]
    | cons x xs ih =>
      cases ys with
      | nil => simp [List.compareLex]
      | cons y ys =>
        rw [List.compareLex_cons_cons]
        simp [Ordering.then_eq_eq,E,ih]
  have F := (G s.code t.code).mp h
  cases s; cases t; congr

theorem typedShape {c : Cuts b r} {v : View} (L : Sizes c es v)
    (A : allowed (env c) r es)
    (len : ∀ i (hi : i < (current r es).length), v.arities[i]? = some (current r es)[i].2.arity)
    (agree : ∀ i j (hi : i < (current r es).length) (hj : j < (current r es).length),
      j < i → (current r es)[i].2.arity = (current r es)[j].2.arity →
      lookup v.own.bodies i j (fun _ _ => .eq) id id =
        reads (current r es)[i].2 (current r es)[j].2 (BM4Placement.mat id id)) :
    shape r v (wires c es) = true := by
  have oldSize : v.old.length = (BM4Record.prior c es).length := by rw [L.old,List.length_map]
  simp only [shape,Bool.and_eq_true,List.all_eq_true,List.mem_range,L.kids,L.pts,oldSize]
  refine ⟨⟨⟨⟨wellTyped L A,?_⟩,?_⟩,?_⟩,?_⟩
  · intro j h
    obtain ⟨g,m⟩ := (priorExactly c es j).mpr h
    exact List.any_eq_true.mpr ⟨_,m,by simp⟩
  · exact fun i h => List.contains_iff_mem.mpr ((usedExactly ..).mpr h)
  · exact fun i h => List.contains_iff_mem.mpr ((labelsExactly ..).mpr h)
  · intro i hi j h
    have hj := Nat.lt_trans h hi
    rw [len i hi,len j hj]
    simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,Option.some.injEq]
    by_cases U : (current r es)[i].2.arity = (current r es)[j].2.arity
    · right
      rw [agree i j hi hj h U]
      intro Z
      have W := idSign _ _ U Z
      have F := (memCurrent.mp (List.getElem_mem hi)).2
      have G := (memCurrent.mp (List.getElem_mem hj)).2
      have J : (current r es).Nodup := nd _
      exact Nat.ne_of_lt h (J.getElem_inj.mp (Prod.ext (G.trans F.symm) W.symm))
    · exact .inl U



def inspect (P : Rules) (e : Env Prior) (h : Head Prior n Key) :=
  BM4Section.view e h (cross e compare n n (cmp P e n n (ext compare)) h h)

theorem actualShape (T : Tags) (c : Cuts (lvl p) r) (zs : List (Kid n))
    (B : Built c p es) (Z : Together (Match p c (Real T r n)) zs (current r es))
    (agree : ∀ i j (hi : i < zs.length) (hj : j < zs.length)
      (u : i < (current r es).length) (v : j < (current r es).length),
      j < i → (current r es)[i].2.arity = (current r es)[j].2.arity →
      BM4Placement.bodySign (rules r T.book) (priorEnv c) compare zs[i].2 zs[j].2 id id =
        reads (current r es)[i].2 (current r es)[j].2 (BM4Placement.mat id id)) :
    shape r (inspect (rules r T.book) (priorEnv c) (head T c es zs))
      (T.book (head T c es zs).tag) = true := by
  let v := inspect (rules r T.book) (priorEnv c) (head T c es zs)
  have size := childCount Z
  have S : Sizes c es v := by
    refine ⟨rfl,?_,?_⟩
    · exact (List.length_map Prod.fst).trans size
    · simp [v,inspect,head,BM4Section.view,cross,grid]
  rw [show T.book (head T c es zs).tag = _ from T.read (wires c es)]
  apply typedShape S B.1
  · intro i hi
    have l : i < zs.length := by omega
    have m := atIndex Z i
    rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem hi] at m
    cases m with
    | some a =>
      obtain ⟨j,_,_,_,_,_,N,U,_⟩ := a
      change (zs.map Prod.fst)[i]? = _
      rw [List.getElem?_map,List.getElem?_eq_getElem l,Option.map_some,N,U]
      rfl
  · intro i j hi hj lt eq
    have l : i < zs.length := by omega
    have m : j < zs.length := by omega
    unfold v inspect
    simp only [BM4Section.view,cross,head]
    rw [BM4Placement.gridLookup _ _ _ _ _ _ l m]
    exact agree i j l m hi hj lt eq

#print axioms actualShape
end BM4Balance
