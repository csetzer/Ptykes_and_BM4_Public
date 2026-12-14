import BM4Inner

namespace BM4Pass
open BM4CutWitness BM4Scan BM4Names BM4Rise BM4Transport BM4Last
open BM4Supply BM4Balance BM4Record BM4Section BM4Inner
open BM4Tie.Side (orderRow)
variable {w : Word} {u v n b r : Nat} {x p : Spot}

def scan (w : Word) (v : Nat) :=
  minima (level w) true (level w v) (bottom w v)

theorem scanLt (h : u ∈ scan w v) : u < v := by
  apply beforeLt (depth w) v (depth w v)
  change u ∈ bottom w v
  have H : u ∈ minima (level w) true (level w v) (bottom w v) := by
    exact h
  revert H
  generalize bottom w v = ys
  generalize level w v = j
  induction ys generalizing j with
  | nil => simp [minima]
  | cons i ys ih =>
    rw [minima]
    split
    · simp only [List.mem_cons]
      exact fun h => h.imp_right (ih _)
    · exact fun h => List.mem_cons_of_mem _ (ih _ h)

variable (c : Cuts b r)
def Near (w : Word) (u : Nat) (s : Name) :=
  BM4Supply.guard r w u s ∧ ∃ v, v < w.length ∧ scan w v = u :: scan w u ∧
    colour w v = s.1 ∧ level w u ≤ level w v ∧
    s.2 = symbol (c.cut s.1) (body w v)

theorem near (m : lvl x = b ∨ lvl x = b+1)
    (a : level x.w u = b) (t : colour x.w u = r)
    (h : col x ≤ r) (Q : scan x.w x.v = u :: scan x.w u) :
    Near c x.w u (sym c x) := by
  have S := Q
  unfold scan at S
  rw [a] at S
  refine ⟨direct c m a t S,x.v,x.inside,Q,rfl,?_,?_⟩
  · rw [a]; change b ≤ lvl x;omega
  · change (localCall x.w (c.cut (col x)) b x.v).head = _
    rw [localExact x.good _ _ _ (show c.cut (col x) ≤ b from (named c h).le) x.inside m];rfl

theorem nearChild (par : Parent b r u x) (h : col x ≤ r)
    (m : lvl x = b ∨ lvl x = b+1) : Near c x.w u (sym c x) := by
  apply near c m par.levelEq par.colourEq h
  unfold scan
  rw [par.parent,minima,par.levelEq]
  unfold lvl at m
  rcases m with e|e <;> simp [e]

def Located (w : Word) (u : Nat) (a : Entry Name Key) :=
  ∀ s ∈ used a, Near c w u s

theorem nearTail {x : Spot} (p : Parent b r u x) (l : lvl x = b+1)
    {k : Key} (m : k ∈ tails b x) :
    ∃ z, lvl z = b ∧ col z ≤ r ∧ native z = k ∧ Near c x.w u (sym c z) := by
  obtain ⟨q,H,rfl⟩ := List.mem_map.mp ((places_mem _ _).mp m)
  have I := complete x.good x.v x.inside
  have A := returnComplete x.w _ _ _ _ I.shape I.fits
    (fun h => Nat.lt_succ_of_le (I.last h)) q H
  have h : q.1 < x.w.length := by have := A.fits; omega
  obtain ⟨E,xs,B,T⟩ := returnPath _ _ _ _ H
  have D := returnColour x.good u x.v x.inside p.parent
    (by rw [p.levelEq]; exact l) q (by rw [p.levelEq]; exact H)
  rw [p.colourEq] at D
  refine ⟨point x.good h,E,D,pointKey x.good h A,?_⟩
  apply near c (x:=point x.good h) (.inl E) p.levelEq p.colourEq D
  obtain ⟨_,_,_,K⟩ := ancestorPath _ _ _ _ I.shape _ B
  rw [startAt,p.parent] at K
  change bottom x.w q.1 = xs ++ x.v :: u :: bottom x.w u at K
  unfold scan
  change minima (level x.w) true (level x.w q.1) (bottom x.w q.1) = _
  unfold lvl at l
  rw [K,E,skipHigh _ _ xs _ T,minima,ite_eq_right (by simp [l]),minima,p.levelEq]
  simp [point,p.levelEq]


theorem supplyHigh {x : Spot} (h : col x ≤ r) (l : lvl x = b+1)
    (par : Parent b r u x) :
    ∃ a, HighAt (meaning c) b a x ∧ highOk (env c) r a ∧
      Located c x.w u (.inr (.inr a)) := by
  let R := ArgAt (meaning c) b
  let P := fun a => argOk (env c) r (sym c x) a ∧ (∀ s ∈ usedArg a, Near c x.w u s)
  have get : ∀ k ∈ (call (c.cut (col x)) b x).values, ∃ a, R a k ∧ P a := by
    rw [values,ite_eq_left (show b < lvl x by omega)]
    intro k m
    rcases List.mem_append.mp m with m|m
    · exact ⟨.inl k,(prevOk c h m).1,(prevOk c h m).2,by simp [usedArg]⟩
    · obtain ⟨z,L,C,E,G⟩ := nearTail c par l m
      obtain ⟨a,A,S,T⟩ := low c C L
      exact ⟨.inr a,⟨z,A,E⟩,T,by simp [usedArg,S,G]⟩
  obtain ⟨ys,T,F⟩ := gather get
  refine ⟨⟨sym c x,ys⟩,⟨l,named c h,T⟩,⟨h,
    okTransfer (R:=R) (cmp:=highArgs (env c)) (argSign (meaning c)) T _ (fitCall c h (.inr l)),
    fun a m => (F a m).1⟩,?_⟩
  intro s m
  rcases List.mem_cons.mp m with e|e
  · subst s; exact nearChild c par h (.inr l)
  obtain ⟨z,k,t⟩ := List.mem_flatMap.mp e
  exact (F z k).2 s t

theorem supplyChild {x : Spot} (p : lvl x ≤ b+1) (h : col x ≤ r)
    (par : Parent b r u x) :
    ∃ a, Denotes (meaning c) b a x ∧ BM4Last.legal (env c) r a ∧
      Located c x.w u a := by
  by_cases L : lvl x < b
  · have K : lev (native x) = lvl x := rfl
    exact ⟨.inl (native x),⟨show lev (native x) < b by rw [K]; exact L,rfl,L⟩,
      blockBound _ _ _,by simp [Located,used]⟩
  by_cases T : lvl x = b
  · obtain ⟨a,A,S,Z⟩ := low c h T
    exact ⟨.inr (.inl a),A,Z,by simpa [Located,used,S] using nearChild c par h (.inl T)⟩
  · obtain ⟨a,A,Z⟩ := supplyHigh c h (by omega) par
    exact ⟨.inr (.inr a),A,Z⟩

theorem supply (x : Spot) (e : lvl x = b) (t : col x = r)
    (bound : ∀ i, i < x.w.length → colour x.w i ≤ r) :
    ∃ es, Built c x es ∧ ∀ s ∈ es.flatMap used, Near c x.w x.v s := by
  have H := BM4Tie.Side.children (complete x.good x.v x.inside)
  obtain ⟨xs,E,L⟩ := sons x.good H (startAt _ _)
  have get : ∀ z ∈ xs, ∃ a, Denotes (meaning c) b a z ∧ (BM4Last.legal (env c) r a ∧
      Located c x.w x.v a) := by
    intro z m
    obtain ⟨wz,p⟩ := L z m
    have F : ∀ i, i < z.w.length → colour z.w i ≤ r := by rw [wz]; exact bound
    have U : x.v < z.w.length := by rw [wz]; exact x.inside
    have K := (edgeLaw z.good _ _ z.inside U p).1
    rw [wz] at K
    have P : Parent b r x.v z := ⟨by rw [wz]; exact e,by rw [wz]; exact t,p⟩
    rw [← wz]
    exact supplyChild c (by unfold lvl; rw [wz,← e]; exact K) (F z.v z.inside) P
  obtain ⟨es,T,F⟩ := gather get
  refine ⟨es,⟨⟨fun a m => (F a m).1,(forestSorted (meaning c) T).mpr ?_⟩,
    ?_,xs,T,E⟩,?_⟩
  case refine_2 =>
    intro a m
    have B := (F a m).2
    rcases a with a|a|a
    · trivial
    · exact (B a.sym (by simp [used])).1
    · refine ⟨(B a.sym (by simp [used])).1,?_⟩
      intro z hz
      cases z with
      | inl => trivial
      | inr j => exact (B j.sym (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨_,hz,by simp [usedArg]⟩))).1
  case refine_3 =>
    intro s m
    obtain ⟨a,h,l⟩ := List.mem_flatMap.mp m
    exact (F a h).2 _ l
  have O := orderRow x.good H
  rw [← E] at O
  exact List.pairwise_map.mp O



def first (w : Word) (r v : Nat) :=
  (scan w v).find? fun j => decide (colour w j ≤ r)

def Port (w : Word) (r u : Nat) (s : Name) :=
  s.1 = r → passes s.2 (nu w u u) = true ∧
    ∃ v, u < v ∧ v < w.length ∧ colour w v = r ∧
      caller w v = some u ∧ s.2 = nu w u v

def Allowed (w : Word) (r u : Nat) : Prior → Prop
  | .inl s => Port w r u s
  | .inr _ => True

theorem outerPort (s : Name) (H : BM4Supply.guard r w u s) : Port w r u s := by
  intro i
  obtain ⟨P,v,l,h,e,_,C,N⟩ := H i
  exact ⟨P,v,l,h,e,C,N⟩

theorem carry {l : Cuts (lvl p) (r+1)} {s : Name}
    (cut : l.cut r = level p.w u) (tint : colour p.w u = r) (C : col p = r+1) (F : first p.w r p.v = some u)
    (H : Near l p.w p.v s) : Port p.w r u s := by
  intro i
  obtain ⟨_,v,h,D,K,_,S⟩ := H
  have E := K.trans i
  have V : caller p.w v = some u := by
    change (scan p.w v).find? (fun j => decide (colour p.w j ≤ colour p.w v)) = _
    rw [D,E,List.find?_cons]
    have L : colour p.w p.v = r+1 := C
    simpa [L,first,Nat.not_succ_le_self] using F
  have P : u < p.v := scanLt (w:=p.w) (List.mem_of_find?_eq_some F)
  rw [i,cut] at S
  change s.2 = nu p.w u v at S
  refine ⟨?_,v,Nat.lt_trans P (scanLt (w:=p.w) (v:=v) (u:=p.v) (by simp [D])),h,E,V,S⟩
  have ok : accepted p.w false = true := by
    have Y := p.good
    cases t : p.mode with
    | false => simpa [t] using Y
    | true => apply BM4Wrapper.ordinaryAccepted;simpa [t] using Y
  have A := List.all_eq_true.mp ok v (List.mem_range.mpr h)
  unfold checkAt at A
  simp only [Bool.and_eq_true] at A
  have G := A.2
  rw [S,guardSign p.w v u V]
  unfold caller at V
  rw [V] at G
  have O := tint.trans E.symm
  simpa [O] using G

theorem construct (T : Tags) (p : Spot) (l : Cuts (lvl p) (r+1))
    (cut : l.cut r = level p.w u) (tint : colour p.w u = r) (C : col p = r+1) (F : first p.w r p.v = some u)
    (bound : ∀ i, i < p.w.length → colour p.w i ≤ r+1) (h : p.w.length - p.v ≤ n) :
    ∃ x, Real T (r+1) n p l x ∧ covers (Allowed p.w r u) n (fun _ => True) x := by
  induction n generalizing p with
  | zero => have := p.inside;omega
  | succ n ih =>
    obtain ⟨es,B,Z⟩ := supply l p rfl C bound
    let A := Allowed p.w r u
    have make (s : Name) (m : s ∈ current (r+1) es) :
        ∃ z, Match p l (Real T (r+1) n) z s ∧ covers A n (skip (fun _ => True)) z.2 := by
      obtain ⟨k,i⟩ := memCurrent.mp m
      obtain ⟨_,v,hv,D,K,M,N⟩ := Z s k
      have L := scanLt (w:=p.w) (v:=v) (u:=p.v) (by simp [D])
      have E := K.trans i
      have U : colour p.w p.v = r+1 := C
      have firstV : first p.w r v = some u := by
        unfold first at F ⊢
        rw [D]
        simpa [List.find?_cons,U,Nat.not_succ_le_self] using F
      let q := point p.good hv
      have j : lvl p ≤ lvl q := M
      have ne : (raiseCut l (lvl q) j).cut r = level q.w u := by
        simp [raiseCut,cut,q,point]
      obtain ⟨y,Y,G⟩ := ih q (raiseCut l _ j) ne tint E firstV bound (by change p.w.length - v ≤ n;omega)
      have V : caller p.w v = some p.v := by
        change (scan p.w v).find? (fun j => decide (colour p.w j ≤ colour p.w v)) = _
        rw [D,E,List.find?_cons];simp [U]
      rw [i,l.top] at N
      refine ⟨edge p v y,⟨v,hv,j,y,L,V,N,rfl,Y⟩,?_⟩
      have K : skip (fun _ : Key => True) = fun _ => True := by funext a;cases a <;> rfl
      simp only [edge,K,BM4Bind.body,covMap]
      exact G
    obtain ⟨zs,W,O⟩ := gather make
    refine ⟨rowTree T l es zs,⟨C,es,zs,B,W,rfl⟩,?_,fun _ _ => trivial,O⟩
    intro a ha
    change a ∈ BM4Record.prior l es at ha
    rw [BM4Record.prior,List.mem_append] at ha
    rcases ha with t|t
    · obtain ⟨s,m,rfl⟩ := List.mem_map.mp t
      exact carry cut tint C F (Z s (List.mem_filter.mp (memDistinct.mp m)).1)
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp t
      trivial



def test (w : Word) (u : Nat) (n : Nat) : Item c n → Prop
  | .inl a => ∀ s ∈ used a, Port w r u s
  | .inr j => covers (Allowed w r u) n (fun a => Port w r u a.val.sym) j

theorem makeInner (T : Tags) (par : Parent b r u p) (l : lvl p = b+1) (C : col p = r+1)
    (bound : ∀ i, i < p.w.length → colour p.w i ≤ r+1) (h : p.w.length - p.v ≤ n) :
    ∃ j, Represents c T u p n j ∧ test c p.w u n (.inr j) := by
  have E : (atRise c l).cut r = level p.w u := by
    have H := atFloor c l
    simp only [floor,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at H
    exact H.trans par.levelEq.symm
  have K : first p.w r p.v = some u := by
    unfold first scan
    unfold lvl at l
    rw [par.parent,minima,l,par.levelEq]
    simp [par.colourEq]
  obtain ⟨x,H,G⟩ := construct T p (atRise c l) E par.colourEq C K bound h
  obtain ⟨j,J,y,L,D⟩ := liftBody c par l H
  refine ⟨j,J,?_⟩
  apply both
  · rw [L,trace,D];exact G
  · have F := (certified _ J).2
    exact weaken F (fun a g => outerPort a.val.sym g)
where
  weaken {X A : Type} {n : Nat} {s : Tree A n X} {Q R : X → Prop}
      (F : BM4Bind.allOf Q s) (h : ∀ z, Q z → R z) : BM4Bind.allOf R s := by
    unfold BM4Bind.allOf at *
    induction n generalizing X with
    | zero => exact h _ F
    | succ n ih =>
      cases s with
      | inl => exact h _ F
      | inr s =>
        rw [covers] at F ⊢
        exact ⟨F.1,fun i m => h _ (F.2.1 i m),fun z m => ih (F.2.2 z m)
          (by rintro (a|a); exact h a; exact id)⟩

theorem guardedItem (T : Tags) (par : Parent b r u p) (hu : u < p.w.length)
    (bound : ∀ i, i < p.w.length → colour p.w i ≤ r+1) (h : p.w.length - p.v ≤ n) :
    ∃ e, ItemAt c T u n e p ∧ test c p.w u n e := by
  have E := edgeLaw p.good _ _ p.inside hu par.parent
  rw [par.levelEq,par.colourEq] at E
  change lvl p ≤ b+1 ∧ (lvl p = b → col p ≤ r) ∧ (lvl p = b+1 → col p ≤ r+1) at E
  by_cases L : lvl p < b
  · exact ⟨.inl (.inl (native p)),⟨⟨L,rfl,L⟩,blockBound _ _ _,trivial⟩,by simp [test,used]⟩
  by_cases K : col p ≤ r
  · obtain ⟨a,A⟩ := child c E.1 K par
    exact ⟨.inl a,A,fun s m => outerPort _ (each A.2.2 m)⟩
  have l : lvl p = b+1 := by omega
  have k := E.2.2 l
  obtain ⟨j,J,V⟩ := makeInner c T par l (by omega) bound h
  exact ⟨.inr j,J,V⟩

theorem guardedRow (T : Tags) (p : Spot) (e : lvl p = b) (t : col p = r)
    (bound : ∀ i, i < p.w.length → colour p.w i ≤ r+1) (h : p.w.length ≤ n) :
    ∃ es, RowAt c T n p es ∧ checked c T n es ∧ ∀ a ∈ es, test c p.w p.v n a := by
  have H := BM4Tie.Side.children (complete p.good p.v p.inside)
  obtain ⟨xs,E,L⟩ := sons p.good H (startAt _ _)
  have get : ∀ z ∈ xs, ∃ a, ItemAt c T p.v n a z ∧ test c p.w p.v n a := by
    intro z m
    obtain ⟨wz,P⟩ := L z m
    have F : ∀ i, i < z.w.length → colour z.w i ≤ r+1 := by rw [wz]; exact bound
    have U : p.v < z.w.length := by rw [wz]; exact p.inside
    have D : Parent b r p.v z := ⟨by rw [wz]; exact e,by rw [wz]; exact t,P⟩
    rw [← wz]
    exact guardedItem c T D U F (by rw [wz];omega)
  obtain ⟨es,Z,G⟩ := gather get
  have R : RowAt c T n p es := ⟨e,t,xs,Z,E,L⟩
  exact ⟨es,R,legalRow c R,G⟩
#print axioms construct
#print axioms makeInner
#print axioms guardedRow


theorem opens {s : Name} (H : Port w r u s) (h : s.1 = r) (M : Matrix) :
    reads s.2 (nu w u u) M = .lt := by
  obtain ⟨P,v,_,_,_,_,N⟩ := H h
  rw [passes,beq_iff_eq,N,independent] at P
  rw [N,independent]
  exact P

theorem twoRows {m : Nat} (p q : Spot) (a : lvl p = b) (d : lvl q = b)
    (t : col p = r) (z : col q = r)
    (L : ∀ i, i < p.w.length → colour p.w i ≤ r+1)
    (R : ∀ i, i < q.w.length → colour q.w i ≤ r+1)
    (h : p.w.length ≤ n) (k : q.w.length ≤ m) :
    ∃ es fs, checked c Coding.tags n es ∧ checked c Coding.tags m fs ∧
      RowAt c Coding.tags n p es ∧ RowAt c Coding.tags m q fs ∧
      (∀ a ∈ es, test c p.w p.v n a) ∧ (∀ a ∈ fs, test c q.w q.v m a) ∧
      rowSign c Coding.tags n m es fs = treeOrder p q := by
  obtain ⟨es,A,B,C⟩ := guardedRow c Coding.tags p a t L h
  obtain ⟨fs,D,E,F⟩ := guardedRow c Coding.tags q d z R k
  exact ⟨es,fs,B,E,A,D,C,F,compareRows c A D⟩

#print axioms opens
#print axioms twoRows
end BM4Pass
