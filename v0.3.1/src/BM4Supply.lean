import BM4Wrapper

/- A concrete interpretation of the last-colour child list.
   Each generator has its own cut in the old parameter order. -/
namespace BM4Supply
open BM4CutWitness BM4Scan BM4Names BM4Rise BM4Transport BM4Last
open BM4Tie.Side (Fits parts orderRow row)
variable {w : Word} {mode : Bool} {v u n b d r : Nat} {f : Forest}

def point (ok : accepted w mode = true) (h : v < w.length) : Spot :=
  ⟨w,v,mode,ok,h⟩

theorem pointKey (ok : accepted w mode = true) (h : v < w.length)
    (a : Complete w v f) :
    native (point ok h) = key (level w) (colour w) (v,f) := by
  have E := (originalRead (v,children w v) (complete ok v h)).symm.trans
    (originalRead (v,f) a)
  simp [pre,flat] at E
  simpa [native,point,key] using E

theorem stop (ok : accepted w mode = true) (H : Fits w n d f)
    {j k : Nat} {y : Key}
    (e : Raw.exit j k y ∈ emit v (view (level w) (colour w) b f)) :
    k < b ∧ ∃ x, lvl x = k ∧ native x = [k]::y := by
  induction f generalizing n d v with
  | nil => simp [view,emit] at e
  | node i a t ia it =>
    obtain ⟨_,_,I,R⟩ := parts H
    rw [view] at e
    split at e
    · rename_i L
      simp only [emit,original,List.mem_cons] at e
      rcases e with e|e
      · cases e
        have h : i < w.length := by have := I.fits; omega
        exact ⟨L,point ok h,rfl,pointKey ok h I⟩
      · exact it R e
    · simp only [emit,List.mem_cons,List.mem_append] at e
      rcases e with e|e|e
      · contradiction
      · exact ia (BM4Tie.Side.children I) e
      · exact it R e

theorem exitPoint (x : Spot) {j k : Nat} {y : Key}
    (e : Raw.exit j k y ∈ body x.w x.v) :
    k < lvl x ∧ ∃ z, lvl z = k ∧ native z = [k]::y := by
  have I := complete x.good x.v x.inside
  have L := BM4Rise.legal x.good x.v _ _ x.inside I.shape I.fits (startAt _ _)
  rw [← sectionBody x.good _ _ I,headForm,evaluateNested _ _ _ _ _ L] at e
  simp [emit] at e
  exact stop x.good (BM4Tie.Side.children I) e

structure Cuts (b r : Nat) where
  cut : Nat → Nat
  top : cut r = b
  mono : ∀ i j, i ≤ j → j ≤ r → cut i ≤ cut j

-- The first block whose upper cut exceeds k.
def locate (a : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if a j ≤ k then j+1 else locate a k j

theorem blockBound (a : Nat → Nat) (k i : Nat) : locate a k i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [locate]; split <;> omega

variable (c : Cuts b r)
theorem blockAfter {j k : Nat} (h : j ≤ r) (l : c.cut j ≤ k) (t : k < b) :
    j < locate c.cut k r := by
  have E : j < r := by
    by_cases e : j < r
    · exact e
    rw [show j = r by omega,c.top] at l
    omega
  suffices ∀ i, j < i → j < locate c.cut k i from this r E
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro H
    rw [locate]
    split
    · omega
    · rename_i a
      exact ih (by by_cases g : j = i; subst i; contradiction; omega)

abbrev Name := Nat × Symbol
def lev (k : Key) := (k.headD []).headD 0
-- The table is used only on names supplied by the accepted word.
-- No well-ordering of the set of raw names is assumed.
def env (c : Cuts b r) : Family Name Key where
  tab := ⟨fun s => s.2.arity,fun s t M =>
    if s.1 = t.1 then reads s.2 t.2 M else compare s.1 t.1⟩
  ord := compare
  gen := Prod.fst
  block := fun k => locate c.cut (lev k) r

def meaning (c : Cuts b r) : Meaning (env c) where
  old := id
  name := Prod.snd
  cut := c.cut
  label := fun k => lev k < b
  gen := fun s => s.1 ≤ r
  ord := by intros; rfl
  tag := by intro s t h M; simp [env] at *; exact fun e => False.elim (h e)
  entry := by
    intro s t _ _ h xs ys _ _
    left
    simp [env] at h ⊢
    exact fun a => False.elim (a h)

def sym (c : Cuts b r) (x : Spot) : Name :=
  (col x,(call (c.cut (col x)) b x).head)

theorem named {x : Spot} (h : col x ≤ r) :
    Named (meaning c) b (sym c x) x :=
  ⟨h,Nat.le_trans (c.mono _ _ h (Nat.le_refl _)) (Nat.le_of_eq c.top),rfl,rfl⟩

def prev (c : Cuts b r) (x : Spot) :=
  earlier (c.cut (col x)) (symbol b (body x.w x.v))

theorem prevOk {x : Spot} (h : col x ≤ r) {k : Key} (m : k ∈ prev c x) :
    OldAt (meaning c) b k k ∧ later (env c) r (sym c x) k := by
  obtain ⟨d,a,y,e,l,t,rfl⟩ := (memEarlier _ _ _ _).mp m
  obtain ⟨z,H,Z⟩ := (exitPoint x e).2
  exact ⟨⟨t,rfl,z,H.symm ▸ t,Z⟩,blockAfter c h l t,blockBound _ _ _⟩

theorem gather {A B : Type} {R : A → B → Prop} {P : A → Prop} {xs : List B}
    (h : ∀ k ∈ xs, ∃ a, R a k ∧ P a) :
    ∃ ys, Together R ys xs ∧ ∀ a ∈ ys, P a := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons k ks ih =>
    obtain ⟨a,E,L⟩ := h k (by simp)
    obtain ⟨ys,T,F⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨a::ys,.cons E T,by simp [L]; exact F⟩

theorem okTransfer {A : Type} {R : A → Key → Prop} {cmp : Cmp A}
    (sign : ∀ {i j a z}, R i a → R j z → cmp i j = compare a z)
    {xs ys} (H : Together R xs ys) (s : Symbol)
    (ok : fits s ys) :
    xs.length = s.arity ∧ xs.Pairwise (fun i j => cmp i j = .lt) := by
  have E : xs.length = ys.length := by
    clear ok
    induction H with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  refine ⟨E.trans ok.1,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have u : i < ys.length := by omega
  have v : j < ys.length := by omega
  have a := atIndex H i
  have z := atIndex H j
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem u] at a
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem v] at z
  cases a with | some l =>
    cases z with | some m =>
      rw [sign l m]
      exact List.pairwise_iff_getElem.mp ok.2 i j u v lt

def tails (b : Nat) (x : Spot) :=
  places ((returns (level x.w) b (children x.w x.v)).map (key (level x.w) (colour x.w)))

theorem values (x : Spot) :
    (call (c.cut (col x)) b x).values =
      prev c x ++ (if b < lvl x then tails b x else []) := by
  unfold call localCall assemble
  simp only [exactBody x.good _ x.inside]
  rfl

theorem fitCall {x : Spot} (h : col x ≤ r) (s : BM4Last.step b x) :
    fits (sym c x).2 (call (c.cut (col x)) b x).values :=
  callOk x.good _ b x.v (named c h).le x.inside s

theorem low {x : Spot} (h : col x ≤ r) (l : lvl x = b) :
    ∃ a, LowAt (meaning c) b a x ∧ a.sym = sym c x ∧ lowOk (env c) r a := by
  obtain ⟨ys,T,F⟩ := gather (R:=OldAt (meaning c) b)
    (P:=later (env c) r (sym c x)) (xs:=prev c x)
    (fun k m => ⟨k,prevOk c h m⟩)
  have V : (call (c.cut (col x)) b x).values = prev c x := by simp [values c x,l]
  have A := fitCall c h (.inl l)
  rw [V] at A
  refine ⟨⟨sym c x,ys⟩,⟨l,named c h,?_⟩,rfl,h,
    okTransfer (R:=OldAt (meaning c) b) (cmp:=(env c).ord) (oldSign (meaning c)) T _ A,F⟩
  rw [← V] at T
  exact T

-- Own names are checked even inside arguments of earlier names.
def guard (r : Nat) (w : Word) (u : Nat) (s : Name) :=
  s.1 = r → passes s.2 (nu w u u) = true ∧
    ∃ v, u < v ∧ v < w.length ∧ colour w v = r ∧
      (level w v = level w u ∨ level w v = level w u + 1) ∧
      caller w v = some u ∧ s.2 = nu w u v
def argGuard (r : Nat) (w : Word) (u : Nat) : Key ⊕ Low Name Key → Prop
  | .inl _ => True
  | .inr a => guard r w u a.sym
def guards (r : Nat) (w : Word) (u : Nat) : Entry Name Key → Prop
  | .inl _ => True
  | .inr (.inl a) => guard r w u a.sym
  | .inr (.inr a) => guard r w u a.sym ∧ ∀ z ∈ a.vals, argGuard r w u z

theorem direct {x : Spot} (m : lvl x = b ∨ lvl x = b+1)
    (a : level x.w u = b) (t : colour x.w u = r)
    (Q : minima (level x.w) true (lvl x) (bottom x.w x.v) =
      u :: minima (level x.w) true b (bottom x.w u)) :
    guard r x.w u (sym c x) := by
  intro i
  change col x = r at i
  have C : colour x.w x.v = colour x.w u := i.trans t.symm
  have Y : caller x.w x.v = some u := by
    unfold caller
    unfold lvl at Q
    rw [Q]
    simp [C]
  have ok : accepted x.w false = true := by
    have H := x.good
    cases E : x.mode with
    | false => simpa [E] using H
    | true => apply BM4Wrapper.ordinaryAccepted; simpa [E] using H
  have H := List.all_eq_true.mp ok x.v (List.mem_range.mpr x.inside)
  unfold checkAt at H
  unfold caller at Y
  simp only [Bool.and_eq_true] at H
  have G := H.2
  rw [Y] at G
  have lt : u < x.v := by
    apply beforeLt (depth x.w) x.v (depth x.w x.v)
    change u ∈ bottom x.w x.v
    have H : u ∈ minima (level x.w) true (lvl x) (bottom x.w x.v) := by simp [Q]
    revert H
    generalize bottom x.w x.v = ys
    generalize lvl x = j
    induction ys generalizing j with
    | nil => simp [minima]
    | cons i ys ih =>
      rw [minima]
      split
      · simp only [List.mem_cons]
        exact fun h => h.imp_right (ih _)
      · exact fun h => List.mem_cons_of_mem _ (ih _ h)
  refine ⟨?_,x.v,lt,x.inside,i,by rw [a]; exact m,Y,?_⟩
  · change passes (localCall x.w (c.cut (col x)) b x.v).head _ = true
    rw [i,c.top,localExact x.good _ _ _ (Nat.le_refl _) x.inside m]
    change passes (symbol b _) _ = true
    rw [← a]
    rw [show symbol (level x.w u) (body x.w x.v) = nu x.w u x.v from rfl,
      guardSign x.w x.v u Y]
    simpa [C] using G
  · change (localCall x.w (c.cut (col x)) b x.v).head = _
    rw [i,c.top,localExact x.good _ _ _ (Nat.le_refl _) x.inside m,nu,a]

structure Parent (b r u : Nat) (x : Spot) : Prop where
  levelEq : level x.w u = b
  colourEq : colour x.w u = r
  parent : bottom x.w x.v = u :: bottom x.w u

theorem childGuard {x : Spot} (p : Parent b r u x) (m : lvl x = b ∨ lvl x = b+1) :
    guard r x.w u (sym c x) := by
  apply direct c m p.levelEq p.colourEq
  rw [p.parent,minima,p.levelEq]
  rcases m with e|e <;> simp [e]

theorem tailGuard {x : Spot} (p : Parent b r u x) (l : lvl x = b+1)
    {k : Key} (m : k ∈ tails b x) :
    ∃ z, lvl z = b ∧ col z ≤ r ∧ native z = k ∧ guard r x.w u (sym c z) := by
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
  apply direct c (x:=point x.good h) (.inl E) p.levelEq p.colourEq
  obtain ⟨_,_,_,K⟩ := ancestorPath _ _ _ _ I.shape _ B
  rw [startAt,p.parent] at K
  change bottom x.w q.1 = xs ++ x.v :: u :: bottom x.w u at K
  change minima (level x.w) true (level x.w q.1) (bottom x.w q.1) = _
  unfold lvl at l
  rw [K,E,skipHigh _ _ xs _ T,minima,ite_eq_right (by simp [l]),minima,p.levelEq]
  simp [point]

theorem high {x : Spot} (h : col x ≤ r) (l : lvl x = b+1)
    (par : Parent b r u x) :
    ∃ a, HighAt (meaning c) b a x ∧ highOk (env c) r a ∧
      guards r x.w u (.inr (.inr a)) := by
  let R := ArgAt (meaning c) b
  let P := fun a => argOk (env c) r (sym c x) a ∧ argGuard r x.w u a
  have get : ∀ k ∈ (call (c.cut (col x)) b x).values, ∃ a, R a k ∧ P a := by
    rw [values,ite_eq_left (show b < lvl x by omega)]
    intro k m
    rcases List.mem_append.mp m with m|m
    · exact ⟨.inl k,(prevOk c h m).1,(prevOk c h m).2,True.intro⟩
    · obtain ⟨z,L,C,E,G⟩ := tailGuard c par l m
      obtain ⟨a,A,S,T⟩ := low c C L
      exact ⟨.inr a,⟨z,A,E⟩,T,show guard r x.w u a.sym by rw [S]; exact G⟩
  obtain ⟨ys,T,F⟩ := gather get
  exact ⟨⟨sym c x,ys⟩,⟨l,named c h,T⟩,⟨h,
    okTransfer (R:=R) (cmp:=highArgs (env c)) (argSign (meaning c)) T _ (fitCall c h (.inr l)),
    fun a m => (F a m).1⟩,childGuard c par (.inr l),fun a m => (F a m).2⟩

def raw (x : Spot) := read x.w x.v false false

def Son (w : Word) (u : Nat) (x : Spot) :=
  x.w = w ∧ bottom x.w x.v = u :: bottom x.w u

theorem sons (ok : accepted w mode = true)
    (H : Fits w n (depth w u+1) f)
    (initial : before (depth w) n (depth w u+1) = u :: bottom w u) :
    ∃ xs : List Spot, xs.map raw = row w f ∧ ∀ x ∈ xs, Son w u x := by
  induction f generalizing n with
  | nil => exact ⟨[],rfl,by simp⟩
  | node i a t _ ih =>
    obtain ⟨rfl,D,I,R⟩ := parts H
    have h : i < w.length := by have := I.fits; omega
    have B : bottom w i = u :: bottom w u := by
      change before (depth w) i (depth w i) = _
      rw [D,initial]
    have K := skipBlock (depth w) a _ _ (depth w u+1) I.shape (by omega)
    rw [beforeStep,D,ite_eq_right (by omega),initial] at K
    obtain ⟨xs,E,L⟩ := ih R K
    refine ⟨point ok h::xs,?_,?_⟩
    · rw [List.map_cons,E,row]
      exact congrArg (fun z => z :: row w t) (originalRead (i,a) I)
    · intro x m
      rcases List.mem_cons.mp m with rfl|e
      · exact ⟨rfl,B⟩
      · exact L _ e

theorem child {x : Spot} (p : lvl x ≤ b+1) (h : col x ≤ r)
    (par : Parent b r u x) :
    ∃ a, Denotes (meaning c) b a x ∧ BM4Last.legal (env c) r a ∧
      guards r x.w u a := by
  by_cases L : lvl x < b
  · have K : lev (native x) = lvl x := rfl
    exact ⟨.inl (native x),⟨show lev (native x) < b by rw [K]; exact L,rfl,L⟩,
      blockBound _ _ _,True.intro⟩
  by_cases T : lvl x = b
  · obtain ⟨a,A,S,Z⟩ := low c h T
    exact ⟨.inr (.inl a),A,Z,show guard r x.w u a.sym by rw [S]; exact childGuard c par (.inl T)⟩
  · obtain ⟨a,A,Z⟩ := high c h (by omega) par
    exact ⟨.inr (.inr a),A,Z⟩

def rowAt (x : Spot) := row x.w (children x.w x.v)
def Built (c : Cuts b r) (x : Spot) (es : List (Entry Name Key)) :=
  allowed (env c) r es ∧ (∀ a ∈ es, guards r x.w x.v a) ∧
  ∃ xs, Together (Denotes (meaning c) b) es xs ∧ xs.map raw = rowAt x

theorem build (x : Spot) (e : lvl x = b) (t : col x = r)
    (bound : ∀ i, i < x.w.length → colour x.w i ≤ r) :
    ∃ es, Built c x es := by
  have H := BM4Tie.Side.children (complete x.good x.v x.inside)
  obtain ⟨xs,E,L⟩ := sons x.good H (startAt _ _)
  have get : ∀ z ∈ xs, ∃ a, Denotes (meaning c) b a z ∧ (BM4Last.legal (env c) r a ∧
      guards r x.w x.v a) := by
    intro z m
    obtain ⟨wz,p⟩ := L z m
    have F : ∀ i, i < z.w.length → colour z.w i ≤ r := by rw [wz]; exact bound
    have U : x.v < z.w.length := by rw [wz]; exact x.inside
    have K := (edgeLaw z.good _ _ z.inside U p).1
    rw [wz] at K
    have P : Parent b r x.v z := ⟨by rw [wz]; exact e,by rw [wz]; exact t,p⟩
    rw [← wz]
    exact child c (by unfold lvl; rw [wz,← e]; exact K) (F z.v z.inside) P
  obtain ⟨es,T,F⟩ := gather get
  refine ⟨es,⟨fun a m => (F a m).1,(forestSorted (meaning c) T).mpr ?_⟩,
    fun a m => (F a m).2,xs,T,E⟩
  have O := orderRow x.good H
  rw [← E] at O
  exact List.pairwise_map.mp O

theorem sign {x y : Spot} {es fs}
    (l : Built c x es) (h : Built c y fs) :
    signList (env c) es fs = compare (rowAt x) (rowAt y) := by
  obtain ⟨_,_,xs,T,E⟩ := l
  obtain ⟨_,_,ys,U,F⟩ := h
  rw [forestSign (meaning c) T U,← E,← F]
  clear T U E F
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons z ys =>
      rw [List.compareLex_cons_cons,List.map_cons,List.map_cons,List.compare_cons_cons,
        ih ys]
      rfl

theorem nativeSign {x y : Spot} {es fs}
    (l : Built c x es) (h : Built c y fs)
    (L : lvl x = lvl y) (T : col x = col y) :
    signList (env c) es fs = treeOrder x y := by
  rw [sign c l h,treeOrder,← originalKey]
  have F := BM4Tie.Side.forestSign x.w y.w (children x.w x.v) (children y.w y.v)
    1 [] [] (by intro i j m; contradiction) (by intro i j m; contradiction)
  unfold lvl at L
  unfold col at T
  simp [BM4Tie.Side.serial,flat] at F
  simp [native,key,L,T,rowAt,F]

def usedArg : Key ⊕ Low Name Key → List Name
  | .inl _ => []
  | .inr a => [a.sym]

def used : Entry Name Key → List Name
  | .inl _ => []
  | .inr (.inl a) => [a.sym]
  | .inr (.inr a) => a.sym :: a.vals.flatMap usedArg

theorem each {a : Entry Name Key} (H : guards r w u a) {s} (m : s ∈ used a) :
    guard r w u s := by
  rcases a with x|x|x
  · contradiction
  · simp [used] at m; subst s; exact H
  · rcases List.mem_cons.mp m with e|e
    · subst s; exact H.1
    obtain ⟨z,h,t⟩ := List.mem_flatMap.mp e
    cases z with
    | inl => contradiction
    | inr i => simp [usedArg] at t; subst s; exact H.2 _ h

-- Keep every earlier cut while extending only the current block.
def raiseCut (c : Cuts b r) (d : Nat) (h : b ≤ d) : Cuts d r where
  cut := fun i => if i = r then d else c.cut i
  top := by simp
  mono := by
    intro i j ij jr
    have L := c.mono i j ij jr
    have K := c.top
    split <;> split <;> grind

-- References are read from the actual lists of instantiated arguments.
-- A recursive witness returns the very symbol used by the parent.
-- This is closure for the local tables, not yet BM4Section.admitted.
def Closed (r : Nat) : Nat → (x : Spot) → Cuts (lvl x) r → Prop
  | 0, _, _ => False
  | n+1, x, a =>
    col x = r ∧ ∃ es, Built a x es ∧
      ∀ s ∈ es.flatMap used, s.1 = r →
        passes s.2 (nu x.w x.v x.v) = true ∧
        ∃ (v : Nat) (h : v < x.w.length) (l : lvl x ≤ level x.w v),
          x.v < v ∧ level x.w v ≤ lvl x + 1 ∧ caller x.w v = some x.v ∧
          s.2 = extend (lvl x) (nu x.w v v) ∧
          Closed r n (point x.good h) (raiseCut a _ l)

theorem close (n : Nat) (x : Spot) (a : Cuts (lvl x) r) (t : col x = r)
    (bound : ∀ i, i < x.w.length → colour x.w i ≤ r)
    (fuel : x.w.length - x.v ≤ n) : Closed r n x a := by
  induction n generalizing x with
  | zero => have := x.inside; omega
  | succ n ih =>
    obtain ⟨es,B⟩ := build a x rfl t bound
    rw [Closed]
    refine ⟨t,es,B,?_⟩
    intro s m i
    obtain ⟨z,h,k⟩ := List.mem_flatMap.mp m
    obtain ⟨P,v,L,H,C,D,Q,E⟩ := each (B.2.1 z h) k i
    have l : lvl x ≤ level x.w v := by unfold lvl; omega
    refine ⟨P,v,H,l,L,by unfold lvl; omega,Q,?_,?_⟩
    · rw [E,nu,nu,staged _ _ l]
      rfl
    · exact ih (point x.good H) (raiseCut a _ l) C bound (by simp [point]; omega)

theorem cutIndependent {d : Cuts b r} {x y : Spot} {es fs gs hs}
    (l : Built c x es) (h : Built c y fs)
    (l' : Built d x gs) (h' : Built d y hs) :
    signList (env c) es fs = signList (env d) gs hs := by
  rw [sign c l h,sign d l' h']

theorem recursiveLists (x : Spot) (a : Cuts (lvl x) r) (t : col x = r)
    (bound : ∀ i, i < x.w.length → colour x.w i ≤ r) :
    Closed r (x.w.length - x.v) x a :=
  close _ x a t bound (Nat.le_refl _)

-- A lower-colour call carries both an earlier exit and a return.
def mixed : Word := [(0,0,0),(1,1,1),(2,2,0),(3,1,1),(3,0,0)]

theorem mixedReturn :
    accepted mixed true = true ∧ caller mixed 3 = some 1 ∧
    (localCall mixed 0 1 2).values = [[[0],[0]],[[1],[1]]] ∧
    (localCall mixed 1 1 2).values = [[[1],[1]]] ∧
    passes (nu mixed 1 3) (nu mixed 1 1) = true := by
  decide +kernel

#print axioms mixedReturn
#print axioms build
#print axioms tailGuard
#print axioms nativeSign
#print axioms cutIndependent
#print axioms recursiveLists
end BM4Supply
