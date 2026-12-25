import BM4Exits

namespace BM4Stored
open BM4Scan hiding image
open BM4Last hiding argSign
open BM4Section BM4Transport BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Record BM4Balance BM4Tie.Branching
open BM4Joint (Side argSign flatCmp one image branchKey)
variable {r n m a b : Nat} {p q z w : Spot} {c : Cuts a r} {d : Cuts b r}
variable {X Y : Side} {C : Nat → Nat → Ordering}

-- The data of a side used to interpret keys do not depend
-- on the particular representation of a subtree by a word.
def reset (X : Side) (z : Spot) : Side := { X with lev := level z.w, tag := colour z.w }

theorem single (X Y : Side) (C : Nat → Nat → Ordering) (z w : Spot) :
    argSign X Y C (native z) (native w) =
    flatCmp (reset X z) (reset Y w) C (BM4Joint.root z) (BM4Joint.root w) := by
  let i : Branch := (z.v,children z.w z.v)
  let j : Branch := (w.v,children w.w w.v)
  change argSign (reset X z) (reset Y w) C (branchKey (reset X z) i)
    (branchKey (reset Y w) j) = _
  rw [argSign,BM4Joint.placeKey,BM4Joint.placeKey,compareCode]
  rfl

theorem less (X Y : Side) (C : Nat → Nat → Ordering) {i : Nat}
    (l : lvl z < X.base + i) (h : Y.base + i ≤ lvl w) :
    argSign X Y C (native z) (native w) = .lt := by
  rw [single]
  exact BM4Joint.earlierLeft _ _ _ (d:=i) _ _ l h

theorem greater (X Y : Side) (C : Nat → Nat → Ordering) {i : Nat}
    (l : X.base + i ≤ lvl z) (h : lvl w < Y.base + i) :
    argSign X Y C (native z) (native w) = .gt := by
  rw [single]
  exact BM4Joint.earlierRight _ _ _ (d:=i) _ _ l h

theorem forest (p q : Spot) (a b : Nat) (C : Nat → Nat → Ordering) (f g : Forest) :
    flatCmp (BM4Joint.side p a) (BM4Joint.side q b) C f g =
    List.compareLex (argSign (BM4Joint.side p a) (BM4Joint.side q b) C)
      ((BM4Tie.Side.row p.w f).map BM4Exits.extract)
      ((BM4Tie.Side.row q.w g).map BM4Exits.extract) := by
  induction f generalizing g with
  | nil => cases g <;> first | rfl | simp [flatCmp,image,BM4Tie.Side.row] <;> split <;> rfl
  | node i u t _ ih =>
    cases g with
    | nil => simp [flatCmp,image,BM4Tie.Side.row]; split <;> rfl
    | node j v s =>
      rw [BM4Joint.resume,BM4Tie.Side.row,BM4Tie.Side.row,List.map_cons,List.map_cons,
        List.compareLex_cons_cons,ih]
      have E (p : Spot) (a : Nat) (i : Nat) (u : Forest) :
          BM4Exits.extract (BM4Tie.Side.root p.w i u) =
            branchKey (BM4Joint.side p a) (i,u) := by
        simp [BM4Exits.extract,BM4Tie.Side.root,BM4Tie.Side.serial,branchKey,
          BM4Joint.side,key,pre,flat]
      rw [E p a,E q b,argSign,BM4Joint.placeKey,BM4Joint.placeKey,compareCode]
      rfl

theorem rowRead (h : col p = col q) (a b : Nat) (C : Nat → Nat → Ordering) :
    reads (BM4Joint.head p a) (BM4Joint.head q b)
      (fun i j => C (Sum.elim id id i) (Sum.elim id id j)) =
    List.compareLex (argSign (BM4Joint.side p a) (BM4Joint.side q b) C)
      (BM4Exits.exits p) (BM4Exits.exits q) := by
  rw [BM4Exits.exits,BM4Exits.exits,rowAt,rowAt,← forest p q a b C (children p.w p.v) (children q.w q.v)]
  have E := BM4Joint.showBoth (BM4Joint.side p a) (BM4Joint.side q b) C
    (i:=p.v) (j:=q.v) (children p.w p.v) (children q.w q.v)
    (Nat.le_refl _) (Nat.le_refl _)
  simp only [BM4Joint.side,lvl,Nat.sub_self,Std.compare_self,Ordering.eq_then] at E
  unfold col at h
  rw [h,Std.compare_self,Ordering.eq_then] at E
  refine Eq.trans ?_ E
  have W := compareCode C (image (BM4Joint.side p a) (BM4Joint.root p)) (image (BM4Joint.side q b) (BM4Joint.root q))
  refine Eq.trans ?_ W
  rw [BM4Joint.rootCode,BM4Joint.rootCode]
  rfl

theorem boundary (c : Cuts a r) (k i : Nat) (l : i < r) :
    locate c.cut k r ≤ i ↔ k < c.cut i := by
  suffices ∀ j, j ≤ r → i < j → (locate c.cut k j ≤ i ↔ k < c.cut i) from
    this r (Nat.le_refl _) l
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro h g
    rw [locate]
    by_cases J : i = j
    · subst j
      have := blockBound c.cut k i
      split <;> omega
    · have M := c.mono i j (by omega) (by omega)
      have := ih (by omega) (by omega)
      split <;> omega

theorem priorCut (E : priorEnv c = priorEnv d) {i : Nat} (l : i < r) :
    c.cut i = d.cut i := by
  have H (k) : k < c.cut i ↔ k < d.cut i := by
    rw [← boundary c k i l,← boundary d k i l]
    change (env c).block [[k]] ≤ i ↔ (env d).block [[k]] ≤ i
    rw [BM4Exits.Data.priorSign E]
  have := H (c.cut i)
  have := H (d.cut i)
  omega

theorem applyTable {A B D : Type} {R : A → Key → Prop} {S : B → Key → Prop}
    {xs ys us vs} (P : Together R xs us) (Q : Together S ys vs)
    (f : A → D) (g : B → D) (cmp : Cmp D)
    (H : ∀ i ∈ xs, ∀ j ∈ ys, ∀ k l, R i k → S j l →
      cmp (f i) (g j) = argSign X Y C k l)
    (i : Nat) (hi : i < us.length) (j : Nat) (hj : j < vs.length) :
    diagramOf cmp (xs.map f) (ys.map g) (.inl i) (.inr j) =
    argSign X Y C (atKey us i) (atKey vs j) := by
  have L : i < xs.length := by rw [childCount P]; exact hi
  have M : j < ys.length := by rw [childCount Q]; exact hj
  have Z := atIndex P i
  have W := atIndex Q j
  rw [List.getElem?_eq_getElem L,List.getElem?_eq_getElem hi] at Z
  rw [List.getElem?_eq_getElem M,List.getElem?_eq_getElem hj] at W
  cases Z with | some e =>
    cases W with | some h =>
      simp only [diagramOf,entryAt,List.getElem?_map,List.getElem?_eq_getElem L,
        List.getElem?_eq_getElem M,Option.map_some,atKey,
        List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
      exact H _ (List.getElem_mem L) _ (List.getElem_mem M) _ _ e h

variable {es fs : Row} {P : Family Ref Ref}
structure Link (c : Cuts a r) (d : Cuts b r) (X Y : Side)
    (C : Nat → Nat → Ordering) (es fs : Row) (P : Family Ref Ref) where
  F : Name → Ref
  G : Name → Ref
  f : Key → Ref
  g : Key → Ref
  left : X.base = a
  right : Y.base = b
  first : X.cut = floor c
  second : Y.cut = floor d
  envEq : priorEnv c = priorEnv d
  keys : ∀ i ∈ es.flatMap BM4Record.keys, ∀ j ∈ fs.flatMap BM4Record.keys,
    (∃ z, lvl z < a ∧ native z = i) → (∃ w, lvl w < b ∧ native w = j) → P.ord (f i) (g j) = argSign X Y C i j
  currentCase : ∀ {s t : Name} {z w : Spot}, s ∈ current r es → t ∈ current r fs →
    Named (BM4Supply.meaning c) a s z → Named (BM4Supply.meaning d) b t w →
    BM4Last.step a z → BM4Last.step b w → ∀ i, lvl z = a + i → lvl w = b + i →
    ∀ M, (i = 0 ∨ BM4Joint.diagram s.2.arity t.2.arity M) →
    (∀ k ∈ args s.2.code, ∀ j ∈ args t.2.code,
      M (.inl k) (.inr j) =
        argSign X Y C (atKey (call (c.cut s.1) a z).values k)
          (atKey (call (d.cut t.1) b w).values j)) →
    P.tab.entry (F s) (G t) M = argSign X Y C (native z) (native w)
  table : ∀ s ∈ es.flatMap used, ∀ t ∈ fs.flatMap used, (s.1 = t.1 → s.1 < r) → ∀ M,
    P.tab.entry (F s) (G t) M = (env c).tab.entry s t M

namespace Link
variable (L : Link c d X Y C es fs P)

theorem application {s t : Name} (S : s ∈ es.flatMap used) (T : t ∈ fs.flatMap used)
    (Z : Named (BM4Supply.meaning c) a s z) (W : Named (BM4Supply.meaning d) b t w)
    (I : BM4Last.step a z) (J : BM4Last.step b w) (i : Nat)
    (U : lvl z = a + i) (V : lvl w = b + i) (M : Matrix)
    (check : s ∈ current r es → t ∈ current r fs →
      i = 0 ∨ BM4Joint.diagram s.2.arity t.2.arity M)
    (eq : ∀ k ∈ args s.2.code, ∀ j ∈ args t.2.code,
      M (.inl k) (.inr j) =
        argSign X Y C (atKey (call (c.cut s.1) a z).values k)
          (atKey (call (d.cut t.1) b w).values j)) :
    P.tab.entry (L.F s) (L.G t) M = argSign X Y C (native z) (native w) := by
  have bound : s.1 ≤ r := Z.ok
  by_cases both : s.1 = r ∧ t.1 = r
  · have l := memCurrent.mpr ⟨S,both.1⟩
    have j := memCurrent.mpr ⟨T,both.2⟩
    exact L.currentCase l j Z W I J i U V M (check l j) eq
  have diff : s.1 = t.1 → s.1 < r := by omega
  rw [L.table _ S _ T diff,single]
  have u : lvl z = (reset X z).base + i := U.trans (by rw [reset,L.left])
  have v : lvl w = (reset Y w).base + i := V.trans (by rw [reset,L.right])
  change (if s.1 = t.1 then reads s.2 t.2 M else compare s.1 t.1) = _
  split
  · rename_i h
    have A := diff h
    have B : t.1 < r := h ▸ A
    have D := lowerCut c s (Nat.le_of_lt A) (Nat.ne_of_lt A)
    have E := lowerCut d t (Nat.le_of_lt B) (Nat.ne_of_lt B)
    have K : c.cut s.1 = d.cut t.1 := (priorCut L.envEq A).trans (congrArg d.cut h)
    have H := BM4Joint.factor (reset X z) (reset Y w) C i (c.cut s.1)
      (BM4Joint.root z) (BM4Joint.root w) (by change _ ≤ X.cut; rw [L.first]; exact D)
      (by change _ ≤ Y.cut; rw [L.second,K]; exact E)
      (by change X.cut ≤ X.base; rw [L.left,L.first]; exact floorLe _)
      (by change Y.cut ≤ Y.base; rw [L.right,L.second]; exact floorLe _)
    have R := BM4Joint.rootSlice (reset X z) z i rfl rfl u
    have Q := BM4Joint.rootSlice (reset Y w) w i rfl rfl v
    unfold BM4Joint.argumentTable at H
    rw [R,Q] at H
    have l : call (c.cut s.1) a z = ⟨symbol (c.cut s.1) (BM4Open.rawAt z),
        names (c.cut s.1) (BM4Open.rawAt z)⟩ := localExact z.good _ _ _ Z.le z.inside I
    have j : call (d.cut t.1) b w = ⟨symbol (d.cut t.1) (BM4Open.rawAt w),
        names (d.cut t.1) (BM4Open.rawAt w)⟩ := localExact w.good _ _ _ W.le w.inside J
    have e : s.2 = (call (c.cut s.1) a z).head := Z.head
    have f : t.2 = (call (d.cut t.1) b w).head := W.head
    rw [l] at e eq
    rw [j,← K] at f eq
    rw [← H,e,f]
    apply onLists
    rw [e,f] at eq
    exact eq
  · rename_i h
    rw [BM4Joint.root,BM4Joint.root,BM4Joint.showBoth _ _ _ _ _
      (show (reset X z).base ≤ lvl z by omega) (show (reset Y w).base ≤ lvl w by omega)]
    have l : s.1 = col z := Z.colour
    have j : t.1 = col w := W.colour
    change _ = (compare (lvl z - (reset X z).base) (lvl w - (reset Y w).base)).then
      ((compare (col z) (col w)).then _)
    rw [show lvl z - (reset X z).base = i by omega,show lvl w - (reset Y w).base = i by omega,
      Std.compare_self,Ordering.eq_then,← l,← j]
    exact (BM4Exits.thenNe _ _ (fun e => h (Std.LawfulEqOrd.compare_eq_iff_eq.mp e))).symm

theorem readyAt {s : Name} (Z : Named (BM4Supply.meaning c) a s z)
    (I : BM4Last.step a z) (i : Nat) (h : i ∈ args s.2.code) :
    i < (call (c.cut s.1) a z).values.length := by
  have E : s.2 = (call (c.cut s.1) a z).head := Z.head
  rw [E] at h
  exact isReady z.good _ _ _ Z.le z.inside I _ h

theorem point {i j k l : Key} (m : i ∈ es.flatMap BM4Record.keys)
    (o : j ∈ fs.flatMap BM4Record.keys) (H : OldAt (BM4Supply.meaning c) a i k)
    (G : OldAt (BM4Supply.meaning d) b j l) :
    P.ord (L.f i) (L.g j) = argSign X Y C k l := by
  rw [← show i = k from H.2.1,← show j = l from G.2.1]
  exact L.keys _ m _ o (by rw [show i = k from H.2.1];exact H.2.2)
    (by rw [show j = l from G.2.1];exact G.2.2)

theorem low {s t : Low Name Key}
    (S : s.sym ∈ es.flatMap used) (T : t.sym ∈ fs.flatMap used)
    (H : ∀ i ∈ s.vals, i ∈ es.flatMap BM4Record.keys)
    (G : ∀ j ∈ t.vals, j ∈ fs.flatMap BM4Record.keys)
    (Z : LowAt (BM4Supply.meaning c) a s z) (W : LowAt (BM4Supply.meaning d) b t w) :
    lowCmp P (liftApp L.F L.f s) (liftApp L.G L.g t) =
      argSign X Y C (native z) (native w) := by
  apply L.application S T Z.symbol W.symbol
    (.inl Z.level) (.inl W.level) 0 Z.level W.level
  · exact fun _ _ => .inl rfl
  intro i hi j hj
  exact applyTable Z.args W.args L.f L.g P.ord
    (fun _ m _ o _ _ => L.point (H _ m) (G _ o))
    i (readyAt Z.symbol (.inl Z.level) i hi) j (readyAt W.symbol (.inl W.level) j hj)

theorem arg {s t : Key ⊕ Low Name Key} {k l : Key}
    (S : ∀ i ∈ usedArg s, i ∈ es.flatMap used)
    (T : ∀ i ∈ usedArg t, i ∈ fs.flatMap used)
    (H : ∀ i ∈ keysArg s, i ∈ es.flatMap BM4Record.keys)
    (G : ∀ j ∈ keysArg t, j ∈ fs.flatMap BM4Record.keys)
    (Z : ArgAt (BM4Supply.meaning c) a s k) (W : ArgAt (BM4Supply.meaning d) b t l) :
    highArgs P (raiseArgs L.F L.f s) (raiseArgs L.G L.g t) = argSign X Y C k l := by
  cases s <;> cases t
  · exact L.point (H _ (by simp [keysArg])) (G _ (by simp [keysArg])) Z W
  · obtain ⟨_,_,u,h,rfl⟩ := Z
    obtain ⟨v,j,rfl⟩ := W
    exact (less X Y C (i:=0) (z:=u) (w:=v) (by rw [L.left]; exact h)
      (by rw [L.right,j.level]; exact Nat.le_refl _)).symm
  · obtain ⟨u,h,rfl⟩ := Z
    obtain ⟨_,_,v,j,rfl⟩ := W
    exact (greater X Y C (i:=0) (z:=u) (w:=v) (by rw [L.left,h.level]; exact Nat.le_refl _)
      (by rw [L.right]; exact j)).symm
  · obtain ⟨u,h,rfl⟩ := Z
    obtain ⟨v,j,rfl⟩ := W
    exact L.low (S _ (by simp [usedArg])) (T _ (by simp [usedArg])) H G h j

def HighLaw :=
  ∀ {s t : High Name Key} {z w : Spot},
    Sum.inr (Sum.inr s) ∈ es → Sum.inr (Sum.inr t) ∈ fs →
    HighAt (BM4Supply.meaning c) a s z → HighAt (BM4Supply.meaning d) b t w →
    s.sym ∈ current r es → t.sym ∈ current r fs →
    BM4Joint.diagram s.sym.2.arity t.sym.2.arity
      (diagramOf (highArgs P) (s.vals.map (raiseArgs L.F L.f)) (t.vals.map (raiseArgs L.G L.g)))

theorem high (law : L.HighLaw) {s t : High Name Key}
    (m : Sum.inr (Sum.inr s) ∈ es) (o : Sum.inr (Sum.inr t) ∈ fs)
    (S : ∀ i ∈ used (.inr (.inr s)), i ∈ es.flatMap used)
    (T : ∀ i ∈ used (.inr (.inr t)), i ∈ fs.flatMap used)
    (H : ∀ i ∈ s.vals.flatMap keysArg, i ∈ es.flatMap BM4Record.keys)
    (G : ∀ j ∈ t.vals.flatMap keysArg, j ∈ fs.flatMap BM4Record.keys)
    (Z : HighAt (BM4Supply.meaning c) a s z) (W : HighAt (BM4Supply.meaning d) b t w) :
    highCmp P (raiseHigh L.F L.f s) (raiseHigh L.G L.g t) =
      argSign X Y C (native z) (native w) := by
  have I := S s.sym (by simp [used])
  have J := T t.sym (by simp [used])
  apply L.application I J Z.symbol W.symbol
    (.inr Z.level) (.inr W.level) 1 Z.level W.level
  · exact fun h g => .inr (law m o Z W h g)
  intro i hi j hj
  refine applyTable Z.args W.args (raiseArgs L.F L.f) (raiseArgs L.G L.g) (highArgs P) ?_
    i (readyAt Z.symbol (.inr Z.level) i hi) j (readyAt W.symbol (.inr W.level) j hj)
  intro x m y o k l
  exact L.arg (fun _ h => S _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,m,h⟩)))
    (fun _ h => T _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,o,h⟩)))
    (fun _ h => H _ (List.mem_flatMap.mpr ⟨_,m,h⟩))
    (fun _ h => G _ (List.mem_flatMap.mpr ⟨_,o,h⟩))

theorem entry (law : L.HighLaw) {s t} (m : s ∈ es) (o : t ∈ fs)
    (Z : Denotes (BM4Supply.meaning c) a s z) (W : Denotes (BM4Supply.meaning d) b t w) :
    order P (liftEntry L.F L.f s) (liftEntry L.G L.g t) =
      argSign X Y C (native z) (native w) := by
  have S : ∀ i ∈ used s, i ∈ es.flatMap used :=
    fun _ e => List.mem_flatMap.mpr ⟨_,m,e⟩
  have T : ∀ i ∈ used t, i ∈ fs.flatMap used :=
    fun _ e => List.mem_flatMap.mpr ⟨_,o,e⟩
  have H : ∀ i ∈ BM4Record.keys s, i ∈ es.flatMap BM4Record.keys :=
    fun _ e => List.mem_flatMap.mpr ⟨_,m,e⟩
  have G : ∀ i ∈ BM4Record.keys t, i ∈ fs.flatMap BM4Record.keys :=
    fun _ e => List.mem_flatMap.mpr ⟨_,o,e⟩
  have lt (i) (l : lvl z < a+i) (h : b+i ≤ lvl w) :=
    (less X Y C (i:=i) (z:=z) (w:=w) (by rw [L.left];exact l) (by rw [L.right];exact h)).symm
  have gt (i) (l : a+i ≤ lvl z) (h : lvl w < b+i) :=
    (greater X Y C (i:=i) (z:=z) (w:=w) (by rw [L.left];exact l) (by rw [L.right];exact h)).symm
  rcases s with s|s|s <;> rcases t with t|t|t
  · exact L.point (H _ (by simp [BM4Record.keys])) (G _ (by simp [BM4Record.keys]))
      ⟨Z.1,Z.2.1,z,Z.2.2,rfl⟩ ⟨W.1,W.2.1,w,W.2.2,rfl⟩
  · exact lt 0 Z.2.2 (Nat.le_of_eq W.level.symm)
  · exact lt 0 Z.2.2 (by rw [W.level]; omega)
  · exact gt 0 (Nat.le_of_eq Z.level.symm) W.2.2
  · exact L.low (S _ (by simp [used])) (T _ (by simp [used])) H G Z W
  · exact lt 1 (by rw [Z.level]; omega) (Nat.le_of_eq W.level.symm)
  · exact gt 0 (by rw [Z.level]; omega) W.2.2
  · exact gt 1 (Nat.le_of_eq Z.level.symm) (by rw [W.level]; omega)
  · exact L.high law m o S T H G Z W

theorem row (law : L.HighLaw) (B : Built c p es) (D : Built d q fs) :
    signList P (es.map (liftEntry L.F L.f)) (fs.map (liftEntry L.G L.g)) =
    List.compareLex (argSign X Y C) (BM4Exits.exits p) (BM4Exits.exits q) := by
  obtain ⟨xs,H,E⟩ := B.2.2
  obtain ⟨ys,K,F⟩ := D.2.2
  rw [BM4Exits.exits,BM4Exits.exits,← E,← F,List.map_map,List.map_map]
  suffices ∀ {is js us vs}, Together (Denotes (BM4Supply.meaning c) a) is us →
      Together (Denotes (BM4Supply.meaning d) b) js vs →
      (∀ i ∈ is, i ∈ es) → (∀ j ∈ js, j ∈ fs) →
      signList P (is.map (liftEntry L.F L.f)) (js.map (liftEntry L.G L.g)) =
        List.compareLex (argSign X Y C) (us.map (BM4Exits.extract ∘ raw))
          (vs.map (BM4Exits.extract ∘ raw)) from this H K (fun _ t => t) (fun _ t => t)
  intro is js us vs M
  induction M generalizing js vs with
  | nil => intro N _ _; cases N <;> rfl
  | cons h _ ih =>
    intro N U V
    cases N with
    | nil => rfl
    | cons k J =>
      simp only [signList,List.map_cons,List.compareLex_cons_cons,Function.comp_apply,BM4Exits.recover]
      rw [L.entry law (U _ (by simp)) (V _ (by simp)) h k]
      exact congrArg (Ordering.then _) (ih J (fun _ t => U _ (List.mem_cons_of_mem _ t))
        (fun _ t => V _ (List.mem_cons_of_mem _ t)))
end Link

-- Mixed rows index point parameters after the stored names.
structure Data (r : Nat) where
  level : Nat
  c : Cuts level r
  es : Row
  f : BM4Exits.MapK

namespace Data
variable (x y : Data r)
def old := BM4Record.prior x.c x.es
def pts := labels x.c x.es
def atKey (s : Bool) (k : Key) : Ref := (s,pt x.c x.es k)
def blk (k : Key) := (env x.c).block k

theorem earlier {k} (m : k ∈ x.es.flatMap BM4Record.keys) (e : x.blk k ≠ r) : Sum.inr k ∈ x.old := by
  change (env x.c).block k ≠ r at e
  simp [old,BM4Record.prior,e]
  exact List.mem_flatMap.mp (m)

theorem later {k} (m : k ∈ x.es.flatMap BM4Record.keys) (e : x.blk k = r) : k ∈ x.pts :=
  (memLabels _).mpr ⟨m,e⟩

def Seen (e : Env Prior) (s : Bool) (w : Pair) :=
  (side w s).old = x.old.map e.info

theorem blockAt {s : Bool} {w : Pair} (h : x.Seen (priorEnv x.c) s w)
    {k} (m : k ∈ x.es.flatMap BM4Record.keys) :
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

open BM4Exits.Data (priorSign)
def Placed (d : Nat) :=
  floor x.c = d ∧ ∀ k, (lev k < d → x.f k = .inl k) ∧
    (d ≤ lev k → ∃ j, x.f k = .inr j)

theorem ordSign {d : Nat} {w : Pair} (E : priorEnv x.c = priorEnv y.c)
    (X : x.Placed d) (Y : y.Placed d) (D : x.Grid y w)
    {k l} (m : k ∈ x.es.flatMap BM4Record.keys) (o : l ∈ y.es.flatMap BM4Record.keys) :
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



def atName (s : Bool) (i : Name) : Ref := (s,gen x.c x.es i)

theorem index {i : Name} (m : i ∈ x.es.flatMap used) (l : i.1 < r) :
    Sum.inl i ∈ x.old := by
  simp [old,BM4Record.prior,Nat.ne_of_lt l]
  exact List.mem_flatMap.mp m

theorem tag {i : Name} (m : i ∈ x.es.flatMap used) (le : i.1 ≤ r)
    {W : Pair} {s : Bool} (h : x.Seen (priorEnv x.c) s W) :
    block r W (x.atName s i) = i.1 := by
  rcases Nat.eq_or_lt_of_le le with l|l
  · simp [atName,gen,l,block]
  unfold Seen old at h
  simp only [atName,gen,Nat.ne_of_lt l,↓reduceIte,block,descriptor,h,List.getElem?_map]
  have A := x.index m l
  unfold old at A
  rw [atIndexOf A]
  change (2*i.1)/2 = _
  omega

theorem table {W : Pair} (D : x.Grid y W) {i j : Name}
    (m : i ∈ x.es.flatMap used) (o : j ∈ y.es.flatMap used)
    (a : i.1 ≤ r) (b : j.1 ≤ r) (diff : i.1 = j.1 → i.1 < r) (M : Matrix) :
    (family r W).tab.entry (x.atName false i) (y.atName true j) M =
      (env x.c).tab.entry i j M := by
  simp only [family,x.tag m a D.left,y.tag o b D.right]
  by_cases e : i.1 = j.1
  · have l := diff e
    have k : j.1 < r := e ▸ l
    rw [e,Std.compare_self,Ordering.eq_then]
    simp only [atName,gen,Nat.ne_of_lt l,Nat.ne_of_lt k,↓reduceIte,sameGen,rect,D.oldGrid]
    exact congrFun (BM4Expand.gridAt (priorEnv x.c).entry (fun _ => .eq)
      (atIndexOf (x.index m l)) (atIndexOf (y.index o k))) M
  · exact BM4Exits.thenNe _ _ (fun h => e (Std.LawfulEqOrd.compare_eq_iff_eq.mp h)) |>.trans
      (by simp [env,e])
end Data

def stored (r : Nat) (es : Row) := ∀ s ∈ es.flatMap used, s.1 < r

def atSide (p : Spot) (c : Cuts (lvl p) r) (es : Row) (u : Nat → Nat) : Data r :=
  ⟨_,c,es,BM4Exits.pos (floor c) (BM4Open.rawAt p) u⟩

theorem oldSign (p q : Spot) (i j : Nat) (u v : Nat → Nat) (l : lvl z < lvl p)
    (h : lvl w < lvl q) :
    BM4Bind.ord (BM4Exits.pos i (BM4Open.rawAt p) u (native z))
      (BM4Exits.pos j (BM4Open.rawAt q) v (native w)) =
    argSign (BM4Joint.side p i) (BM4Joint.side q j) (fun k t => compare (u k) (v t))
      (native z) (native w) := by
  rw [single]
  change level z.w z.v < level p.w p.v at l
  change level w.w w.v < level q.w q.v at h
  simp only [flatCmp,BM4Joint.root,one,image,reset,BM4Joint.side,lvl,ite_eq_left l,
    ite_eq_left h,treeCmp,BM4Joint.out,BM4Open.rawAt,exactBody p.good _ p.inside,
    exactBody q.good _ q.inside,BM4Exits.pos,BM4Bind.cut,
    show lev (native z) = level z.w z.v from rfl,show lev (native w) = level w.w w.v from rfl]
  split <;> split <;> simp [markAt,payload,BM4Bind.ord,place,ext,sumCmp,BM4Last.native]

variable {l : Cuts (lvl p) r} {k : Cuts (lvl q) r}

theorem positions (l : Cuts (lvl p) r) (es : Row) (u : Nat → Nat) :
    (atSide p l es u).Placed (floor l) := by
  refine ⟨rfl,fun i => ⟨?_,?_⟩⟩
  · intro h; simp [atSide,BM4Exits.pos,BM4Bind.cut,h,place]
  · intro h; simp [atSide,BM4Exits.pos,BM4Bind.cut,Nat.not_lt.mpr h,place]

def link (E : priorEnv l = priorEnv k) (B : Built l p es) (A : Built k q fs)
    (U : stored r es ∨ stored r fs)
    (u v : Nat → Nat) {W : Pair} (D : (atSide p l es u).Grid (atSide q k fs v) W) :
    Link l k (BM4Joint.side p (floor l)) (BM4Joint.side q (floor k))
      (fun i j => compare (u i) (v j)) es fs (family r W) where
  F := (atSide p l es u).atName false
  G := (atSide q k fs v).atName true
  f := (atSide p l es u).atKey false
  g := (atSide q k fs v).atKey true
  left := rfl
  right := rfl
  first := rfl
  second := rfl
  envEq := E
  currentCase := by
    intro s t _ _ m o
    obtain ⟨h,i⟩ := memCurrent.mp m
    obtain ⟨j,k⟩ := memCurrent.mp o
    exact False.elim (U.elim (fun a => (Nat.ne_of_lt (a s h)) i)
      (fun a => (Nat.ne_of_lt (a t j)) k))
  table := fun _ h _ j => Data.table _ _ D h j (usedBound l B.1 h) (usedBound k A.1 j)
  keys := by
    rintro _ m _ o ⟨z,h,rfl⟩ ⟨w,j,rfl⟩
    have H := positions k fs v
    rw [← BM4Exits.sameFloor E] at H
    exact (Data.ordSign _ _ E (positions l es u) H D m o).trans
      (oldSign p q _ _ u v h j)

theorem expand (T : Tags) (W : Pair) (s : Bool) (x : Data r)
    (H : (side W s).tag = T.number (wires x.c x.es)) :
    BM4Last.expand T.book W s = x.es.map (liftEntry (x.atName s) (x.atKey s)) := by
  rw [BM4Last.expand,H,T.read,wires,List.map_map]
  apply List.map_congr_left
  rintro (z|z|z) _
  · rfl
  · simp [Function.comp_def,liftEntry,liftApp,Data.atName,Data.atKey]
  · simp [Function.comp_def,liftEntry,raiseHigh,liftApp,raiseArgs,Data.atName]
    intro i _
    cases i <;> simp [liftApp,Data.atName,Data.atKey]

def term (T : Tags) (l : Cuts a r) (es : Row) (n : Nat) :=
  rowTree T l es ([] : List (Kid n))

theorem comparison (T : Tags) (zs : List (Kid n)) (ws : List (Kid m)) (E : priorEnv l = priorEnv k)
    (B : Built l p es) (D : Built k q fs) (U : stored r es ∨ stored r fs)
    (h : col p = col q) (u v : Nat → Nat) :
    BM4Placement.bodySign (rules r T.book) (priorEnv l) compare
      (BM4Bind.body (floor l) (BM4Open.rawAt p) (rowTree T l es zs))
      (BM4Bind.body (floor k) (BM4Open.rawAt q) (rowTree T k fs ws)) u v =
    reads (BM4Joint.head p (floor l)) (BM4Joint.head q (floor k)) (BM4Placement.mat u v) := by
  let x := atSide p l es u
  let y := atSide q k fs v
  let P := rules r T.book
  let e := priorEnv l
  let i := headMap id n x.f (head T l es zs)
  let j := headMap id m y.f (head T k fs ws)
  let W : Pair := ⟨BM4Section.view e i (cross e BM4Bind.ord n n (cmp P e n n (ext BM4Bind.ord)) i i),
    BM4Section.view e j (cross e BM4Bind.ord m m (cmp P e m m (ext BM4Bind.ord)) j j),
    cross e BM4Bind.ord n m (cmp P e n m (ext BM4Bind.ord)) i j,
    cross e BM4Bind.ord m n (cmp P e m n (ext BM4Bind.ord)) j i⟩
  have G : x.Grid y W := by
    constructor
    · simp [Data.Seen,W,i,headMap,frame,head,BM4Section.view,side,x,atSide,Data.old,e]
    · simp [Data.Seen,W,j,headMap,frame,head,BM4Section.view,side,y,atSide,Data.old,e,E]
    · simp [W,i,j,headMap,frame,head,BM4Section.cross,x,y,atSide,Data.old,e]
    · rfl
  unfold BM4Placement.bodySign BM4Bind.body
  rw [BM4Section.compose,BM4Section.compose]
  change cmp P e (n+1) (m+1) BM4Bind.ord (.inr i) (.inr j) = _
  rw [cmp]
  change signList (family r W) (BM4Last.expand T.book W false) (BM4Last.expand T.book W true) = _
  rw [expand T W false x rfl,expand T W true y rfl]
  have vac : (link E B D U u v G).HighLaw := by
    intro s t _ _ _ _ _ _ h g
    obtain ⟨m,i⟩ := memCurrent.mp h
    obtain ⟨o,j⟩ := memCurrent.mp g
    exact False.elim (U.elim (fun a => (Nat.ne_of_lt (a _ m)) i)
      (fun a => (Nat.ne_of_lt (a _ o)) j))
  refine ((link E B D U u v G).row vac B D).trans ?_
  exact (rowRead h _ _ (fun i j => compare (u i) (v j))).symm

variable {T : Tags}

theorem empty (U : stored r es) : current r es = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s h
  obtain ⟨m,e⟩ := memCurrent.mp h
  exact Nat.ne_of_lt (U _ m) e

theorem real (T : Tags) (n : Nat) (B : Built l p es) (U : stored r es) (h : col p = r) :
    Real T r (n+1) p l (term T l es n) := by
  refine ⟨h,_,[],B,?_,rfl⟩
  rw [empty U]
  exact .nil

theorem valid (T : Tags) (n : Nat) (B : Built l p es) (U : stored r es) :
    admitted (rules r T.book) (priorEnv l) (n+1) compare (term T l es n) := by
  have Z : Together (Match p l (Real T r n)) [] (current r es) := by
    rw [empty U]; exact .nil
  refine ⟨fun _ h => False.elim (List.not_mem_nil h),?_,fun _ h => False.elim (List.not_mem_nil h)⟩
  apply BM4Expand.Children.checked B Z
  exact ⟨childCount Z,fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem passes (T : Tags) (n m : Nat) (E : priorEnv l = priorEnv k)
    (B : Built l p es) (D : Built k q fs) (U : stored r es) (V : stored r fs)
    (h : col p = r) (g : col q = r) :
    BM4Floor.testAt T l p q (term T l es n) (term T k fs m) = true := by
  have F := BM4Exits.sameFloor E
  have H := exactSupport (real T n B U h)
  have G := exactSupport (real T m D V g)
  rw [← F] at G
  have A := (BM4Bind.full 0 H).1
  have J := (BM4Bind.full 0 G).1
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ H] at A
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ G] at J
  apply (BM4Placement.testIff ..).mpr
  refine ⟨fun i z => (BM4Names.full _ i).mp z,fun i z => (BM4Names.full _ i).mp z,A,J,?_⟩
  intro u v _ _
  have K := comparison T ([] : List (Kid n)) ([] : List (Kid m)) E B D (.inl U) (h.trans g.symm) u v
  rw [← F] at K
  exact K

def Base (T : Tags) (n : Nat) (p : Spot) (l : Cuts (lvl p) r) (x : Tree Prior (n+1) Key) :=
  col p = r ∧ ∃ es, Built l p es ∧ stored r es ∧ x = term T l es n

theorem noKids {i : Nat} {zs : List (Kid i)}
    (B : Built l p es) (Z : Together (Match p l (Real T r i)) zs (current r es))
    (H : zs = []) : stored r es := by
  have L := childCount Z
  rw [H,List.length_nil] at L
  intro s m
  have A := usedBound l B.1 m
  apply Nat.lt_of_le_of_ne A
  intro e
  have N : s ∈ current r es := memCurrent.mpr ⟨m,e⟩
  rw [List.eq_nil_of_length_eq_zero L.symm] at N
  contradiction

theorem stageOne {x : Tree Prior 1 Key} (H : Real T r 1 p l x) : Base T 0 p l x := by
  obtain ⟨h,es,zs,B,Z,rfl⟩ := H
  have J : zs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,U⟩ := memberOfPair Z m
    contradiction
  subst zs
  exact ⟨h,_,B,noKids B Z rfl,rfl⟩

theorem full {x : Tree Prior (n+1) Key} {y : Tree Prior (m+1) Key}
    (H : Base T n p l x) (G : Base T m q k y) (E : priorEnv l = priorEnv k) :
    admitted (rules r T.book) (priorEnv l) (n+1) compare x ∧
    admitted (rules r T.book) (priorEnv k) (m+1) compare y ∧
    BM4Floor.testAt T l p q x y = true ∧
    cmp (rules r T.book) (priorEnv l) (n+1) (m+1) compare x y =
      compare (BM4Open.nativeSign p) (BM4Open.nativeSign q) := by
  obtain ⟨h,es,B,U,rfl⟩ := H
  obtain ⟨g,fs,D,V,rfl⟩ := G
  have K := passes T n m E B D U V h g
  have A := exactSupport (real T m D V g)
  rw [← BM4Exits.sameFloor E] at A
  exact ⟨valid T n B U,valid T m D V,K,BM4Floor.signs (exactSupport (real T n B U h)) A K⟩

theorem firstStage {x y : Tree Prior 1 Key}
    (H : Real T r 1 p l x) (G : Real T r 1 q k y) (E : priorEnv l = priorEnv k) :
    admitted (rules r T.book) (priorEnv l) 1 compare x ∧
    admitted (rules r T.book) (priorEnv k) 1 compare y ∧
    BM4Floor.testAt T l p q x y = true ∧
    cmp (rules r T.book) (priorEnv l) 1 1 compare x y =
      compare (BM4Open.nativeSign p) (BM4Open.nativeSign q) :=
  full (stageOne H) (stageOne G) E


theorem oneSide {x : Tree Prior (n+1) Key} {y : Tree Prior (m+1) Key}
    (H : Real T r (n+1) p l x) (G : Real T r (m+1) q k y)
    (E : priorEnv l = priorEnv k) (U : Base T n p l x ∨ Base T m q k y) :
    BM4Floor.testAt T l p q x y = true := by
  have F := BM4Exits.sameFloor E
  have L := exactSupport H
  have R := exactSupport G
  rw [← F] at R
  have A := (BM4Bind.full 0 L).1
  have J := (BM4Bind.full 0 R).1
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ L] at A
  rw [BM4Floor.floorNames,BM4Floor.floorBody _ _ R] at J
  apply (BM4Placement.testIff ..).mpr
  refine ⟨fun i z => (BM4Names.full _ i).mp z,fun i z => (BM4Names.full _ i).mp z,A,J,?_⟩
  intro u v _ _
  rcases U with ⟨h,es,B,U,rfl⟩|⟨g,fs,D,V,rfl⟩
  · obtain ⟨g,fs,ws,D,_,rfl⟩ := G
    have K := comparison T ([] : List (Kid n)) ws E B D (.inl U) (h.trans g.symm) u v
    rw [← F] at K
    exact K
  · obtain ⟨h,es,zs,B,_,rfl⟩ := H
    have K := comparison T zs ([] : List (Kid m)) E B D (.inr V) (h.trans g.symm) u v
    rw [← F] at K
    exact K

theorem candidateTwo {zs : List (Kid 1)} (B : Built l p es)
    (Z : Together (Match p l (Real T r 1)) zs (current r es)) :
    candidate (rules r T.book) (priorEnv l) compare 1 (head T l es zs) := by
  apply BM4Expand.Children.checked B Z
  refine ⟨childCount Z,?_,?_⟩
  · intro i hi g
    have M := atIndex Z i
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem g] at M
    cases M with
    | some a =>
      obtain ⟨_,_,_,_,_,_,N,U,_⟩ := a
      rw [U,N]; rfl
  intro i j hi hj u v f g U V
  have M := atIndex Z i
  have N := atIndex Z j
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem u] at M
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem v] at N
  cases M with | some s =>
    cases N with | some t =>
      obtain ⟨a,ha,o,x,_,_,J,F,X⟩ := s
      obtain ⟨b,hb,k,y,_,_,K,G,Y⟩ := t
      have P := BM4Expand.fixedPrior l (lvl (point p.good ha)) o
      have Q := BM4Expand.fixedPrior l (lvl (point p.good hb)) k
      have E := (firstStage X Y (P.trans Q.symm)).2.2.1
      unfold BM4Floor.testAt at E
      rw [P,stableFloor l (lvl (point p.good ha)) o] at E
      have D := (BM4Floor.oneFloor _ _ (BM4Floor.raised X) (BM4Floor.raised Y)).mp E
        _ _ (floorLe l) (floorLe l)
      rw [J] at U
      rw [K] at V
      rw [J,K,F,G]
      exact D f g U V

theorem secondStage {t : Tree Prior 2 Key} (H : Real T r 2 p l t) :
    admitted (rules r T.book) (priorEnv l) 2 compare t := by
  have root := exactSupport H
  have H' := H
  obtain ⟨_,es,zs,E,Z,rfl⟩ := H'
  let P := rules r T.book
  let e := priorEnv l
  have part (z) (hz : z ∈ zs) :
      fullBlock 1 z.1 z.2 ∧ admitted P e 1 BM4Bind.ord z.2 ∧
      BM4Section.opening P e compare 1 z.2 (head T l es zs) := by
    obtain ⟨s,m,v,hv,j,u,_,_,N,R,U⟩ := memberOfPair Z hz
    have K := BM4Floor.raised U
    have G := raisedBlock P e p (point p.good hv) l K
    obtain ⟨k,i⟩ := memCurrent.mp m
    have O := localOpening P e p (point p.good hv) l K root
    have D := BM4Expand.fixedPrior l (lvl (point p.good hv)) j
    have W := oneSide U H D (.inl (stageOne U))
    unfold BM4Floor.testAt at W
    rw [D,stableFloor l (lvl (point p.good hv)) j] at W
    have F := BM4Floor.signs K root (T:=T) W
    have A := (firstStage U U rfl).1
    rw [D] at A
    rw [R]
    exact ⟨G.1,G.2.mpr A,O.trans (F.trans (BM4Open.named E k i v hv N))⟩
  exact ⟨fun z hz => ⟨(part z hz).1,(part z hz).2.1⟩,candidateTwo E Z,
    fun z hz => (part z hz).2.2⟩


-- Bound stage by chains of calls at the last colour.
def Calls (w : Word) (r i j : Nat) :=
  i < j ∧ j < w.length ∧ colour w j = r ∧ caller w j = some i

def depthBound (w : Word) (r : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | n+1, i => ∀ j, Calls w r i j → depthBound w r n j

theorem construct (T : Tags) (p : Spot) (l : Cuts (lvl p) r)
    (h : col p = r) (B : ∀ i, i < p.w.length → colour p.w i ≤ r)
    (D : depthBound p.w r n p.v) : ∃ t, Real T r n p l t := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨es,E⟩ := build l p rfl h B
    have H (s : Name) (m : s ∈ current r es) :
        ∃ z, Match p l (Real T r n) z s ∧ True := by
      obtain ⟨k,i⟩ := memCurrent.mp m
      obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp k
      obtain ⟨_,v,L,V,F,U,Q,N⟩ := each (E.2.1 a ha) hs i
      have j : lvl p ≤ level p.w v := by unfold lvl; omega
      obtain ⟨u,M⟩ := ih (point p.good V) (raiseCut l _ j) F B (D v ⟨L,V,F,Q⟩)
      exact ⟨edge p v u,⟨v,V,j,u,L,Q,N,rfl,M⟩,trivial⟩
    obtain ⟨zs,Z,_⟩ := gather H
    exact ⟨rowTree T l es zs,h,es,zs,E,Z,rfl⟩

theorem fromWord (T : Tags) (p : Spot) (l : Cuts (lvl p) r)
    (h : col p = r) (B : ∀ i, i < p.w.length → colour p.w i ≤ r)
    (D : depthBound p.w r 2 p.v) :
    ∃ t, Real T r 2 p l t ∧ admitted (rules r T.book) (priorEnv l) 2 compare t := by
  obtain ⟨t,H⟩ := construct T p l h B D
  exact ⟨t,H,secondStage H⟩

namespace Example
def spot (i : Nat) (h : i < mixed.length) := point mixedReturn.1 h
def parent := spot 1 (by decide)
def up := spot 2 (by decide)
def child := spot 3 (by decide)
def last := spot 4 (by decide)
def cuts : Cuts (lvl parent) 1 :=
  ⟨id,rfl,fun _ _ h _ => h⟩
def small : Low Name Key := ⟨sym cuts child,[]⟩
def large : High Name Key := ⟨sym cuts up,[.inl (native last),.inr small]⟩
def row : Row := [.inr (.inr large)]

theorem supplied : Built cuts parent row := by
  refine ⟨⟨?_,by simp [row]⟩,?_,[up],.cons ?_ .nil,?_⟩
  · simp only [row,List.forall_mem_singleton]
    change highOk (env cuts) 1 large
    refine ⟨Nat.zero_le _,⟨by decide +kernel,?_⟩,?_⟩
    · exact .cons (by simp [highArgs,sumCmp]) (by simp)
    · simp only [large,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨⟨Nat.zero_lt_succ _,Nat.le_refl _⟩,
        Nat.le_refl _,⟨by decide +kernel,.nil⟩,by simp [small]⟩
  · simp only [row,List.forall_mem_singleton,guards,large,List.forall_mem_cons]
    refine ⟨fun h => False.elim (Nat.zero_ne_one h),trivial,?_⟩
    intro _
    exact ⟨by decide +kernel,3,by decide,by decide,rfl,.inl rfl,mixedReturn.2.1,by decide +kernel⟩
  · refine ⟨rfl,named cuts (x:=up) (Nat.zero_le _),?_⟩
    change Together (ArgAt (BM4Supply.meaning cuts) 1) large.vals (localCall mixed 0 1 2).values
    rw [mixedReturn.2.2.1]
    apply Together.cons
    · exact ⟨Nat.zero_lt_succ _,rfl,last,by decide,rfl⟩
    apply Together.cons
    · refine ⟨child,⟨rfl,named cuts (x:=child) (Nat.le_refl _),?_⟩,rfl⟩
      change Together _ [] (localCall mixed 1 1 3).values
      rw [show (localCall mixed 1 1 3).values = [] by decide +kernel]
      exact .nil
    exact .nil
  · rfl

def subcuts := raiseCut cuts (lvl child) (Nat.le_refl 1)
def leaf (T : Tags) := term T subcuts [] 0
def exampleTree (T : Tags) := rowTree T cuts row [edge parent 3 (leaf T)]

theorem nested (T : Tags) :
    Real T 1 2 parent cuts (exampleTree T) ∧
    admitted (rules 1 T.book) (priorEnv cuts) 2 compare (exampleTree T) := by
  have B : Built subcuts child [] := by
    refine ⟨by simp [allowed],by simp,[],.nil,?_⟩
    change [] = rowAt child
    decide +kernel
  have H := real T 0 B (by simp [stored]) (show col child = 1 by rfl)
  have W : Real T 1 2 parent cuts (exampleTree T) := by
    refine ⟨rfl,row,_,supplied,?_,rfl⟩
    rw [show current 1 row = [small.sym] by decide +kernel]
    exact .cons ⟨3,by decide,Nat.le_refl 1,leaf T,by decide,mixedReturn.2.1,by decide +kernel,rfl,H⟩ .nil
  exact ⟨W,secondStage W⟩
end Example

#print axioms rowRead
#print axioms Link.application
#print axioms Link.row
#print axioms comparison
#print axioms full
#print axioms firstStage
#print axioms oneSide
#print axioms secondStage
#print axioms fromWord
#print axioms Example.nested
end BM4Stored
