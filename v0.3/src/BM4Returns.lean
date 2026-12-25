import BM4Span

namespace BM4Returns
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4Record BM4Balance BM4Placement BM4Scan BM4Inner
open BM4Bind (Pt)
variable {r b n m u v : Nat} {p q : Spot} {T : Tags}
variable {c : Cuts b r} {x : Core c n} {y : Core c m}

def headAt (b : Nat) (p : Spot) := symbol b (BM4Open.rawAt p)
def number (b : Nat) (p : Spot) (f : MapN) (k : Key) :=
  f ((tails b p).idxOf k)
def placed (p : Spot) (f : MapN) (x : Core c n) :=
  act Subtype.val n (fun i => Sum.inr (number b p f (keyOf i)) : Label c → Pt) x

theorem arity (l : lvl p = b+1) : (headAt b p).arity = (tails b p).length :=
  congrArg List.length (riseTuple p.good p.v b p.inside l)

theorem normalized (l : lvl p = b+1)
    (H : Real T (r+1) n p (atRise c l) (source c x)) (f : MapN) :
    placed p f x = act id n (place f) (BM4Bind.body b (BM4Open.rawAt p) (source c x)) := by
  have E : names b (BM4Open.rawAt p) = tails b p := riseTuple p.good p.v b p.inside l
  unfold placed BM4Bind.body source
  rw [compose,compose]
  apply actCongr Subtype.val _ _ _ _ _
    ((returnSupport c l x H (· ∈ tails b p)).mpr (fun _ h => h))
  intro i hi
  change keyOf i ∈ tails b p at hi
  rw [← E] at hi
  have D := ((BM4Bind.member ..).mp hi).2
  simp [BM4Bind.cut,Nat.not_lt.mpr D,number,E,place]

def readSign (c : Cuts b r) (T : Tags) (x : Tree Prior n Pt) (y : Tree Prior m Pt) :=
  cmp (rules (r+1) T.book) (priorEnv c) n m BM4Bind.ord x y

theorem comparison (l : lvl p = b+1) (k : lvl q = b+1)
    (H : Real T (r+1) n p (atRise c l) (source c x))
    (G : Real T (r+1) m q (atRise c k) (source c y))
    {f g : MapN} (F : inc (headAt b p).arity f) (V : inc (headAt b q).arity g) :
    readSign c T (placed p f x) (placed q g y) = reads (headAt b p) (headAt b q) (mat f g) := by
  have test := BM4Fresh.allStages T (r+1) n m H G ((atPrior c l).trans (atPrior c k).symm)
  unfold BM4Floor.testAt BM4Floor.check at test
  rw [atPrior c l,atFloor c l] at test
  have law := ((BM4Placement.testIff ..).mp test).2.2.2.2 f g F V
  unfold bodySign at law
  rw [← normalized l H,← normalized k G] at law
  let a := fun i : Label c => (Sum.inr (number b p f (keyOf i)) : Pt)
  let z := fun i : Label c => (Sum.inr (number b q g (keyOf i)) : Pt)
  let X := act id n a x
  let Y := act id m z y
  have L : act Subtype.val n id X = placed p f x := by unfold X; rw [compose]; rfl
  have R : act Subtype.val m id Y = placed q g y := by unfold Y; rw [compose]; rfl
  have I : carries BM4Bind.ord BM4Bind.ord id := fun _ _ => rfl
  unfold readSign
  rw [← L,← R,BM4Section.comparison _ (outer c) n m I,
    ← BM4Section.comparison _ (inner c) n m I,L,R]
  exact law

theorem admission (l : lvl p = b+1)
    (H : Real T (r+1) n p (atRise c l) (source c x))
    {f : MapN} (F : inc (headAt b p).arity f) :
    admitted (rules (r+1) T.book) (priorEnv c) n BM4Bind.ord (placed p f x) := by
  let Q : Label c → Prop := fun i => keyOf i ∈ tails b p
  have K : BM4Bind.allOf Q x :=
    (returnSupport c l x H (· ∈ tails b p)).mpr (fun _ h => h)
  obtain ⟨z,rfl⟩ := BM4Bind.restrictTree K
  have A := BM4Fresh.admission H
  rw [atPrior c l] at A
  let o : Cmp (Subtype Q) := fun i j => compare (keyOf i.val) (keyOf j.val)
  have L : carries o compare (keyOf ∘ Subtype.val) := fun _ _ => rfl
  unfold source at A
  rw [compose] at A
  have B := (BM4Section.admission _ (inner c) n L z).mp A
  let a := fun i : Label c => (Sum.inr (number b p f (keyOf i)) : Pt)
  have R : carries o BM4Bind.ord (a ∘ Subtype.val) := by
    intro i j
    have I : keyOf i.val ∈ tails b p := i.property
    have J : keyOf j.val ∈ tails b p := j.property
    change compare (number b p f (keyOf i.val)) (number b p f (keyOf j.val)) = _
    have E : names b (BM4Open.rawAt p) = tails b p := riseTuple p.good p.v b p.inside l
    have U := completeStrict _ f F
    rw [arity l] at U
    have V := U ((tails b p).idxOf (keyOf i.val)) ((tails b p).idxOf (keyOf j.val))
    simp only [completeMap,ite_eq_left (List.idxOf_lt_length_iff.mpr I),
      ite_eq_left (List.idxOf_lt_length_iff.mpr J)] at V
    unfold number
    rw [V,← E]
    exact BM4Bind.ranked _ _ _ (E.symm ▸ I) (E.symm ▸ J)
  unfold placed
  rw [compose]
  exact (BM4Section.admission _ (outer c) n R z).mpr B

def ranks (b : Nat) (p q : Spot) (M : Matrix) :=
  rank (headAt b p).arity (headAt b q).arity M

theorem joint (l : lvl p = b+1) (k : lvl q = b+1)
    (H : Real T (r+1) n p (atRise c l) (source c x))
    (G : Real T (r+1) m q (atRise c k) (source c y))
    {M : Matrix} (J : BM4Joint.diagram (headAt b p).arity (headAt b q).arity M) :
    let X := placed p (ranks b p q M ∘ Sum.inl) x
    let Y := placed q (ranks b p q M ∘ Sum.inr) y
    admitted (rules (r+1) T.book) (priorEnv c) n BM4Bind.ord X ∧
    admitted (rules (r+1) T.book) (priorEnv c) m BM4Bind.ord Y ∧
    readSign c T X Y = reads (headAt b p) (headAt b q) M := by
  obtain ⟨F,V,W⟩ := BM4Fresh.ranked J
  refine ⟨admission l H F,admission k G V,(comparison l k H G F V).trans ?_⟩
  have test := BM4Fresh.allStages T (r+1) n m H G ((atPrior c l).trans (atPrior c k).symm)
  unfold BM4Floor.testAt BM4Floor.check at test
  rw [atFloor c l] at test
  obtain ⟨A,B,_⟩ := (BM4Placement.testIff ..).mp test
  apply onLists
  intro i hi j hj
  exact W (.inl i) (by simp [domain,A i hi,headAt])
    (.inr j) (by simp [domain,B j hj,headAt])

#print axioms joint

-- No exposed old exit is moved if every exit in the active
-- interval lies inside a first return.
def Shield (d b : Nat) (p : Spot) :=
  ∀ i ∈ names d (BM4Open.rawAt p), b ≤ lev i

theorem same (d : Nat) (D : d ≤ b) (A : Shield d b p) :
    (BM4Open.rawAt p).map (classify d) = (BM4Open.rawAt p).map (classify b) := by
  apply List.map_congr_left
  rintro (⟨i,j,k⟩|⟨i,j,k⟩) h
  · by_cases e : j < d
    · simp [classify,e,Nat.lt_of_lt_of_le e D]
    have x : b ≤ j := A ([j]::k)
      ((memNames ..).mpr ⟨i,j,k,h,Nat.le_of_not_gt e,rfl⟩)
    simp [classify,e,Nat.not_lt.mpr x]
  · rfl

open BM4Joint (side root Reach)
variable {a z : Spot} {d : Nat}

theorem fromCallers (l : lvl p = b+1) (k : lvl q = b+1)
    (H : Real T (r+1) n p (atRise c l) (source c x))
    (G : Real T (r+1) m q (atRise c k) (source c y))
    (A : lvl a = b) (Z : lvl z = b) (D : d ≤ b)
    (W : a.w = p.w) (V : z.w = q.w)
    (L : Reach (side a d) (root a) (root p)) (R : Reach (side z d) (root z) (root q))
    (I : Shield d b p) (J : Shield d b q)
    {f g : MapN} (F : inc (BM4Joint.head a d).arity f) (U : inc (BM4Joint.head z d).arity g) :
    let C := fun i j => compare (f i) (g j)
    let M := BM4Joint.argumentTable (side a d) (side z d) C 1 d (root p) (root q)
    let X := placed p (ranks b p q M ∘ Sum.inl) x
    let Y := placed q (ranks b p q M ∘ Sum.inr) y
    admitted (rules (r+1) T.book) (priorEnv c) n BM4Bind.ord X ∧
    admitted (rules (r+1) T.book) (priorEnv c) m BM4Bind.ord Y ∧
    readSign c T X Y = BM4Joint.argSign (side a d) (side z d) C (native p) (native q) := by
  intro C M X Y
  have B := BM4Joint.jointDiagram a z d d F U (root p) (root q) 1 d
    (BM4Joint.support _ L) (BM4Joint.support _ R)
  have E := BM4Joint.factor (side a d) (side z d) C 1 d (root p) (root q)
    (Nat.le_refl _) (Nat.le_refl _) (show d ≤ lvl a by omega) (show d ≤ lvl z by omega)
  have P : symbol d (BM4Joint.slice (side a d) 1 (root p)) = headAt b p := by
    rw [BM4Joint.rootSlice _ p 1 (congrArg BM4CutWitness.level W)
      (congrArg BM4CutWitness.colour W) (l.trans (congrArg Nat.succ A.symm))]
    exact congrArg abstractBody (same d D I)
  have Q : symbol d (BM4Joint.slice (side z d) 1 (root q)) = headAt b q := by
    rw [BM4Joint.rootSlice _ q 1 (congrArg BM4CutWitness.level V)
      (congrArg BM4CutWitness.colour V) (k.trans (congrArg Nat.succ Z.symm))]
    exact congrArg abstractBody (same d D J)
  dsimp only at B
  rw [P,Q] at B E
  obtain ⟨h,j,t⟩ := joint l k H G B
  refine ⟨h,j,t.trans (E.trans ?_)⟩
  rw [BM4Stored.single]
  have eq (s w : Spot) (e : s.w = w.w) :
      BM4Stored.reset (side s d) w = side s d := by simp [BM4Stored.reset,BM4Joint.side,e]
  rw [eq a p W,eq z q V]

#print axioms fromCallers

namespace Trial
def w : BM4CutWitness.Word := [(0,0,0),(1,1,1),(2,2,2),(3,1,1),(4,0,0)]
theorem good : BM4CutWitness.accepted w true = true := by decide +kernel
def caller := point good (v:=1) (by decide)
def child := point good (v:=2) (by decide)
def cuts : Cuts 1 1 := ⟨id,rfl,fun _ _ h _ => h⟩
theorem reach : Reach (side caller 0) (root caller) (root child) := by
  exact .first (.down (.start) (by decide +kernel))

theorem shield : Shield 0 1 child := by
  intro i hi
  rw [show names 0 (BM4Open.rawAt child) = [native (point good (v:=3) (by decide))]
    by decide +kernel,List.mem_singleton] at hi
  subst i
  decide +kernel

theorem different :
    BM4Joint.argSign (side caller 0) (side caller 0) (fun _ _ => .lt)
      (native child) (native child) = .lt := by decide +kernel

def constant (i : Nat) : MapN := fun _ => i
theorem increasing (i : Nat) : inc (BM4Joint.head caller 0).arity (constant i) := by
  rw [show (BM4Joint.head caller 0).arity = 1 by decide +kernel]
  intro a b l j
  omega

theorem splitReturn (T : Tags) :
    ∃ x : Core cuts 3, Real T 2 3 child (atRise cuts (p:=child) rfl) (source cuts x) ∧
      ∃ f g, admitted (rules 2 T.book) (priorEnv cuts) 3 BM4Bind.ord (placed child f x) ∧
        admitted (rules 2 T.book) (priorEnv cuts) 3 BM4Bind.ord (placed child g x) ∧
        readSign cuts T (placed child f x) (placed child g x) = .lt := by
  have P : Parent 1 1 1 child := ⟨rfl,rfl,rfl⟩
  have B : ∀ i, i < child.w.length → BM4CutWitness.colour child.w i ≤ 2 := by
    intro i hi
    change i < 5 at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨_,⟨l,x,H,_,rfl⟩,_⟩ := BM4Pass.makeInner cuts T P rfl rfl B
    (show child.w.length - child.v ≤ 3 by decide)
  obtain ⟨A,D,E⟩ := fromCallers l l H H (a:=caller) (z:=caller) rfl rfl (by decide : 0 ≤ 1)
    rfl rfl reach reach shield shield (increasing 0) (increasing 1)
  exact ⟨x,H,_,_,A,D,E.trans different⟩

#print axioms splitReturn
end Trial

namespace Direct
def w : BM4CutWitness.Word := [(0,0,0),(1,1,1),(2,2,2),(3,0,0)]
theorem good : BM4CutWitness.accepted w true = true := by decide +kernel
def caller := point good (v:=1) (by decide)
def child := point good (v:=2) (by decide)
def exitNode := point good (v:=3) (by decide)
theorem noShield : ¬ Shield 0 1 child := by
  intro h
  have K := h (native exitNode) (by decide +kernel)
  exact (by decide +kernel : ¬1 ≤ lev (native exitNode)) K

theorem reversal :
    (BM4Joint.head caller 0).arity = 1 ∧ tails 1 child = [] ∧
    BM4Joint.argSign (side caller 0) (side caller 0) (fun _ _ => .lt)
      (native child) (native child) = .lt := by decide +kernel

theorem fixedEarlier (T : Tags) :
    ∃ x : Core Trial.cuts 2,
      Real T 2 2 child (atRise Trial.cuts (p:=child) rfl) (source Trial.cuts x) ∧
      ∀ f g, readSign Trial.cuts T (placed child f x) (placed child g x) = .eq := by
  have P : Parent 1 1 1 child := ⟨rfl,rfl,rfl⟩
  have B : ∀ i, i < child.w.length → BM4CutWitness.colour child.w i ≤ 2 := by
    intro i hi
    change i < 4 at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨_,⟨l,x,H,_,rfl⟩,_⟩ := BM4Pass.makeInner Trial.cuts T P rfl rfl B
    (show child.w.length - child.v ≤ 2 by decide)
  refine ⟨x,H,fun f g => ?_⟩
  have I (u : MapN) : inc (headAt 1 child).arity u := by
    rw [arity l,reversal.2.1]
    exact fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  rw [comparison l l H H (I f) (I g)]
  have Z (M : Matrix) : reads (headAt 1 child) (headAt 1 child) M =
      reads (headAt 1 child) (headAt 1 child) (mat id id) := by
    apply onLists
    intro i hi
    have e : i < (headAt 1 child).arity := (BM4Names.full _ i).mp hi
    rw [arity l,reversal.2.1] at e
    contradiction
  rw [Z]
  decide +kernel
#print axioms fixedEarlier
end Direct

-- Lower the last old cut before constructing the inner body.
-- This changes the representation, not just its ordinal labels.
def lower (c : Cuts b r) (d : Nat) (D : floor c ≤ d) (B : d ≤ b) : Cuts (b+1) (r+1) where
  cut i := if i < r then c.cut i else if i = r then d else b+1
  top := by simp [show ¬r+1 < r by omega]
  mono := by
    intro i j ij jr
    have low (i : Nat) (h : i < r) : c.cut i ≤ d := by
      have t := c.mono i (r-1) (by omega) (by omega)
      simp [floor,show r ≠ 0 by omega] at D
      omega
    split <;> split
    · exact c.mono _ _ ij (by omega)
    · have := low i (by assumption)
      split <;> omega
    · repeat' first | omega | split
    · repeat' first | omega | split

theorem lowerFloor (D : floor c ≤ d) (B : d ≤ b) :
    floor (lower c d D B) = d := by simp [floor,lower]

def rebased (D : floor c ≤ d) (B : d ≤ b) (l : lvl p = b+1) : Cuts (lvl p) (r+1) :=
  l.symm ▸ lower c d D B

theorem priorLower (D : floor c ≤ d) (B : d ≤ b) (l : lvl p = b+1) :
    priorEnv (rebased D B l) = priorEnv (lower c d D B) ∧ floor (rebased D B l) = d := by
  have E (a : Nat) (h : a = b+1) :
      priorEnv (h.symm ▸ lower c d D B : Cuts a (r+1)) = priorEnv (lower c d D B) ∧
      floor (h.symm ▸ lower c d D B : Cuts a (r+1)) = d := by
    subst a; exact ⟨rfl,lowerFloor D B⟩
  exact E _ l

def move (p : Spot) (d : Nat) (f : MapN) (x : Tree Prior n Key) :=
  act id n (place f) (BM4Bind.body d (BM4Open.rawAt p) x)

theorem moveOk {e : Cuts (lvl p) r} {x : Tree Prior n Key}
    (H : Real T r n p e x) (h : floor e = d) {f : MapN} (F : inc (headAt d p).arity f) :
    admitted (rules r T.book) (priorEnv e) n BM4Bind.ord (move p d f x) := by
  have K := exactSupport H
  rw [h] at K
  have A := (BM4Bind.legal _ _ 0 K).mpr (BM4Fresh.admission H)
  rw [BM4Floor.floorBody d _ K] at A
  have L := (BM4Bind.full 0 K).1
  rw [BM4Floor.floorBody d _ K,BM4Floor.floorNames] at L
  let g := completeMap (headAt d p).arity f
  have E := (BM4Section.admission _ (identical _) n
    (placement compare g (completeStrict _ f F)) _).mpr A
  unfold move
  refine Eq.mpr (congrArg (admitted _ _ n BM4Bind.ord) ?_) E
  apply actCongr id _ _ _ _ _ L
  rintro (k|i) hi
  · rfl
  · change i < (headAt d p).arity at hi
    simp [place,g,completeMap,hi]

def rectangle (a z p q : Spot) (d : Nat) (f g : MapN) :=
  BM4Joint.argumentTable (side a d) (side z d) (fun i j => compare (f i) (g j))
    1 d (root p) (root q)

theorem merged (T : Tags) (l : lvl p = b+1) (k : lvl q = b+1)
    (D : floor c ≤ d) (B : d ≤ b)
    (P : col p = r+1) (Q : col q = r+1)
    (I : ∀ i, i < p.w.length → BM4CutWitness.colour p.w i ≤ r+1)
    (J : ∀ i, i < q.w.length → BM4CutWitness.colour q.w i ≤ r+1)
    (h : p.w.length - p.v ≤ n) (j : q.w.length - q.v ≤ m)
    (A : lvl a = b) (Z : lvl z = b)
    (W : a.w = p.w) (V : z.w = q.w)
    (L : Reach (side a d) (root a) (root p)) (R : Reach (side z d) (root z) (root q)) :
    ∃ (x : Tree Prior n Key) (y : Tree Prior m Key),
    Real T (r+1) n p (rebased D B l) x ∧ Real T (r+1) m q (rebased D B k) y ∧
    ∀ f g, inc (BM4Joint.head a d).arity f → inc (BM4Joint.head z d).arity g →
    let M := rectangle a z p q d f g
    let X := move p d (ranks d p q M ∘ Sum.inl) x
    let Y := move q d (ranks d p q M ∘ Sum.inr) y
    let e := priorEnv (lower c d D B)
    admitted (rules (r+1) T.book) e n BM4Bind.ord X ∧
    admitted (rules (r+1) T.book) e m BM4Bind.ord Y ∧
    cmp (rules (r+1) T.book) e n m BM4Bind.ord X Y =
      BM4Joint.argSign (side a d) (side z d) (fun i j => compare (f i) (g j))
        (native p) (native q) := by
  obtain ⟨x,H,_⟩ := BM4Fresh.fromWord T p (rebased D B l) P I h
  obtain ⟨y,G,_⟩ := BM4Fresh.fromWord T q (rebased D B k) Q J j
  refine ⟨x,y,H,G,?_⟩
  intro f g F U M X Y e
  have K := BM4Joint.jointDiagram a z d d F U (root p) (root q) 1 d
    (BM4Joint.support _ L) (BM4Joint.support _ R)
  have E := BM4Joint.factor (side a d) (side z d) (fun i j => compare (f i) (g j))
    1 d (root p) (root q) (Nat.le_refl _) (Nat.le_refl _)
    (show d ≤ lvl a by omega) (show d ≤ lvl z by omega)
  have S := BM4Joint.rootSlice (side a d) p 1 (congrArg BM4CutWitness.level W)
    (congrArg BM4CutWitness.colour W) (l.trans (congrArg Nat.succ A.symm))
  have N := BM4Joint.rootSlice (side z d) q 1 (congrArg BM4CutWitness.level V)
    (congrArg BM4CutWitness.colour V) (k.trans (congrArg Nat.succ Z.symm))
  dsimp only at K
  rw [S,N] at K E
  obtain ⟨f1,g1,O⟩ := BM4Fresh.ranked K
  obtain ⟨s,t⟩ := priorLower D B l
  obtain ⟨s',t'⟩ := priorLower D B k
  have i := moveOk H t f1
  have o := moveOk G t' g1
  rw [s] at i
  rw [s'] at o
  refine ⟨i,o,?_⟩
  have test := BM4Fresh.allStages T (r+1) n m H G (s.trans s'.symm)
  unfold BM4Floor.testAt BM4Floor.check at test
  rw [s,t] at test
  obtain ⟨h1,h2,_,_,law⟩ := (BM4Placement.testIff ..).mp test
  refine (law _ _ f1 g1).trans (Eq.trans ?_ (E.trans ?_))
  · apply onLists
    intro i hi j hj
    exact O (.inl i) (by simp [domain];exact h1 i hi) (.inr j) (by simp [domain];exact h2 j hj)
  · rw [BM4Stored.single]
    have eq (s w : Spot) (e : s.w = w.w) :
        BM4Stored.reset (side s d) w = side s d := by simp [BM4Stored.reset,BM4Joint.side,e]
    rw [eq a p W,eq z q V]

#print axioms merged

namespace Direct
theorem repaired (T : Tags) :
    let e := priorEnv (lower Trial.cuts 0 (by decide) (by decide))
    ∃ (x : Tree Prior 2 Key) (f g : MapN),
      admitted (rules 2 T.book) e 2 BM4Bind.ord (move child 0 f x) ∧
      admitted (rules 2 T.book) e 2 BM4Bind.ord (move child 0 g x) ∧
      cmp (rules 2 T.book) e 2 2 BM4Bind.ord (move child 0 f x) (move child 0 g x) = .lt := by
  intro e
  have B : ∀ i, i < child.w.length → BM4CutWitness.colour child.w i ≤ 2 := by
    intro i hi
    change i < 4 at hi
    have o : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases o with rfl|rfl|rfl|rfl <;> decide
  let l : lvl child = 1+1 := rfl
  let D : floor Trial.cuts ≤ 0 := by decide
  obtain ⟨x,H,_⟩ := BM4Fresh.fromWord T child (rebased D (by decide) l) rfl B (show child.w.length - child.v ≤ 2 by decide)
  have F := priorLower D (by decide) l
  have O (i) := moveOk H F.2 (f:=Trial.constant i) (by
    rw [show (headAt 0 child).arity = 1 by decide +kernel]
    intro a b t j
    omega)
  have A := O 0
  have Z := O 1
  rw [F.1] at A Z
  refine ⟨x,_,_,A,Z,?_⟩
  have G := BM4Fresh.allStages T 2 2 2 H H rfl
  unfold BM4Floor.testAt BM4Floor.check at G
  rw [F.1,F.2] at G
  have U (i) : inc (symbol 0 (BM4Open.rawAt child)).arity (Trial.constant i) := by
    rw [show (symbol 0 (BM4Open.rawAt child)).arity = 1 by decide +kernel]
    intro a b t j
    omega
  exact (((BM4Placement.testIff ..).mp G).2.2.2.2 _ _ (U 0) (U 1)).trans
    (by decide +kernel)
end Direct
#print axioms Direct.repaired

namespace Direct
def code (T : Tags) := T.number [.inl (.inl 0)]
def old : Old 1 1 := ⟨.inr (native exitNode), by change lev (native exitNode) < 1; decide +kernel⟩
def core (T : Tags) : Core Trial.cuts 1 := .inr ⟨code T,[old],[],[]⟩

theorem original (T : Tags) :
    Represents Trial.cuts T 1 child 1 (actual Trial.cuts (core T)) := by
  refine ⟨rfl,core T,?_,?_,rfl⟩
  · have D : BM4Exits.drops child := by
      intro i hi
      change i < 4 at hi
      have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
    exact BM4Exits.builtReal T
      (BM4Exits.built child (atRise Trial.cuts (p:=child) rfl) D) rfl 0
  · simp [BM4Bind.allOf,core,covers]

def indexed : Env Nat := ⟨fun _ => (3,0), fun i j _ => compare i j⟩
def opened (T : Tags) (i : Nat) :=
  act (fun _ => i) 1 id (actual Trial.cuts (core T))

theorem openOk (T : Tags) (i : Nat) :
    admitted (rules 2 T.book) indexed 1 (pointCmp (env Trial.cuts) 1) (opened T i) := by
  let e : Env Unit := ⟨fun _ => (3,0),fun _ _ _ => .eq⟩
  have E : Same e (priorEnv Trial.cuts) (fun _ => old.val) := by
    constructor
    · intro a; rfl
    · intro a b; funext M; rfl
  have F : Same e indexed (fun _ => i) := by
    constructor
    · intro a; rfl
    · intro a b; funext M; simp [indexed,e]
  let X : Tree Unit 1 (Point (env Trial.cuts) 1) := .inr ⟨code T,[()],[],[]⟩
  have I : carries (pointCmp (env Trial.cuts) 1) (pointCmp (env Trial.cuts) 1) id :=
    fun _ _ => rfl
  exact (BM4Section.admission _ F 1 I X).mpr
    ((BM4Section.admission _ E 1 I X).mp (certified _ (original T)).1)

theorem openSign (T : Tags) (i j : Nat) :
    cmp (rules 2 T.book) indexed 1 1 (pointCmp (env Trial.cuts) 1)
      (opened T i) (opened T j) = compare i j := by
  change cmp _ _ 1 1 _ (.inr ⟨code T,[i],[],[]⟩) (.inr ⟨code T,[j],[],[]⟩) = _
  rw [cmp]
  simp [rules,compareHeads,BM4Last.expand,BM4Last.side,BM4Section.view,code,T.read]
  rw [signList,List.compareLex_cons_cons]
  simp [BM4Last.order,liftEntry,sumCmp,family,block,descriptor,BM4Last.side,indexed,sameOrd,rect,lookup,cross,grid]
  cases compare i j <;> rfl
#print axioms original
#print axioms openOk
#print axioms openSign
end Direct
end BM4Returns
