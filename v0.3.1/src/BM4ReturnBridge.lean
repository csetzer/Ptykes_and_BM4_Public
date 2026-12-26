import BM4Returns

/- R7. At the symbol level we keep the original cut b,
   arity and slot numbers. A placement changes old keys
   in the code as well as the return comparison matrix.
   The helper [[d],[i]] is an order code, not a claim
   that a particular tree with this native key exists. -/
namespace BM4ReturnBridge
open BM4Names BM4Rise BM4Joint BM4Placement BM4Supply
open BM4Scan BM4Tie.Branching
variable {x y : Side} {u v : MapN} {b d h : Nat}
variable {f g : Forest}

def crossAt (u v : MapN) := fun i j => compare (u i) (v j)

def oldAt (x : Side) (u : MapN) (k : Key) : Key :=
  if lev k < x.cut then k else [[x.cut],[u (x.rank k)]]

def repaint (x : Side) (u : MapN) : Cell Nat → Cell Nat
  | .old i k => .old i (oldAt x u k)
  | z => z

def substHead (x : Side) (u : MapN) (s : Symbol) : Symbol :=
  ⟨s.arity,s.code.map (repaint x u)⟩

theorem arity (x : Side) (u : MapN) (s : Symbol) :
    (substHead x u s).arity = s.arity := rfl

theorem oldEntry (u v : MapN) (p q : Branch)
    (D : x.cut = y.cut)
    (L : x.lev p.1 < x.base) (R : y.lev q.1 < y.base) :
    compare (oldAt x u (branchKey x p)) (oldAt y v (branchKey y q)) =
      flatCmp x y (crossAt u v) (one p) (one q) := by
  rw [← baseTest x y (crossAt u v) (max (size (one p)) (size (one q)))
    p q (Nat.le_max_left ..) (Nat.le_max_right ..) L R]
  have a : lev (branchKey x p) = x.lev p.1 := rfl
  have z : lev (branchKey y q) = y.lev q.1 := rfl
  unfold oldAt BM4Joint.initial out
  rw [a,z]
  by_cases i : x.lev p.1 < x.cut <;> by_cases j : y.lev q.1 < y.cut <;>
    simp only [i,j,↓reduceIte]
  · rfl
  · exact below _ _ _ _ (by omega : x.lev p.1 < y.cut)
  · erw [Std.OrientedOrd.eq_swap,below _ _ _ _ (by omega : y.lev q.1 < x.cut)]
    rfl
  · simp [D,branchKey,markAt,payload,crossAt,List.compare_cons_cons]

def cell (x : Side) (u : MapN) (r : RawBody) (z : Raw) :=
  repaint x u (BM4Bind.encode x.base r z)

def test (M : Matrix) := sign (fun i j => M (.inl i) (.inr j))

theorem freshEntry (x y : Side) (C : Nat → Nat → Ordering)
    (i j : Key) (hi : i ∈ names b (slice x h f)) (hj : j ∈ names b (slice y h g)) :
    argumentTable x y C h b f g
      (.inl ((names b (slice x h f)).idxOf i)) (.inr ((names b (slice y h g)).idxOf j)) =
    argSign x y C i j := by
  simp [argumentTable,tableFor,atKey,BM4Record.atIndexOf hi,BM4Record.atIndexOf hj]

theorem branchEntry (x y : Side) (C : Nat → Nat → Ordering) (p q : Branch) :
    argSign x y C (branchKey x p) (branchKey y q) =
    flatCmp x y C (one p) (one q) := by
  rw [argSign,placeKey,placeKey,compareCode]
  rfl


def exitAt (x : Side) (u : MapN) (r : RawBody) (i : Nat) (k : Key) : Cell Nat :=
  if lev k < x.base then .old i (oldAt x u k)
  else .slot i ((names x.base r).idxOf k)

theorem exitCell (x : Side) (u : MapN) (r : RawBody) (i m : Nat) (t : Key) :
    cell x u r (.exit i m t) = exitAt x u r i ([m]::t) := by
  by_cases L : m < x.base <;>
    simp [cell,repaint,BM4Bind.encode,classify,L,change,exitAt,lev]

theorem exitsRead (u v : MapN) (B : x.base = b) (A : y.base = b)
    (D : x.cut = y.cut) (i j : Nat) (p q : Branch)
    (X : p ∈ exits x h f) (Y : q ∈ exits y h g) :
    test (argumentTable x y (crossAt u v) h b f g)
      (exitAt x u (slice x h f) i (branchKey x p))
      (exitAt y v (slice y h g) j (branchKey y q)) =
    (compare i j).then (flatCmp x y (crossAt u v) (one p) (one q)) := by
  have a : lev (branchKey x p) = x.lev p.1 := rfl
  have z : lev (branchKey y q) = y.lev q.1 := rfl
  unfold exitAt
  rw [a,z]
  by_cases L : x.lev p.1 < x.base <;> by_cases R : y.lev q.1 < y.base <;>
    simp only [L,R,↓reduceIte,test,BM4Names.sign,dep,payload]
  · rw [oldEntry u v p q D L R]
  · exact congrArg (compare i j).then
      (earlierLeft x y (crossAt u v) (d:=0) p.2 q.2 L (Nat.le_of_not_lt R)).symm
  · exact congrArg (compare i j).then
      (earlierRight x y (crossAt u v) (d:=0) p.2 q.2 (Nat.le_of_not_lt L) R).symm
  · have P : branchKey x p ∈ names b (slice x h f) :=
      (inSlice x).mpr ⟨p,X,by omega,rfl⟩
    have Q : branchKey y q ∈ names b (slice y h g) :=
      (inSlice y).mpr ⟨q,Y,by omega,rfl⟩
    rw [B,A,freshEntry x y _ _ _ P Q,branchEntry]


theorem compareCells (u v : MapN) (B : x.base = b) (A : y.base = b)
    (D : x.cut = y.cut) (z : Raw) (hz : z ∈ slice x h f) (w : Raw) (hw : w ∈ slice y h g) :
    test (argumentTable x y (crossAt u v) h b f g)
      (cell x u (slice x h f) z) (cell y v (slice y h g) w) =
    test (argumentTable x y (crossAt u v) h 0 f g)
      (BM4Bind.encode 0 (slice x h f) z) (BM4Bind.encode 0 (slice y h g) w) := by
  cases z with
  | node =>
    cases w with
    | node => rfl
    | exit j l t =>
      by_cases L : l < y.base <;> simp [cell,BM4Bind.encode,classify,L] <;> rfl
  | exit i k s =>
    cases w with
    | node =>
      by_cases L : k < x.base <;> simp [cell,BM4Bind.encode,classify,L] <;> rfl
    | exit j l t =>
      have H : [k]::s ∈ names 0 (slice x h f) :=
        (memNames ..).mpr ⟨i,k,s,hz,Nat.zero_le _,rfl⟩
      have K : [l]::t ∈ names 0 (slice y h g) :=
        (memNames ..).mpr ⟨j,l,t,hw,Nat.zero_le _,rfl⟩
      obtain ⟨p,P,_,E⟩ := (inSlice x).mp H
      obtain ⟨q,Q,_,F⟩ := (inSlice y).mp K
      rw [exitCell,exitCell]
      simp only [BM4Bind.encode,classify,Nat.not_lt_zero,↓reduceIte,change]
      refine Eq.trans ?_ (congrArg (compare i j).then (freshEntry x y (crossAt u v) _ _ H K)).symm
      rw [← E,← F,branchEntry]
      exact exitsRead u v B A D i j p q P Q

theorem bridge (u v : MapN) (B : x.base = b) (A : y.base = b)
    (D : x.cut = y.cut) (L : x.cut ≤ x.base) (h : Nat) (f g : Forest) :
    reads (substHead x u (symbol b (slice x h f))) (substHead y v (symbol b (slice y h g)))
      (argumentTable x y (crossAt u v) h b f g) =
    reads (symbol x.cut (slice x h f)) (symbol x.cut (slice y h g))
      (argumentTable x y (crossAt u v) h x.cut f g) := by
  rw [BM4Joint.factor _ _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_of_eq D) L (by omega),
    ← BM4Joint.factor x y (crossAt u v) h 0 f g (Nat.zero_le _) (Nat.zero_le _) L (by omega)]
  have K := BM4Bind.mapped _ _ _ _ _ _
    (fun i hi j hj => compareCells (f:=f) (g:=g) (h:=h) u v B A D i hi j hj)
  unfold reads substHead symbol abstractBody
  simp only [List.map_map]
  unfold cell at K
  rw [B,A] at K
  exact K

#print axioms bridge

theorem slots (x : Side) (u : MapN) (s : Symbol) :
    args (substHead x u s).code = args s.code := by
  unfold substHead args
  simp only [List.filterMap_map]
  have E : (arg ∘ repaint x u) = arg := by funext z; cases z <;> rfl
  rw [E]

open BM4Last (Spot lvl native inc domain)
open BM4Returns (headAt ranks)

-- No shielding condition. The *original* argument lists
-- have increasing placements in the common return order.
-- Reusing those placements without also changing the
-- old cells would fail, as BM4Returns.Direct illustrates.
theorem fromCallers {a z p q : Spot}
    (A : lvl a = b) (Z : lvl z = b) (D : d ≤ b)
    (P : lvl p = b+1) (Q : lvl q = b+1)
    (W : a.w = p.w) (V : z.w = q.w)
    (L : Reach (side a d) (root a) (root p)) (R : Reach (side z d) (root z) (root q))
    (F : inc (head a d).arity u) (G : inc (head z d).arity v) :
    let X := substHead (side a d) u (headAt b p)
    let Y := substHead (side z d) v (headAt b q)
    let M := argumentTable (side a d) (side z d) (crossAt u v) 1 b (root p) (root q)
    let t := ranks b p q M
    inc X.arity (t ∘ Sum.inl) ∧ inc Y.arity (t ∘ Sum.inr) ∧
    reads X Y (mat (t ∘ Sum.inl) (t ∘ Sum.inr)) =
      argSign (side a d) (side z d) (crossAt u v) (native p) (native q) := by
  intro X Y M t
  have I := jointDiagram a z d d F G (root p) (root q) 1 b
    (support _ L) (support _ R)
  have E := bridge (x:=side a d) (y:=side z d) u v A Z rfl
    (show d ≤ lvl a by omega) 1 (root p) (root q)
  rw [BM4Joint.factor (side a d) (side z d) _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
    (show d ≤ lvl a by omega) (show d ≤ lvl z by omega)] at E
  have S := rootSlice (side a d) p 1 (congrArg BM4CutWitness.level W)
    (congrArg BM4CutWitness.colour W) (P.trans (congrArg Nat.succ A.symm))
  have N := rootSlice (side z d) q 1 (congrArg BM4CutWitness.level V)
    (congrArg BM4CutWitness.colour V) (Q.trans (congrArg Nat.succ Z.symm))
  dsimp only at I
  rw [S,N] at I E
  obtain ⟨U,H,J⟩ := BM4Fresh.ranked I
  refine ⟨U,H,Eq.trans ?_ (E.trans ?_)⟩
  · apply onLists
    intro i hi j hj
    rw [slots] at hi hj
    exact J (.inl i) (by simp [domain];exact (BM4Names.full _ i).mp hi)
      (.inr j) (by simp [domain];exact (BM4Names.full _ j).mp hj)
  · rw [BM4Stored.single]
    have eq (s w : Spot) (e : s.w = w.w) :
        BM4Stored.reset (side s d) w = side s d := by simp [BM4Stored.reset,side,e]
    rw [eq a p W,eq z q V]

#print axioms fromCallers

-- One side of a section may now be transported separately.
-- Coverage includes old cells *inside* a generator name.
open BM4Section BM4Record BM4Balance
open BM4Transport (Cmp)
variable {r n : Nat}

def within (x : Side) (f : Forest) (k : Key) :=
  x.cut ≤ lev k → k ∈ scope x f

def supported (x : Side) (f : Forest) : Prior → Prop
  | .inl s => ∀ i k, .old i k ∈ s.2.code → within x f k
  | .inr k => within x f k

def replace (x : Side) (u : MapN) : Prior → Prior
  | .inl s => .inl (s.1,substHead x u s.2)
  | .inr k => .inr (oldAt x u k)

theorem onKeys (H : goodRank x f u) {k l : Key}
    (K : within x f k) (L : within x f l) :
    compare (oldAt x u k) (oldAt x u l) = compare k l := by
  by_cases i : lev k < x.cut <;> by_cases j : lev l < x.cut <;>
    simp only [oldAt,i,j,↓reduceIte]
  · rw [BM4Expand.earlierKey (k:=k) (l:=l) (by omega)]
    exact BM4Expand.earlierKey i
  · rw [Std.OrientedOrd.eq_swap,Std.OrientedOrd.eq_swap (a:=k) (b:=l)]
    exact congrArg Ordering.swap ((BM4Expand.earlierKey (k:=l) (l:=[[x.cut],[u (x.rank k)]]) j).trans
      (BM4Expand.earlierKey (k:=l) (l:=k) (by omega)).symm)
  · simp [List.compare_cons_cons,H _ (K (by omega)) _ (L (by omega))]

theorem onCodes (H : goodRank x f u) {s t : Symbol}
    (K : ∀ i k, .old i k ∈ s.code → within x f k)
    (L : ∀ i k, .old i k ∈ t.code → within x f k)
    (M : Matrix) :
    reads (substHead x u s) (substHead x u t) M = reads s t M := by
  suffices ∀ a b : List (Cell Nat),
      (∀ i k, .old i k ∈ a → within x f k) →
      (∀ i k, .old i k ∈ b → within x f k) →
      List.compareLex (test M) (a.map (repaint x u)) (b.map (repaint x u)) =
      List.compareLex (test M) a b from this _ _ K L
  intro a
  induction a with
  | nil => intro b _ _; cases b <;> rfl
  | cons z a ih =>
    rintro (_|⟨w,b⟩) U V
    · rfl
    simp only [List.map_cons,List.compareLex_cons_cons]
    rw [ih b (fun i k m => U i k (List.mem_cons_of_mem _ m))
      (fun i k m => V i k (List.mem_cons_of_mem _ m))]
    cases z <;> cases w <;> try rfl
    simp only [test,repaint,BM4Names.sign,dep,payload]
    rw [onKeys H (U _ _ List.mem_cons_self) (V _ _ List.mem_cons_self)]

theorem info (c : Cuts b r) (D : floor c ≤ x.cut) (i : Prior) :
    (priorEnv c).info (replace x u i) = (priorEnv c).info i := by
  cases i with
  | inl => rfl
  | inr k =>
    change (2 * (env c).block (oldAt x u k) + 1,0) = (2 * (env c).block k + 1,0)
    unfold oldAt
    split
    · rfl
    · rw [(active c k).mpr (by omega),(active c [[x.cut],[u (x.rank k)]]).mpr D]

theorem entry (c : Cuts b r) (H : goodRank x f u) {i j : Prior}
    (I : supported x f i) (J : supported x f j) :
    (priorEnv c).entry (replace x u i) (replace x u j) = (priorEnv c).entry i j := by
  funext M
  cases i with
  | inl s =>
    cases j with
    | inl t =>
      change (if s.1 = t.1 then reads (substHead x u s.2) (substHead x u t.2) M
        else compare s.1 t.1) = _
      rw [onCodes H I J]; rfl
    | inr => rfl
  | inr k =>
    cases j with
    | inl => rfl
    | inr l => exact onKeys H I J

theorem admission (c : Cuts b r) (D : floor c ≤ x.cut) (H : goodRank x f u)
    {Y : Type} (P : Rules) (o : Cmp Y) (t : Tree Prior n Y)
    (K : covers (supported x f) n (fun _ => True) t) :
    admitted P (priorEnv c) n o (act (replace x u) n id t) ↔
    admitted P (priorEnv c) n o t := by
  let s : BM4Span.Diagram (priorEnv c) (priorEnv c) o o :=
    { old := fun i z => supported x f i ∧ z = replace x u i
      pts := Eq
      info := by rintro i _ ⟨_,rfl⟩; exact info c D i
      entry := by rintro i _ j _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact entry c H a b
      sign := by rintro _ _ _ _ rfl rfl; rfl }
  exact s.legal P (s.graph (replace x u) id
    (BM4Span.weaken (supported x f) _ (fun _ => True) _
      (fun _ h => ⟨h,rfl⟩) (fun _ _ => rfl) _ t K))

#print axioms admission

-- A generator obtained from any such slice automatically
-- satisfies the hidden-key part of the support condition.
theorem headSupported (x : Side) (h : Nat) (f : Forest) (r : Nat) :
    supported x f (.inl (r,symbol x.base (slice x h f))) := by
  intro i k m D
  change Cell.old i k ∈ ((slice x h f).map (classify x.base)).map
    (change (names x.base (slice x h f)).idxOf) at m
  obtain ⟨_,e,w⟩ := List.mem_map.mp m
  obtain ⟨z,l,rfl⟩ := List.mem_map.mp e
  cases z with
  | node => contradiction
  | exit j a t =>
    by_cases E : a < x.base
    · simp [classify,E,change] at w
      have H : k ∈ names 0 (slice x h f) :=
        (memNames ..).mpr ⟨j,a,t,l,Nat.zero_le _,w.2⟩
      obtain ⟨p,P,_,e⟩ := (inSlice x).mp H
      have L : x.lev p.1 < x.base := by
        change lev (branchKey x p) < x.base
        rw [e,← w.2]; exact E
      rw [← e] at D
      exact (inSlice x).mpr ⟨p,subExits x h f P p (by simp [one,exits,L]),D,e⟩
    · simp [classify,E,change] at w

open BM4Inner (Core atRise source)
open BM4Last (rules)

theorem placedAdmitted {a p : Spot} {c : Cuts b r}
    {T : Tags} {t : Core c n}
    (P : lvl p = b+1)
    (H : Real T (r+1) n p (atRise c P) (source c t))
    (D : floor c ≤ d) (U : inc (head a d).arity u)
    (F : inc (headAt b p).arity v)
    (K : covers (supported (side a d) (root a)) n (fun _ => True) (source c t)) :
    admitted (rules (r+1) T.book) (priorEnv c) n BM4Bind.ord
      (act (replace (side a d) u) n id (BM4Returns.placed p v t)) := by
  refine (admission c D (rootRank a d u U) _ _ _ ?_).mpr (BM4Returns.admission P H F)
  rw [BM4Returns.placed,covMap]
  rw [source,covMap] at K
  exact K

#print axioms headSupported
#print axioms placedAdmitted

/- Remaining obligations. Obtain coverage for every old
   parameter of the actual recursive record. Prove the
   cross-comparison of two independently transported
   records is given by their substituted heads. Admission
   uses only one side at a time and cannot supply this
   last identity. -/

end BM4ReturnBridge
