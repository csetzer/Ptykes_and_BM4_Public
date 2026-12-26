/- Codex and Anton Setzer. OpenAI grant-supported work.
   ForestExpressions §13. Compare two opened bodies.
   A point has a rank in the union of both placements.
   A hole carries the rank of its argument in that union.
   Each side can have a different local prefix. -/
namespace ForestPlaced

variable {E : Type} {ar : E → Nat}

abbrev Table (ar : E → Nat) :=
  (e f : E) → (Fin (ar e) → Fin (ar f) → Ordering) → Ordering

inductive Body {E : Type} (ar : E → Nat) where
  | call (level : Nat) (e : E) (args : Fin (ar e) → Body ar)
  | fixed (i : Nat)
  | hole (i : Nat)
  | nil
  | node (level letter : Nat) (children tail : Body ar)

open Body

def cmp (i j : Nat) : Ordering :=
  if i < j then .lt else if j < i then .gt else .eq

def first (s t : Ordering) := if s == .eq then t else s

/-- Both bodies are read in one joint table.
    Labels are ranks of whole displayed letters. -/
def readPair (D : Table ar) (ff fh hf hh : Nat → Nat → Ordering) :
    Body ar → Body ar → Ordering
  | nil, nil => .eq
  | nil, _ => .lt
  | _, nil => .gt
  | fixed i, fixed j => ff i j
  | fixed i, hole j => fh i j
  | hole i, fixed j => hf i j
  | hole i, hole j => hh i j
  | call b e xs, call c f ys =>
    first (cmp b c) (D e f (fun i j => readPair D ff fh hf hh (xs i) (ys j)))
  | call b .., node c .. => first (cmp b c) .lt
  | node b .., call c .. => first (cmp b c) .gt
  | call .., _ => .gt
  | _, call .. => .lt
  | node l a x xs, node k b y ys =>
    first (cmp l k) <|
    first (cmp a b) (first (readPair D ff fh hf hh x y)
                            (readPair D ff fh hf hh xs ys))
  | node .., _ => .gt
  | _, node .. => .lt

def table (D : Table ar) (rank : Nat → Nat) :=
  readPair D cmp (fun _ _ => .lt) (fun _ _ => .gt)
    (fun i j => cmp (rank i) (rank j))

def literal (D : Table ar) := readPair D cmp cmp cmp cmp

/-- n bounds this side's fixed prefix.
    m bounds the union of the two fixed prefixes. -/
def Fits (zs : List Nat) (n m : Nat) : Body ar → Prop
  | fixed i => i < n
  | hole i => m ≤ i ∧ i ∈ zs
  | nil => True
  | call _ _ xs => ∀ i, Fits zs n m (xs i)
  | node _ _ x xs => Fits zs n m x ∧ Fits zs n m xs

theorem placed (D : Table ar) {n p m : Nat} (hn : n ≤ m) (hp : p ≤ m)
    (zs : List Nat) (rank : Nat → Nat)
    (hr : ∀ i j, i ∈ zs → j ∈ zs →
      cmp (rank i) (rank j) = cmp i j)
    (x y : Body ar) (hx : Fits zs n m x) (hy : Fits zs p m y) :
    table D rank x y = literal D x y := by
  unfold table literal
  induction x generalizing y with
  | nil => cases y <;> rfl
  | fixed i =>
    cases y with
    | hole j =>
      change i < n at hx
      change m ≤ j ∧ j ∈ zs at hy
      change Ordering.lt = cmp i j
      simp [cmp, show i < j by omega]
    | _ => rfl
  | hole i =>
    change m ≤ i ∧ i ∈ zs at hx
    cases y with
    | fixed j =>
      change j < p at hy
      change Ordering.gt = cmp i j
      simp [cmp, show ¬i < j by omega, show j < i by omega]
    | hole j => exact hr i j hx.2 (show m ≤ j ∧ j ∈ zs from hy).2
    | _ => rfl
  | call b e xs ih =>
    cases y with
    | call c f ys =>
      simp only [Fits] at hx hy
      simp only [readPair]
      exact congrArg (fun z => first (cmp b c) (D e f z))
        (funext fun i => funext fun j => ih i (ys j) (hx i) (hy j))
    | _ => rfl
  | node l a x xs ih it =>
    cases y with
    | node k b y ys =>
      simp only [Fits] at hx hy
      simp only [readPair, ih y hx.1 hy.1, it ys hx.2 hy.2]
    | _ => rfl

/-- The argument tuple may repeat ranks across the two
    inputs. Count repetitions, as in the finite test. -/
def below (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => (if a < i then 1 else 0) + below i xs

theorem weak {i j : Nat} (h : i ≤ j) (xs : List Nat) :
    below i xs ≤ below j xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [below]
    split <;> split <;> omega

theorem strict {i j : Nat} (h : i < j) (xs : List Nat)
    (hi : i ∈ xs) : below i xs < below j xs := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rcases List.mem_cons.mp hi with rfl | ht
    · have := weak (Nat.le_of_lt h) xs
      simp only [below]
      split <;> omega
    · have := ih ht
      simp only [below]
      split <;> split <;> omega

theorem ranked (xs : List Nat) (i j : Nat)
    (hi : i ∈ xs) (hj : j ∈ xs) :
    cmp (below i xs) (below j xs) = cmp i j := by
  by_cases h : i < j
  · simp [cmp, h, strict h xs hi]
  by_cases g : j < i
  · have l := strict g xs hj
    simp [cmp, h, g, l, Nat.not_lt_of_ge (Nat.le_of_lt l)]
  have : i = j := by omega
  subst j
  simp [cmp]

theorem joint (D : Table ar) {n p m : Nat} (hn : n ≤ m) (hp : p ≤ m)
    (zs : List Nat) (x y : Body ar)
    (hx : Fits zs n m x) (hy : Fits zs p m y) :
    table D (fun i => below i zs) x y = literal D x y :=
  placed D hn hp zs _ (ranked zs) x y hx hy

/-- A hole after its own prefix alone is insufficient. -/
theorem boundary (D : Table ar) :
    Fits [0] 0 0 (hole (ar := ar) 0) ∧ Fits [0] 1 1 (fixed (ar := ar) 0) ∧
    table D id (hole (ar := ar) 0) (fixed (ar := ar) 0) = .gt ∧
    literal D (hole (ar := ar) 0) (fixed (ar := ar) 0) = .eq := by
  exact ⟨⟨Nat.le_refl _, by simp⟩, Nat.zero_lt_one, rfl, rfl⟩

def Inc (r : Body ar → Body ar → Ordering)
    {k : Nat} (xs : Fin k → Body ar) :=
  ∀ i j, i < j → r (xs i) (xs j) = .lt

theorem tuples (D : Table ar) {n m k : Nat} (hn : n ≤ m)
    (zs : List Nat) (xs : Fin k → Body ar)
    (h : ∀ i, Fits zs n m (xs i)) :
    Inc (table D (fun i => below i zs)) xs ↔ Inc (literal D) xs := by
  unfold Inc
  have a (i j) := joint D hn hn zs _ _ (h i) (h j)
  simp only [a]

/-- Local self-table hypothesis on a realised pair. -/
def SelfTest (D : Table ar) (e : E)
    (xs ys : Fin (ar e) → Body ar) :=
  (∀ i, literal D (xs i) (ys i) ≠ .gt) →
    D e e (fun i j => literal D (xs i) (ys j)) ≠ .gt

def Increasing {n : Nat} (a : Fin n → Nat) :=
  ∀ i j, i < j → a i < a j

def MonotoneAt (D : Table ar) (e : E) :=
  ∀ a b : Fin (ar e) → Nat, Increasing a → Increasing b →
    (∀ i, a i ≤ b i) → D e e (fun i j => cmp (a i) (b j)) ≠ .gt

/-- The two increasing tuples are realised in a single
    finite union, without duplicating a shared place. -/
structure Realised (D : Table ar) {k : Nat}
    (xs ys : Fin k → Body ar) where
  left : Fin k → Nat
  right : Fin k → Nat
  linc : Increasing left
  rinc : Increasing right
  cross : ∀ i j, literal D (xs i) (ys j) = cmp (left i) (right j)

/-- The order laws need hold only on the displayed union.
    Equal signs may identify different written arguments. -/
structure Laws {A : Type} (r : A → A → Ordering) (zs : List A) : Prop where
  irr : ∀ x ∈ zs, r x x ≠ .lt
  flip : ∀ x ∈ zs, ∀ y ∈ zs, r x y = .gt → r y x = .lt
  same : ∀ x ∈ zs, ∀ y ∈ zs, r x y = .eq →
    ∀ a ∈ zs, r a x = r a y
  trans : ∀ a ∈ zs, ∀ x ∈ zs, ∀ y ∈ zs,
    r a x = .lt → r x y = .lt → r a y = .lt

section Ranks
variable {A : Type} {r : A → A → Ordering} {zs : List A}

def count (r : A → A → Ordering) (x : A) : List A → Nat
  | [] => 0
  | a :: l => (if r a x = .lt then 1 else 0) + count r x l

theorem countLT (law : Laws r zs) {x y : A}
    (hx : x ∈ zs) (hy : y ∈ zs) (h : r x y = .lt) :
    count r x zs < count r y zs := by
  suffices ∀ l : List A, (∀ a ∈ l, a ∈ zs) →
      count r x l ≤ count r y l ∧
        (x ∈ l → count r x l < count r y l) from
    (this zs (fun _ ha => ha)).2 hx
  intro l
  induction l with
  | nil => simp [count]
  | cons a l ih =>
    intro sub
    obtain ⟨w,s⟩ := ih (fun b hb => sub b (by simp [hb]))
    have ax := law.trans a (sub a (by simp)) x hx y hy
    have t : (if r a x = .lt then 1 else 0 : Nat) ≤
             (if r a y = .lt then 1 else 0 : Nat) := by
      by_cases e : r a x = .lt
      · simp [e, ax e h]
      · simp [e]
    rw [count,count]
    refine ⟨Nat.add_le_add t w,?_⟩
    intro mem
    rcases List.mem_cons.mp mem with rfl | m
    · simp only [law.irr _ hx, h, ite_true, ite_false]
      omega
    · exact Nat.add_lt_add_of_le_of_lt t (s m)

theorem compareRank (law : Laws r zs) {x y : A}
    (hx : x ∈ zs) (hy : y ∈ zs) :
    r x y = cmp (count r x zs) (count r y zs) := by
  cases h : r x y with
  | lt => simp [cmp, countLT law hx hy h]
  | gt =>
    have g := countLT law hy hx (law.flip x hx y hy h)
    simp [cmp,g,show ¬count r x zs < count r y zs by omega]
  | eq =>
    have a : ∀ l : List A, (∀ b ∈ l, b ∈ zs) → count r x l = count r y l := by
      intro l
      induction l with
      | nil => intro; rfl
      | cons b l ih =>
        intro sub
        rw [count,count,law.same x hx y hy h b (sub _ (by simp)),
          ih (fun z hz => sub z (by simp [hz]))]
    simp [cmp,a zs (fun _ hz => hz)]
end Ranks

def unionArgs {k : Nat} (xs ys : Fin k → Body ar) :=
  List.ofFn xs ++ List.ofFn ys

def realise {D : Table ar} {k : Nat} {xs ys : Fin k → Body ar}
    (law : Laws (literal D) (unionArgs xs ys))
    (hx : Inc (literal D) xs) (hy : Inc (literal D) ys) :
    Realised D xs ys := by
  let zs := unionArgs xs ys
  have a (i) : xs i ∈ zs := by simp [zs,unionArgs,List.mem_ofFn]
  have b (i) : ys i ∈ zs := by simp [zs,unionArgs,List.mem_ofFn]
  exact ⟨fun i => count (literal D) (xs i) zs,
         fun i => count (literal D) (ys i) zs,
         fun i j h => countLT law (a i) (a j) (hx i j h),
         fun i j h => countLT law (b i) (b j) (hy i j h),
         fun i j => compareRank law (a i) (b j)⟩

theorem self {D : Table ar} {e : E}
    {xs ys : Fin (ar e) → Body ar} (h : MonotoneAt D e)
    (r : Realised D xs ys) : SelfTest D e xs ys := by
  intro diag
  simp only [r.cross] at diag ⊢
  apply h _ _ r.linc r.rinc
  intro i
  have a := diag i
  unfold cmp at a
  split at a
  · omega
  · split at a
    · contradiction
    · omega

/-- Common exit ranks. A strict stop can become a proper
    entry. Path and tuple legality are separate. -/
inductive Relax (D : Table ar) : Body ar → Body ar → Prop
  | nil : Relax D nil nil
  | point (i) : Relax D (fixed i) (fixed i)
  | exit (i) : Relax D (hole i) (hole i)
  | stopTree (i l a x xs) : Relax D (hole i) (node l a x xs)
  | stopCall (i l e xs) : Relax D (hole i) (call l e xs)
  | tree (l a) {x xs y ys} : Relax D x y → Relax D xs ys →
      Relax D (node l a x xs) (node l a y ys)
  | apply (l e) {xs ys : Fin (ar e) → Body ar} :
      (∀ i, Relax D (xs i) (ys i)) →
      MonotoneAt D e → Laws (literal D) (unionArgs xs ys) →
      Inc (literal D) xs → Inc (literal D) ys → Relax D (call l e xs) (call l e ys)

theorem relax {D : Table ar} {x y : Body ar} (h : Relax D x y) :
    literal D x y ≠ .gt := by
  induction h with
  | nil => intro e; cases e
  | point i | exit i => simp [literal, readPair, cmp]
  | stopTree | stopCall => intro e; cases e
  | tree l a hx ht ih it =>
    unfold literal at *
    simp [readPair, cmp, first]
    split
    · exact it
    · exact ih
  | apply l e h test law hx hy ih =>
    simpa [literal, readPair, first, cmp] using self test (realise law hx hy) ih

/-- Entries and lists before comparison. A stop stores the
    rank of the ordinary exit. The node tag already codes the
    path-dependent letter after removing the last digit. -/
inductive Raw {E : Type} (ar : E → Nat) where
  | point (i : Nat)
  | nil
  | cons (x xs : Raw ar)
  | tree (level label exit : Nat) (xs : Raw ar)
  | app (level exit : Nat) (e : E) (xs : Fin (ar e) → Raw ar)

/-- m is the common floor. The strict opening stops also
    at m. Both readings are applied below the retained root. -/
def view (m : Nat) (s : Bool) : Raw ar → Body ar
  | .point i => fixed i
  | .nil => nil
  | .cons x xs => node 0 0 (view m s x) (view m s xs)
  | .tree b a i xs =>
    if b < m then hole i else if b = m ∧ s = true then hole i
    else node (b-m) a (view m s xs) nil
  | .app b i e xs =>
    if b < m then hole i else if b = m ∧ s = true then hole i
    else call (b-m) e (fun j => view m s (xs j))

/-- At every common displayed call require only the local
    order laws and increasing tuples, besides monotonicity.
    No inequality between the openings is assumed. -/
def Local (D : Table ar) (m : Nat) : Raw ar → Prop
  | .point _ | .nil => True
  | .cons x xs => Local D m x ∧ Local D m xs
  | .tree b _ _ xs => m < b → Local D m xs
  | .app b _ e xs => m < b →
    let us := fun i => view m true (xs i)
    let vs := fun i => view m false (xs i)
    MonotoneAt D e ∧ Laws (literal D) (unionArgs us vs) ∧
      Inc (literal D) us ∧ Inc (literal D) vs ∧ ∀ i, Local D m (xs i)

theorem openings {D : Table ar} {m : Nat} (t : Raw ar)
    (ok : Local D m t) : Relax D (view m true t) (view m false t) := by
  induction t with
  | point => exact .point _
  | nil => exact .nil
  | cons x xs ih it =>
    simp only [Local] at ok
    exact .tree 0 0 (ih ok.1) (it ok.2)
  | tree b a i xs ih =>
    by_cases l : b < m
    · simp [view,l]; exact .exit _
    by_cases e : b = m
    · simp [view,e]; exact .stopTree ..
    simp [view,l,e]
    exact .tree _ _ (ih (ok (by omega))) .nil
  | app b i e xs ih =>
    by_cases l : b < m
    · simp [view,l]; exact .exit _
    by_cases z : b = m
    · simp [view,z]; exact .stopCall ..
    simp [view,l,z]
    obtain ⟨mon,law,hu,hv,hs⟩ := ok (by omega)
    exact .apply _ _ (fun j => ih j (hs j)) mon law hu hv

theorem right_le_left {D : Table ar} {m : Nat} (t : Raw ar)
    (ok : Local D m t) :
    literal D (view m true t) (view m false t) ≠ .gt :=
  relax (openings t ok)

/-- The right call of the reversing example in §10.
    The nullary name precedes all unary applications. -/
def revAr : Bool → Nat
  | false => 0
  | true => 1

def revD : Table revAr
  | false, false, _ => .eq
  | false, true, _ => .lt
  | true, false, _ => .gt
  | true, true, t => (t ⟨0,by decide⟩ ⟨0,by decide⟩).swap

def revTerm : Raw revAr :=
  .app 2 0 true (fun _ => .app 0 0 false (fun i => Fin.elim0 i))

theorem reversal :
    literal revD (view 0 true revTerm) (view 0 false revTerm) = .gt :=
  rfl

#print axioms reversal
#print axioms right_le_left
#print axioms tuples
#print axioms relax
#print axioms joint
#print axioms boundary
end ForestPlaced
