import ForestPlaced
/- Codex and Anton Setzer. OpenAI grant-supported work.
   ForestExpressions §§3,10. The path lists only ordinary
   positive ancestors, nearest first, excluding the base.
   At last-label bound d use colour * (d+1) + last. -/
namespace ForestPaths
open ForestPlaced
variable {E : Type} {ar : E → Nat}

abbrev Path := List (Nat × Nat)

structure Base where
  level : Nat
  colour : Nat
  d : Nat
  offset : Nat

def levelScan (B : Base) (b : Nat) : Path → List (Option Nat)
  | [] => if B.level < b then [none] else []
  | (l,c) :: p =>
    if l < b then some c :: levelScan B l p else levelScan B b p

def colours (t c : Nat) : List (Option Nat) → Bool
  | [] => false
  | none :: _ => decide (t < c)
  | some a :: p => if a < c then colours t a p else colours t c p

def clear (B : Base) (b : Nat) : Path → Bool
  | [] => decide (B.level < b)
  | (l,c) :: p =>
    if l < b then decide (B.colour < c) && clear B l p else clear B b p

theorem threshold (B : Base) (b c : Nat) (p : Path) :
    colours B.colour c (levelScan B b p) =
      (clear B b p && decide (B.colour < c)) := by
  induction p generalizing b c with
  | nil => simp [levelScan,clear]; split <;> simp [colours, *]
  | cons u p ih =>
    obtain ⟨l,a⟩ := u
    by_cases h : l < b
    · simp only [levelScan,clear,h,ite_true,colours]
      split <;> rw [ih] <;> cases q : clear B l p <;> simp <;> omega
    · simp [levelScan,clear,h,ih]

def mark (B : Base) (p : Path) (b a : Nat) : Nat :=
  if colours B.colour (a / (B.d+1)) (levelScan B b p)
  then B.offset + a else a

theorem mark_lt (B : Base) (p : Path) (b : Nat) {a z : Nat} (h : a < z) :
    mark B p b a < mark B p b z := by
  have hz : a / (B.d+1) ≤ z / (B.d+1) := Nat.div_le_div_right (Nat.le_of_lt h)
  simp only [mark,threshold,Bool.and_eq_true,decide_eq_true_eq]
  cases q : clear B b p <;> simp
  · exact h
  · split <;> split <;> omega

def code (B : Base) (p : Path) : Raw ar → Raw ar
  | .point i => .point i
  | .nil => .nil
  | .cons x xs => .cons (code B p x) (code B p xs)
  | .tree b a i xs =>
    .tree b (mark B p b a) i (code B ((b,a / (B.d+1))::p) xs)
  | .app b i e xs => .app b i e (fun j => code B p (xs j))


theorem erased (B : Base) (b a c : Nat) (pre omitted p : Path)
    (h : ∀ x ∈ omitted, a < x.1) :
    levelScan B b (pre ++ (a,c)::(omitted ++ p)) =
    levelScan B b (pre ++ (a,c)::p) := by
  have drop (n : Nat) (hn : n ≤ a) :
      levelScan B n (omitted ++ p) = levelScan B n p := by
    induction omitted with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨l,t⟩ := x
      have q : a < l := h (l,t) (by simp)
      simp [levelScan, show ¬l < n by omega,
        ih (fun x hx => h x (by simp [hx]))]
  induction pre generalizing b with
  | nil =>
    by_cases e : a < b
    · simp [levelScan,e,drop a (by omega)]
    · simp [levelScan,e,drop b (by omega)]
  | cons x xs ih =>
    obtain ⟨l,t⟩ := x
    simp only [List.cons_append,levelScan,ih]

theorem erasedMark (B : Base) (b w a c : Nat) (pre omitted p : Path)
    (h : ∀ x ∈ omitted, a < x.1) :
    mark B (pre ++ (a,c)::(omitted ++ p)) b w =
    mark B (pre ++ (a,c)::p) b w := by
  simp only [mark,erased B b a c pre omitted p h]


theorem mark_cmp (B : Base) (p : Path) (b a z : Nat) :
    cmp (mark B p b a) (mark B p b z) = cmp a z := by
  rcases Nat.lt_trichotomy a z with l|e|g
  · simp [cmp,l,mark_lt B p b l]
  · simp [cmp,e]
  · have t := mark_lt B p b g
    simp [cmp,g,t,show ¬a < z by omega,show ¬mark B p b a < mark B p b z by omega]

private theorem diff (a b : Nat) (ne : a ≠ b) (x y : Ordering) :
    first (cmp a b) x = first (cmp a b) y := by
  unfold cmp
  split
  · rfl
  · split
    · rfl
    · omega

def isList : Raw ar → Bool
  | .nil | .cons .. => true
  | _ => false

def shaped : Raw ar → Prop
  | .tree _ _ _ xs => isList xs = true ∧ shaped xs
  | .cons x xs => isList x = false ∧ shaped x ∧ isList xs = true ∧ shaped xs
  | .app _ _ _ xs => ∀ i, isList (xs i) = false ∧ shaped (xs i)
  | _ => True

set_option maxHeartbeats 1500000 in
theorem colourSigns (B : Base) (p : Path) (D : Table ar)
    (s : Bool) (x y : Raw ar)
    (hx : shaped x) (hy : shaped y) (eq : isList x = isList y) :
    literal D (view B.level s (code B p x)) (view B.level s (code B p y)) =
    literal D (view B.level s x) (view B.level s y) := by
  unfold literal
  induction x generalizing p y with
  | point i | nil =>
    cases y <;> simp only [code, view] <;> repeat' first | rfl | split
  | cons x xs ih it =>
    cases y with
    | cons y ys =>
      simp only [shaped] at hx hy
      simp only [code,view,readPair,ih p y hx.2.1 hy.2.1 (hx.1.trans hy.1.symm),
        it p ys hx.2.2.2 hy.2.2.2 (hx.2.2.1.trans hy.2.2.1.symm)]
    | tree _ _ _ _ => cases eq
    | _ => simp only [code,view] <;> repeat' first | rfl | split
  | tree b a i xs ih =>
    cases y with
    | tree c z j ys =>
      simp only [shaped] at hx hy
      simp only [code,view]
      split
      · repeat' first | rfl | split
      · split
        · repeat' first | rfl | split
        · split
          · rfl
          · split
            · rfl
            · simp only [readPair]
              by_cases bc : b = c
              · subst c
                rw [mark_cmp]
                by_cases az : a = z
                · subst z; rw [ih _ ys hx.2 hy.2 (hx.1.trans hy.1.symm)]
                · exact congrArg (first _) (diff a z az _ _)
              · exact diff _ _ (by omega) _ _
    | cons _ _ => cases eq
    | _ => simp only [code,view] <;> repeat' first | rfl | split
  | app b i e xs ih =>
    cases y with
    | app c j f ys =>
      simp only [code,view]
      repeat' first | rfl | split
      simp only [shaped] at hx hy
      simp only [readPair]
      exact congrArg (fun z => first (cmp (b-B.level) (c-B.level)) (D e f z))
        (funext fun i => funext fun j =>
          ih i p (ys j) (hx i).2 (hy j).2 ((hx i).1.trans (hy j).1.symm))
    | _ => simp only [code,view] <;> repeat' first | rfl | split

def native (D : Table ar) (x y : Raw ar) :=
  literal D (view 0 false x) (view 0 false y)

def idx : Raw ar → Nat
  | .point i | .tree _ _ i _ | .app _ i _ _ => i
  | _ => 0

def covered (P : Raw ar → Prop) : Raw ar → Prop
  | .point i => P (.point i)
  | .nil => True
  | .cons x xs => covered P x ∧ covered P xs
  | .tree b a i xs => P (.tree b a i xs) ∧ covered P xs
  | .app b i e xs => P (.app b i e xs) ∧ ∀ j, covered P (xs j)

def Ranks (D : Table ar) (P : Raw ar → Prop) :=
  ∀ x y, P x → P y → cmp (idx x) (idx y) = native D x y

theorem subcmp (b c m : Nat) (h : m ≤ b) (g : m ≤ c) :
    cmp (b-m) (c-m) = cmp b c := by
  simp only [cmp,show b-m < c-m ↔ b < c by constructor <;> intro <;> omega,
    show c-m < b-m ↔ c < b by constructor <;> intro <;> omega]


theorem openedTree (m : Nat) (s : Bool) (b a i : Nat) (x : Raw ar) :
    view m s (.tree b a i x) =
    if b < m ∨ b = m ∧ s = true then Body.hole i
    else Body.node (b-m) a (view m s x) .nil := by
  by_cases h : b < m <;> simp [view,h]

theorem openedApp (m : Nat) (s : Bool) (b i : Nat) (e : E)
    (xs : Fin (ar e) → Raw ar) :
    view m s (.app b i e xs) =
    if b < m ∨ b = m ∧ s = true then Body.hole i
    else Body.call (b-m) e (fun j => view m s (xs j)) := by
  by_cases h : b < m <;> simp [view,h]

private theorem ltfirst (b c : Nat) (h : b < c) (o : Ordering) :
    first (cmp b c) o = .lt := by simp [first,cmp,h]

private theorem gtfirst (b c : Nat) (h : c < b) (o : Ordering) :
    first (cmp b c) o = .gt := by simp [first,cmp,h, show ¬b < c by omega]

private theorem cross {m b c : Nat} {s : Bool}
    (h : b < m ∨ b = m ∧ s = true)
    (g : ¬ (c < m ∨ c = m ∧ s = true)) : b < c := by
  rcases h with h|⟨h,rfl⟩
  · exact Nat.lt_of_lt_of_le h (Nat.le_of_not_gt (fun l => g (.inl l)))
  · subst b
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt (fun l => g (.inl l)))
      (fun e => g (.inr ⟨e.symm,rfl⟩))

set_option maxHeartbeats 2000000 in
theorem stopSigns {D : Table ar} {P : Raw ar → Prop} (rank : Ranks D P)
    (m : Nat) (s : Bool) (x y : Raw ar)
    (hx : shaped x) (hy : shaped y) (eq : isList x = isList y)
    (cx : covered P x) (cy : covered P y) :
    literal D (view m s x) (view m s y) = native D x y := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp only [native,literal,view] <;> repeat' first | rfl | split
  | cons x xs ih it =>
    cases y with
    | cons y ys =>
      simp only [shaped,covered] at hx hy cx cy
      unfold native literal at *
      simp only [view,readPair,ih y hx.2.1 hy.2.1 (hx.1.trans hy.1.symm) cx.1 cy.1,
        it ys hx.2.2.2 hy.2.2.2 (hx.2.2.1.trans hy.2.2.1.symm) cx.2 cy.2]
    | nil => rfl
    | _ => cases eq
  | point i =>
    cases y with
    | tree b a j ys | app b j f ys =>
      simp only [openedTree,openedApp]
      split
      · exact rank _ _ cx cy.1
      · simp [native,literal,view,readPair]
    | _ => rfl
  | tree b a i xs ih =>
    cases y with
    | point j =>
      simp only [openedTree]
      split
      · exact rank _ _ cx.1 cy
      · simp [native,literal,view,readPair]
    | cons _ _ | nil => cases eq
    | tree c z j ys =>
      simp only [openedTree]
      split <;> split
      · exact rank _ _ cx.1 cy.1
      · simp [native,literal,view,readPair,ltfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp [native,literal,view,readPair,gtfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp only [shaped,covered] at hx hy cx cy
        simp only [native,literal,view,readPair,Nat.not_lt_zero, Bool.false_eq_true,
          and_false,ite_false,Nat.sub_zero,subcmp b c m
            (Nat.le_of_not_gt (fun h => (show ¬(b < m ∨ b = m ∧ s = true) by assumption) (.inl h)))
            (Nat.le_of_not_gt (fun h => (show ¬(c < m ∨ c = m ∧ s = true) by assumption) (.inl h)))]
        have a' := ih ys hx.2 hy.2 (hx.1.trans hy.1.symm) cx.2 cy.2
        unfold native literal at a'
        rw [a']
    | app c j f ys =>
      simp only [openedTree,openedApp]
      split <;> split
      · exact rank _ _ cx.1 cy.1
      · simp [native,literal,view,readPair,ltfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp [native,literal,view,readPair,gtfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp only [shaped,covered] at hx hy cx cy
        simp only [native,literal,view,readPair,Nat.not_lt_zero, Bool.false_eq_true,
          and_false,ite_false,Nat.sub_zero,subcmp b c m
            (Nat.le_of_not_gt (fun h => (show ¬(b < m ∨ b = m ∧ s = true) by assumption) (.inl h)))
            (Nat.le_of_not_gt (fun h => (show ¬(c < m ∨ c = m ∧ s = true) by assumption) (.inl h)))]
  | app b i e xs ih =>
    cases y with
    | point j =>
      simp only [openedApp]
      split
      · exact rank _ _ cx.1 cy
      · simp [native,literal,view,readPair]
    | cons _ _ | nil => cases eq
    | tree c z j ys =>
      simp only [openedTree,openedApp]
      split <;> split
      · exact rank _ _ cx.1 cy.1
      · simp [native,literal,view,readPair,ltfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp [native,literal,view,readPair,gtfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp only [shaped,covered] at hx hy cx cy
        simp only [native,literal,view,readPair,Nat.not_lt_zero, Bool.false_eq_true,
          and_false,ite_false,Nat.sub_zero,subcmp b c m
            (Nat.le_of_not_gt (fun h => (show ¬(b < m ∨ b = m ∧ s = true) by assumption) (.inl h)))
            (Nat.le_of_not_gt (fun h => (show ¬(c < m ∨ c = m ∧ s = true) by assumption) (.inl h)))]
    | app c j f ys =>
      simp only [openedApp]
      split <;> split
      · exact rank _ _ cx.1 cy.1
      · simp [native,literal,view,readPair,ltfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp [native,literal,view,readPair,gtfirst b c (cross (m:=m) (s:=s) (by assumption) (by assumption))]
      · simp only [shaped,covered] at hx hy cx cy
        simp only [native,literal,view,readPair,Nat.not_lt_zero, Bool.false_eq_true,
          and_false,ite_false,Nat.sub_zero,subcmp b c m
            (Nat.le_of_not_gt (fun h => (show ¬(b < m ∨ b = m ∧ s = true) by assumption) (.inl h)))
            (Nat.le_of_not_gt (fun h => (show ¬(c < m ∨ c = m ∧ s = true) by assumption) (.inl h)))]
        exact congrArg (fun z => first (cmp b c) (D e f z))
          (funext fun i => funext fun j =>
            ih i (ys j) (hx i).2 (hy j).2 ((hx i).1.trans (hy j).1.symm)
              (cx.2 i) (cy.2 j))

def opened (B : Base) (p : Path) (s : Bool) (x : Raw ar) :=
  view B.level s (code B p x)

theorem sameSigns (B : Base) (p : Path) (s : Bool)
    {D : Table ar} {P : Raw ar → Prop} (rank : Ranks D P)
    (x y : Raw ar) (hx : shaped x) (hy : shaped y)
    (eq : isList x = isList y) (cx : covered P x) (cy : covered P y) :
    literal D (opened B p s x) (opened B p s y) = native D x y :=
  (colourSigns B p D s x y hx hy eq).trans
    (stopSigns rank _ _ x y hx hy eq cx cy)

def Ordinary (D : Table ar) : Raw ar → Prop
  | .tree _ _ _ xs => Ordinary D xs
  | .cons x xs => Ordinary D x ∧ Ordinary D xs
  | .app _ _ e xs => MonotoneAt D e ∧
      (∀ i j, i < j → native D (xs i) (xs j) = .lt) ∧ ∀ i, Ordinary D (xs i)
  | _ => True

/-- The remaining input from the order construction.
    Only mixed comparisons of the two views require
    a common order. No tuple sorting is assumed here. -/
def Mixed (D : Table ar) (B : Base) (p : Path) : Raw ar → Prop
  | .tree b a _ xs => B.level < b →
      Mixed D B ((b,a / (B.d+1))::p) xs
  | .cons x xs => Mixed D B p x ∧ Mixed D B p xs
  | .app b _ _ xs => B.level < b →
      Laws (literal D) (unionArgs (fun i => opened B p true (xs i))
        (fun i => opened B p false (xs i))) ∧ ∀ i, Mixed D B p (xs i)
  | _ => True

theorem localFromPath {D : Table ar} {P : Raw ar → Prop} (rank : Ranks D P)
    (B : Base) (p : Path) (t : Raw ar)
    (shape : shaped t) (cov : covered P t)
    (ord : Ordinary D t) (mix : Mixed D B p t) :
    Local D B.level (code B p t) := by
  induction t generalizing p with
  | point | nil => trivial
  | cons x xs ih it =>
    simp only [shaped,covered,Ordinary,Mixed] at shape cov ord mix
    exact ⟨ih p shape.2.1 cov.1 ord.1 mix.1, it p shape.2.2.2 cov.2 ord.2 mix.2⟩
  | tree b a i xs ih =>
    simp only [shaped,covered,Ordinary,Mixed] at shape cov ord mix
    exact fun h => ih _ shape.2 cov.2 ord (mix h)
  | app b i e xs ih =>
    simp only [shaped,covered,Ordinary,Mixed] at shape cov ord mix
    have sorted (s) : Inc (literal D) (fun j => opened B p s (xs j)) := by
      intro j k jk
      exact (sameSigns B p s rank _ _ (shape j).2 (shape k).2
        ((shape j).1.trans (shape k).1.symm) (cov.2 j) (cov.2 k)).trans
        (ord.2.1 j k jk)
    exact fun h => ⟨ord.1,(mix h).1,sorted true,sorted false,
      fun j => ih j p (shape j).2 (cov.2 j) (ord.2.2 j) ((mix h).2 j)⟩

theorem strictWeak {D : Table ar} {P : Raw ar → Prop} (rank : Ranks D P)
    (B : Base) (p : Path) (t : Raw ar)
    (shape : shaped t) (cov : covered P t)
    (ord : Ordinary D t) (mix : Mixed D B p t) :
    literal D (opened B p true t) (opened B p false t) ≠ .gt :=
  right_le_left _ (localFromPath rank B p t shape cov ord mix)


/-- The lower endpoint is fixed. none means no upper bound. -/
def allows (B : Base) (q : Option Nat) (b : Nat) :=
  decide (B.level < b) && match q with
    | none => true
    | some k => decide (b ≤ k)

def next (B : Base) (q : Option Nat) (l a : Nat) : Option Nat :=
  if allows B q l then
    if B.colour < a then none else some l
  else if l ≤ B.level then some B.level else q

def ceiling (B : Base) : Path → Option Nat
  | [] => none
  | (l,a) :: p => next B (ceiling B p) l a

theorem interval (B : Base) (p : Path) (b : Nat) :
    clear B b p = allows B (ceiling B p) b := by
  induction p generalizing b with
  | nil => simp [clear,allows,ceiling]
  | cons x p ih =>
    obtain ⟨l,a⟩ := x
    simp only [clear,ih,ceiling,next]
    generalize ceiling B p = q
    by_cases e : B.level < l
    · have g : ¬l ≤ B.level := by omega
      by_cases w : l < b
      · have a1 : B.level < b := by omega
        have a2 : ¬b ≤ l := by omega
        cases q with
        | none => by_cases c : B.colour < a <;> simp [allows,e,w,a1,a2,c]
        | some k =>
          by_cases j : l ≤ k
          · by_cases c : B.colour < a <;> simp [allows,e,w,a1,a2,c,j]
          · have nk : ¬b ≤ k := by omega
            simp [allows,e,g,w,a1,j,nk]
      · have a1 : b ≤ l := by omega
        cases q with
        | none => by_cases c : B.colour < a <;> simp [allows,e,w,c,a1]
        | some k =>
          by_cases j : l ≤ k
          · have a2 : b ≤ k := by omega
            by_cases c : B.colour < a <;> simp [allows,e,w,c,a1,a2,j]
          · simp [allows,e,g,w,j]
    · have g : l ≤ B.level := by omega
      by_cases w : l < b
      · by_cases h : B.level < b
        · have j : ¬b ≤ B.level := by omega
          cases q <;> simp [allows,e,g,w,h,j]
        · cases q <;> simp [allows,e,g,w,h]
      · have h : ¬B.level < b := by omega
        cases q <;> simp [allows,e,g,w,h]

/-- With a weak test retain ties too. This also covers
    stopping at the first tie, by reading the same prefix. -/
def weakScan (b : Nat) : Path → Path
  | [] => []
  | (l,c)::p =>
    if l ≤ b then (l,c)::weakScan l p else weakScan b p

theorem erasedWeak (b a c : Nat) (pre omitted p : Path)
    (h : ∀ x ∈ omitted, a < x.1) :
    weakScan b (pre ++ (a,c)::(omitted ++ p)) =
    weakScan b (pre ++ (a,c)::p) := by
  have drop (n : Nat) (hn : n ≤ a) :
      weakScan n (omitted ++ p) = weakScan n p := by
    induction omitted with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨l,t⟩ := x
      have q : a < l := h (l,t) (by simp)
      simp [weakScan, show ¬l ≤ n by omega,
        ih (fun x hx => h x (by simp [hx]))]
  induction pre generalizing b with
  | nil =>
    by_cases e : a ≤ b
    · simp [weakScan,e,drop a (by omega)]
    · simp [weakScan,e,drop b (by omega)]
  | cons x xs ih =>
    obtain ⟨l,t⟩ := x
    simp only [List.cons_append,weakScan,ih]

example : levelScan ⟨0,0,0,5⟩ 3 [(2,2),(1,1),(2,0),(1,1)] =
    [some 2, some 1, none] := by decide

example : weakScan 3 [(2,2),(3,1),(2,2),(1,1)] =
    [(2,2),(2,2),(1,1)] := by decide

#print axioms erasedWeak
#print axioms interval
#print axioms erasedMark
#print axioms sameSigns
#print axioms strictWeak
end ForestPaths
