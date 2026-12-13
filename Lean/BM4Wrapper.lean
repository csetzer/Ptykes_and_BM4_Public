import BM4Tie
import BM4Support

/- The outer list in the colour-zero summand.
   The entries are the actual normalized calls, and their
   order uses the two-symbol table on the empty diagram. -/
namespace BM4Wrapper
open BM4CutWitness BM4Names BM4Scan BM4Rise BM4Transport BM4Tie.Side
open BM4Support.Prune
variable {w z : Word} {mode other : Bool} {v i n d r : Nat} {cs f : Forest}

def roots (w : Word) := parse w 0 0 w.length

theorem atZero (ok : accepted w mode = true) (I : i < w.length) (D : depth w i = 0) :
    level w i = 0 ∧ colour w i = 0 := by
  have H := List.all_eq_true.mp ok i (List.mem_range.mpr I)
  unfold checkAt at H
  simp only [Bool.and_eq_true] at H
  have B : bottom w i = [] := by
    cases E : bottom w i with
    | nil => rfl
    | cons j xs =>
      have P : j ∈ bottom w i := by rw [E]; simp
      have := (Cross.minBound _ _ _ P).1
      omega
  have L := H.1.1.1.1.2
  have := of_decide_eq_true H.1.1.1.1.1
  simp [B] at L
  omega

theorem parsed (ok : accepted w mode = true) :
    Fits w 0 0 (roots w) ∧ size (roots w) = w.length := by
  have init : 0 < w.length → depth w 0 ≤ 0 := by
    intro I
    have H := List.all_eq_true.mp ok 0 (List.mem_range.mpr I)
    unfold checkAt at H
    simp only [Bool.and_eq_true] at H
    have L := H.1.1.1.1.2
    simp [bottom,minima] at L
    exact Nat.le_of_eq L.1
  obtain ⟨A,B,C⟩ := parseSpec ok 0 0 w.length (by omega) (by omega) init
  exact ⟨⟨A,B,C⟩,by unfold roots; omega⟩

theorem serialize (H : numbered (depth w) n d f) :
    (indices f).map (col w) = serial w d f := by
  induction f generalizing n d with
  | nil => rfl
  | node j a b ha hb =>
    obtain ⟨rfl,D,A,B⟩ := H
    rw [indices,List.map_cons,List.map_append,ha A,hb B]
    simp [serial,pre,col,D]

theorem reconstruct (ok : accepted w mode = true) :
    serial w 0 (roots w) = w := by
  obtain ⟨H,L⟩ := parsed ok
  rw [← serialize H.shape,indexRange _ _ _ _ H.shape,L]
  apply List.ext_getElem
  · simp
  intro i h hi
  rw [List.getElem_map,List.getElem_range']
  simpa using atCol hi

def entry (w : Word) (v : Nat) := (localCall w 0 0 v).head

def entries (w : Word) : Forest → List Symbol
  | .nil => []
  | .node i _ rs => entry w i :: entries w rs

def wrap (w : Word) := entries w (roots w)

def test (s t : Symbol) := reads s t (fun _ _ => .eq)
def cmp (a b : List Symbol) := List.compareLex test a b

def closedEntry (s : Symbol) :=
  s.arity = 0 ∧ args s.code = [] ∧ free s.code = []

theorem noFree (xs : RawBody) (g : Key → Nat) :
    free ((xs.map (classify 0)).map (change g)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [free,old,classify,change] at ih ⊢ <;> exact ih

theorem closedRoot (ok : accepted w mode = true) (I : i < w.length) (D : depth w i = 0) :
    closedEntry (entry w i) ∧ (localCall w 0 0 i).values = [] := by
  have L := (atZero ok I D).1
  have A := isReady ok 0 0 i (Nat.le_refl _) I (.inl L)
  have V : (localCall w 0 0 i).values = [] := by
    rw [localExact ok 0 0 i (Nat.le_refl _) I (.inl L)]
    simp [names,BM4Names.tuple,body,normRead,L,closed,places,BM4Names.unique]
  have B := callOk ok 0 0 i (Nat.le_refl _) I (.inl L)
  refine ⟨⟨?_,?_,?_⟩,V⟩
  · exact (show (localCall w 0 0 i).values.length = (entry w i).arity from B.1).symm.trans
      (by rw [V]; rfl)
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro j h
    have H := A j h
    rw [V] at H
    exact Nat.not_lt_zero _ H
  · rw [entry,localExact ok 0 0 i (Nat.le_refl _) I (.inl L)]
    exact noFree _ _

theorem rootSign {j : Nat} {ds : Forest}
    (ok : accepted w mode = true) (oz : accepted z other = true)
    (I : Complete w i cs) (J : Complete z j ds) (D : depth w i = 0) (E : depth z j = 0)
    (M : Matrix) :
    reads (entry w i) (entry z j) M = compare (root w i cs) (root z j ds) := by
  have U : i < w.length := by have := I.fits; omega
  have V : j < z.length := by have := J.fits; omega
  have A := (atZero ok U D).1
  have B := (atZero oz V E).1
  have S := assembledSign ok oz 0 0 0 i j (by decide) (by decide) U V (.inl A) (.inl B)
  rw [normRead,normRead,A,B,equalBase,cellsEq I,cellsEq J] at S
  refine Eq.trans ?_ S
  unfold compareCalls reads
  apply onLists
  intro x hx
  have H := (closedRoot ok U D).1.2.1
  rw [H] at hx
  contradiction

theorem signs {g : Forest} {m : Nat}
    (ok : accepted w mode = true) (oz : accepted z other = true)
    (H : Fits w n 0 f) (G : Fits z m 0 g) :
    cmp (entries w f) (entries z g) = compare (row w f) (row z g) := by
  induction f generalizing g n m with
  | nil => cases g <;> rfl
  | node i cs rs _ ih =>
    cases g with
    | nil => rfl
    | node j ds ss =>
      obtain ⟨_,D,I,R⟩ := parts H
      obtain ⟨_,E,J,S⟩ := parts G
      rw [entries,entries,row,row,List.compare_cons_cons,← rootSign ok oz I J D E (fun _ _ => .eq),
        ← ih R S]
      unfold cmp; rw [List.compareLex_cons_cons]; rfl

theorem native (ok : accepted w mode = true) (oz : accepted z other = true) :
    cmp (wrap w) (wrap z) = compare (flat w) (flat z) := by
  rw [wrap,wrap,signs ok oz (parsed ok).1 (parsed oz).1]
  have F := forestSign w z (roots w) (roots z) 0 [] []
    (by intro x xs h; contradiction) (by intro x xs h; contradiction)
  rw [reconstruct ok,reconstruct oz,List.append_nil,List.append_nil,Std.compare_self] at F
  rw [F]
  cases compare (row w (roots w)) (row z (roots z)) <;> rfl

def admissibleList (xs : List Symbol) :=
  (∀ a ∈ xs, closedEntry a) ∧ xs.Pairwise (fun a b => test a b ≠ .lt)

theorem origin (H : Fits w n 0 f) {a : Symbol} (h : a ∈ entries w f) :
    ∃ i cs, depth w i = 0 ∧ Complete w i cs ∧ a = entry w i ∧ root w i cs ∈ row w f := by
  induction f generalizing n with
  | nil => contradiction
  | node i cs rs _ ih =>
    obtain ⟨_,D,I,R⟩ := parts H
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨_,_,D,I,rfl,List.mem_cons_self⟩
    obtain ⟨j,ds,E,J,A,B⟩ := ih R e
    exact ⟨j,ds,E,J,A,List.mem_cons_of_mem _ B⟩

theorem rowOK (ok : accepted w mode = true) (H : Fits w n 0 f) :
    admissibleList (entries w f) := by
  constructor
  · intro a h
    obtain ⟨i,cs,D,I,rfl,_⟩ := origin H h
    exact (closedRoot ok (by have := I.fits; omega) D).1
  · induction f generalizing n with
    | nil => exact .nil
    | node i cs rs _ ih =>
      obtain ⟨_,D,I,R⟩ := parts H
      refine List.pairwise_cons.mpr ⟨?_,ih R⟩
      intro a h
      obtain ⟨j,ds,E,J,rfl,B⟩ := origin R h
      rw [test,rootSign ok ok I J D E]
      exact (List.pairwise_cons.mp (orderRow ok H)).1 _ B

theorem checked (ok : accepted w mode = true) : admissibleList (wrap w) :=
  rowOK ok (parsed ok).1

#print axioms native
#print axioms checked

-- Remove a prefix ending immediately before a depth-zero root.
namespace Drop
variable {p j : Nat}
def shift (p i : Nat) := p+i

theorem data (h : i < (w.drop p).length) :
    depth (w.drop p) i = depth w (p+i) ∧ level (w.drop p) i = level w (p+i) ∧
    colour (w.drop p) i = colour w (p+i) := by
  have E := h
  rw [List.length_drop] at E
  have L := atCol (w:=w.drop p) h
  rw [List.getElem_drop,← atCol (w:=w) (i:=p+i) (by omega)] at L
  simpa [col] using L

theorem beforeZero (w : Word) (p : Nat) : before (depth w) p 0 = [] := by
  cases E : before (depth w) p 0 with
  | nil => rfl
  | cons i xs =>
    have H : i ∈ before (depth w) p 0 := by rw [E]; simp
    have := (Cross.minBound _ _ _ H).1
    omega

theorem path (D : depth w p = 0) (I : i ≤ (w.drop p).length) (d : Nat)
    (Z : i = 0 → d = 0) :
    before (depth w) (p+i) d = (before (depth (w.drop p)) i d).map (shift p) := by
  induction i generalizing d with
  | zero => rw [Z rfl,Nat.add_zero,beforeZero,beforeZero]; rfl
  | succ i ih =>
    rw [← Nat.add_assoc,beforeStep,beforeStep,(data (by omega : i < (w.drop p).length)).1]
    split
    · rw [List.map_cons,ih (by omega) _ (by intro h; subst i; exact D)]
      rfl
    · rename_i h
      rw [ih (by omega) _ (by intro e; subst i; simp [D] at h; exact h)]

theorem ancestors (D : depth w p = 0) (I : i < (w.drop p).length) :
    bottom w (p+i) = (bottom (w.drop p) i).map (shift p) := by
  unfold bottom
  rw [(data I).1]
  exact path D (by omega) _ (by intro e; subst i; exact D)

theorem cellsDrop (I : i < (w.drop p).length) :
    cells w (p+i) = cells (w.drop p) i := by
  have aux (n j : Nat) (H : j+n ≤ (w.drop p).length) :
      Cross.slice w (p+i) (p+j) n (rel w (p+i)) =
      Cross.slice (w.drop p) i j n (rel (w.drop p) i) := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      have J : j < (w.drop p).length := by omega
      obtain ⟨A,B,C⟩ := data J
      have R : rel (w.drop p) i j = rel w (p+i) (p+j) := by simp [rel,A,B,C,(data I).1]
      have E : (p+j == p+i) = (j == i) := by apply Bool.eq_iff_iff.mpr; simp
      unfold Cross.slice at ih ⊢
      rw [List.range'_succ,List.range'_succ,List.takeWhile_cons,List.takeWhile_cons,E,A,(data I).1]
      split
      · rw [List.map_cons,List.map_cons,R,Nat.add_assoc p j 1]
        have F := ih (j+1) (by omega)
        rw [(data I).1] at F
        rw [F]
      · rfl
  rw [cells,cells,Cross.whole,Cross.whole,
    show w.length-(p+i) = (w.drop p).length-i by rw [List.length_drop]; omega]
  exact aux _ _ (by omega)

theorem reading (I : i < (w.drop p).length) (a b : Bool) :
    read w (p+i) a b = read (w.drop p) i a b := by
  rw [Cross.Cut.viewRead,Cross.Cut.viewRead,cellsDrop I,(data I).2.1]

theorem near (D : depth w p = 0) (I : i ≤ (w.drop p).length) (L : 0 < i) (d : Nat) :
    Cross.Cut.nearAt w (p+i) d = (Cross.Cut.nearAt (w.drop p) i d).map (shift p) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [← Nat.add_assoc,Cross.Cut.nearStep,Cross.Cut.nearStep,(data (by omega : i < (w.drop p).length)).1]
    split
    · rfl
    · rename_i h
      exact ih (by omega) (by cases i <;> simp_all)

theorem guardEq (I : i < (w.drop p).length) (J : j < i) (s : Bool) :
    BM4CutWitness.guard w (p+i) (p+j) s = BM4CutWitness.guard (w.drop p) i j s := by
  have K := Nat.lt_trans J I
  simp only [BM4CutWitness.guard,(data I).2.1,(data K).2.1,reading I,reading K]

theorem acceptedDrop (ok : accepted w mode = true) (D : depth w p = 0) :
    accepted (w.drop p) mode = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have I := List.mem_range.mp hi
  have L := I
  rw [List.length_drop] at L
  have G := List.all_eq_true.mp ok (p+i) (List.mem_range.mpr (by omega))
  obtain ⟨A,B,C⟩ := data I
  have S (t : Bool) : minima (level w) t (level w (p+i)) (bottom w (p+i)) =
      (minima (level (w.drop p)) t (level (w.drop p) i) (bottom (w.drop p) i)).map (shift p) := by
    rw [ancestors D I,← B]
    exact Cross.Lower.Repeat.mapMin _ _ _ _ _ _ (fun j h =>
      (data (Nat.lt_trans (chainLt _ _ _ h) I)).2.1.symm)
  have M : middle w (p+i) = (middle (w.drop p) i).map (shift p) := S false
  have F : caller w (p+i) = (caller (w.drop p) i).map (shift p) := by
    unfold caller
    rw [S,List.find?_map,← C]
    congr 1
    apply findEq
    intro j h
    simp [shift,(data (Nat.lt_trans (scanLt _ _ true _ h) I)).2.2]; rfl
  unfold caller at F
  unfold checkAt at G ⊢
  dsimp only
  simp only [Bool.and_eq_true] at G ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := G
  refine ⟨⟨⟨⟨⟨by rwa [B,C],?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [ancestors D I,List.head?_map] at b
    cases E : (bottom (w.drop p) i).head? with
    | none => rw [E] at b; rwa [A,B]
    | some j =>
      have J := Nat.lt_trans (chainLt _ _ _ (List.mem_of_mem_head? E)) I
      rw [E] at b
      simpa only [Option.map_some,shift,A,B,(data J).1,(data J).2.1] using b
  · rw [M,List.head?_map] at c
    cases E : (middle (w.drop p) i).head? with
    | none => rw [E] at c; rwa [B]
    | some j =>
      have J := Nat.lt_trans (scanLt _ _ false _ (List.mem_of_mem_head? E)) I
      rw [E] at c
      simpa only [Option.map_some,shift,C,(data J).2.2] using c
  · by_cases Z : i = 0
    · subst i; rfl
    have H := near D (Nat.le_of_lt I) (by omega) (depth w (p+i))
    unfold Cross.Cut.nearAt at H
    rw [← A] at H
    rw [← A,H] at d
    cases E : (List.range i).reverse.find? (fun j => decide (depth (w.drop p) j ≤ depth (w.drop p) i)) with
    | none => rfl
    | some j =>
      have J := Nat.lt_trans (rangeLt (Nat.le_refl i) j (List.mem_of_find?_eq_some E)) I
      rw [E] at d
      simpa only [Option.map_some,shift,(data J).1,reading I,reading J] using d
  · rw [S,List.head?_map] at e
    cases E : (minima (level (w.drop p)) true (level (w.drop p) i) (bottom (w.drop p) i)).head? with
    | none => rfl
    | some j =>
      have J := scanLt _ _ true _ (List.mem_of_mem_head? E)
      rw [E] at e
      simpa only [Option.map_some,shift,B,(data (Nat.lt_trans J I)).2.1,guardEq I J] using e
  · rw [F] at f
    cases E : (minima (level (w.drop p)) true (level (w.drop p) i) (bottom (w.drop p) i)).find?
        (fun j => decide (colour (w.drop p) j ≤ colour (w.drop p) i)) with
    | none => rfl
    | some j =>
      have J := scanLt _ _ true _ (List.mem_of_find?_eq_some E)
      rw [E] at f
      simpa only [Option.map_some,shift,C,(data (Nat.lt_trans J I)).2.2,guardEq I J] using f
end Drop

-- A root interval is itself an accepted one-tree word.
def single (w : Word) :=
  0 < w.length ∧ depth w 0 = 0 ∧ ∀ j, 0 < j → j < w.length → 0 < depth w j

theorem isolate (ok : accepted w mode = true) (D : depth w i = 0)
    (I : Complete w i cs) (B : bounded r w) :
    accepted (cells w i) mode = true ∧ bounded r (cells w i) ∧ single (cells w i) := by
  have P := BM4Tie.Climb.subPrefix w i
  rw [D] at P
  have E : BM4Tie.Climb.liftDepth 0 (cells w i) = cells w i := by
    simp [BM4Tie.Climb.liftDepth]
  rw [E,List.prefix_iff_eq_take] at P
  have H := I.fits
  have L : (cells w i).length = 1+size cs := by
    rw [cells,List.length_map,BM4Rise.interval _ _ _ I,List.length_cons,
      indexRange _ _ _ _ I.shape,List.length_range']; omega
  have A := Drop.acceptedDrop ok D
  have S (j : Nat) (l : j < (cells w i).length) :
      depth (cells w i) j = depth w (i+j) ∧ colour (cells w i) j = colour w (i+j) := by
    have V : j < (w.drop i).length := by rw [List.length_drop]; omega
    obtain ⟨X,_,Y⟩ := Drop.data V
    rw [P,depthEq _ l,colourEq _ l,X,Y]
    simp
  refine ⟨by rw [P]; exact prefixAccepted A _,fun j l => ?_,by omega,?_,?_⟩
  · rw [(S _ l).2]; exact B _ (by omega)
  · rw [(S 0 (by omega)).1,Nat.add_zero,D]
  · intro j u v
    rw [(S j v).1]
    have K := deeper _ _ _ I.shape (i+j) (by
      apply List.mem_range'.mpr
      exact ⟨j-1,by omega,by simp; omega⟩)
    omega

theorem singleCells (S : single w) : cells w 0 = w := by
  obtain ⟨L,D,H⟩ := S
  have E : subtree w 0 = List.range w.length := by
    unfold subtree
    rw [List.drop_zero]
    have all (f : Nat → Bool) (xs : List Nat) (A : ∀ i ∈ xs, f i = true) : xs.takeWhile f = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.takeWhile_cons,ite_eq_left (A _ List.mem_cons_self),ih (fun _ h => A _ (List.mem_cons_of_mem _ h))]
    apply all
    intro i hi
    have := List.mem_range.mp hi
    by_cases Z : i = 0
    · simp [Z]
    · simp [H i (by omega) this,D]
  rw [cells,E]
  apply List.ext_getElem
  · simp
  intro i h hi
  rw [List.getElem_map,List.getElem_range,← atCol hi]
  simp [rel,D,col]

def Tree (r : Nat) (m : Bool) :=
  {w : Word // accepted w m = true ∧ bounded r w ∧ single w}

def treeLt {r mode} (x y : Tree r mode) :=
  test (entry x.val 0) (entry y.val 0) = .lt

theorem treeSign (x : Tree r mode) (y : Tree r other) :
    test (entry x.val 0) (entry y.val 0) = compare (flat x.val) (flat y.val) := by
  have A := complete x.property.1 0 x.property.2.2.1
  have B := complete y.property.1 0 y.property.2.2.1
  rw [test,rootSign x.property.1 y.property.1 A B x.property.2.2.2.1 y.property.2.2.2.1]
  unfold root
  rw [← cellsEq A,← cellsEq B,singleCells x.property.2.2,singleCells y.property.2.2]

def represented (r : Nat) (m : Bool) (x : Key) :=
  ∃ t : Tree r m, x = flat t.val

theorem singleAcc (H : WellFounded (treeLt (r:=r) (mode:=mode))) :
    accessible (represented r mode) := by
  rintro _ ⟨t,rfl⟩
  induction t using H.induction with
  | h t ih =>
    constructor
    rintro _ ⟨⟨u,rfl⟩,l⟩
    exact ih u (by rwa [treeLt,treeSign])

theorem legal (ok : accepted w mode = true) (B : bounded r w) (H : Fits w n 0 f) :
    legalRow (represented r mode) (row w f) := by
  refine ⟨orderRow ok H,?_⟩
  induction f generalizing n with
  | nil => simp [row]
  | node i cs rs _ ih =>
    obtain ⟨_,D,I,R⟩ := parts H
    intro x h
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨⟨cells w i,isolate ok D I B⟩,by simp [root,cellsEq I]⟩
    · exact ih R x e

theorem singleReduction (r : Nat) (mode : Bool) :
    WellFounded (XiForward.earlier (r:=r) (mode:=mode)) ↔
      WellFounded (treeLt (r:=r) (mode:=mode)) := by
  constructor
  · intro H
    exact XiForward.Tables.pull (fun x : Tree r mode =>
      (⟨x.val,x.property.1,x.property.2.1⟩ : XiForward.Forests r mode))
      (fun x y l => by rw [treeLt,treeSign] at l; exact l) H
  · intro H
    have A := rows _ (singleAcc H)
    let code (x : XiForward.Forests r mode) := row x.val (roots x.val)
    have C (x : XiForward.Forests r mode) : legalRow (represented r mode) (code x) :=
      legal x.property.1 x.property.2 (parsed x.property.1).1
    have S (x y : XiForward.Forests r mode) (l : XiForward.earlier x y) :
        compare (code x) (code y) = .lt := by
      have E := native x.property.1 y.property.1
      rw [wrap,wrap,signs x.property.1 y.property.1 (parsed x.property.1).1
        (parsed y.property.1).1] at E
      exact E.trans l
    constructor
    intro x
    have F := A _ (C x)
    generalize e : code x = u at F
    induction F generalizing x with
    | intro u _ ih =>
      constructor
      intro y l
      exact ih _ ⟨C y,by rw [← e]; exact S y x l⟩ y rfl

#print axioms singleReduction

-- Isolating a root preserves its actual symbol, not just its sign.
theorem sameEntry (ok : accepted w mode = true) (D : depth w i = 0)
    (I : Complete w i cs) (B : bounded r w) :
    entry (cells w i) 0 = entry w i := by
  obtain ⟨A,_,S⟩ := isolate ok D I B
  have H : i < w.length := by have := I.fits; omega
  have U := (atZero ok H D).1
  have V := (atZero A S.1 S.2.1).1
  rw [entry,entry,localExact A _ _ _ (by decide) S.1 (.inl V),
    localExact ok _ _ _ (by decide) H (.inl U)]
  simp only [body,normRead,U,V,singleCells S]

theorem occursAlone (ok : accepted w mode = true) (B : bounded r w) (a : Symbol)
    (h : a ∈ wrap w) : ∃ t : Tree r mode, entry t.val 0 = a := by
  obtain ⟨i,cs,D,I,rfl,_⟩ := origin (parsed ok).1 h
  exact ⟨⟨cells w i,isolate ok D I B⟩,sameEntry ok D I B⟩

theorem flatInjective (x y : Word) (e : flat x = flat y) : x = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons a xs => obtain ⟨a,b,c⟩ := a; contradiction
  | cons a xs ih =>
    obtain ⟨a,b,c⟩ := a
    cases y with
    | nil => contradiction
    | cons d ys =>
      obtain ⟨d,f,g⟩ := d
      simp [flat] at e
      obtain ⟨⟨rfl,rfl,rfl⟩,h⟩ := e
      rw [ih _ h]

theorem injective (ok : accepted w mode = true) (oz : accepted z other = true)
    (e : wrap w = wrap z) : w = z := by
  apply flatInjective
  apply Std.LawfulEqOrd.compare_eq_iff_eq.mp
  rw [← native ok oz,e,native oz oz,Std.compare_self]

-- Native lexicographic descent for an arbitrary nonempty history.
private def columnCmp (x y : Column) :=
  (compare x.1 y.1).then ((compare x.2.1 y.2.1).then (compare x.2.2 y.2.2))

private theorem flatLex (x y : Word) :
    compare (flat x) (flat y) = List.compareLex columnCmp x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    obtain ⟨a,b,c⟩ := a
    cases y with
    | nil => rfl
    | cons d ys =>
      obtain ⟨d,f,g⟩ := d
      rw [flat,flat,List.compare_cons_cons,List.compareLex_cons_cons,ih]
      simp [columnCmp,List.compare_cons_cons,Ordering.then_assoc]

theorem historyLt (e : Below w z) : compare (flat w) (flat z) = .lt := by
  have one {u : Word} (h : 0 < u.length) (q : Nat) :
      compare (flat (BM4Support.step u q)) (flat u) = .lt := by
    rw [flatLex]
    exact (expansion h q).1
  induction e with
  | first _ q h => exact one h q
  | next q h _ ih => exact Std.TransCmp.lt_trans (one h q) ih

def Segment (r : Nat) := {u : Word // Below u (diagonal (r+1))}

def forestOf (x : Segment r) : XiForward.Forests r true :=
  ⟨x.val,generatedBound x.property⟩

theorem segmentWF (H : WellFounded (treeLt (r:=r) (mode:=true))) :
    WellFounded (fun x y : Segment r => Below x.val y.val) :=
  XiForward.Tables.pull forestOf (fun _ _ e => historyLt e)
    ((singleReduction r true).mpr H)

#print axioms occursAlone
#print axioms injective
#print axioms segmentWF
end BM4Wrapper

namespace BM4Wrapper
open BM4CutWitness BM4Names BM4Scan BM4Rise BM4Support.Prune
variable {w : Word} {mode : Bool} {r : Nat}

-- The target contains only the symbols. It does not carry a
-- distinguished source word or a chosen occurrence in a forest.
def Roots (r : Nat) (mode : Bool) :=
  {a : Symbol // ∃ t : Tree r mode, entry t.val 0 = a}

def symbolLt {r mode} (a b : Roots r mode) := test a.val b.val = .lt

theorem rootChecks (t : Tree r mode) :
    closedEntry (entry t.val 0) ∧
    ∀ a ∈ support (level t.val) (colour t.val)
      (fun v => (atCaller t.val 0 v).head) 0 (BM4Rise.children t.val 0),
      passes a (entry t.val 0) = true := by
  obtain ⟨G,_,H⟩ := t.property
  have E := (atZero G H.1 H.2.1).1
  refine ⟨(closedRoot G H.1 H.2.1).1,?_⟩
  intro a h
  have F := allGuards G 0 H.1 a h
  simpa only [atCaller,E,Nat.zero_sub,Nat.max_self,entry] using F

theorem symbolReduction (r : Nat) (mode : Bool) :
    WellFounded (XiForward.earlier (r:=r) (mode:=mode)) ↔
      WellFounded (symbolLt (r:=r) (mode:=mode)) := by
  rw [singleReduction]
  constructor
  · intro H
    refine XiForward.Tables.pull (fun a : Roots r mode => Classical.choose a.property) ?_ H
    intro x y l
    rw [treeLt,Classical.choose_spec x.property,Classical.choose_spec y.property]
    exact l
  · intro H
    exact XiForward.Tables.pull (fun x : Tree r mode =>
      (⟨entry x.val 0,x,rfl⟩ : Roots r mode)) (fun _ _ l => l) H

theorem ordinaryAccepted (ok : accepted w true = true) : accepted w false = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have H := List.all_eq_true.mp ok i hi
  unfold checkAt at H ⊢
  simp only [Bool.and_eq_true] at H ⊢
  refine ⟨H.1,?_⟩
  have F := H.2
  split
  · rfl
  · rename_i j e
    rw [e] at F
    simp only [Bool.or_eq_true] at F ⊢
    apply F.imp_right
    intro G
    unfold BM4CutWitness.guard at G ⊢
    dsimp only at G ⊢
    cases L : decide (level w j < level w i) with
    | false => rw [L] at G; simpa [BM4CutWitness.read] using G
    | true =>
      rw [L] at G
      exact beq_iff_eq.mpr (Std.TransCmp.lt_of_lt_of_isLE (beq_iff_eq.mp G)
        (strictSmaller w j true))

theorem fromOrdinaryRoots (H : WellFounded (symbolLt (r:=r) (mode:=false))) :
    WellFounded (fun x y : Segment r => Below x.val y.val) := by
  have F := (symbolReduction r false).mpr H
  exact XiForward.Tables.pull (fun x : Segment r =>
    (⟨x.val,ordinaryAccepted (generatedBound x.property).1,
      (generatedBound x.property).2⟩ : XiForward.Forests r false))
    (fun _ _ e => historyLt e) F

#print axioms rootChecks
#print axioms symbolReduction
#print axioms fromOrdinaryRoots
end BM4Wrapper
