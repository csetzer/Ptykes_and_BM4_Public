import PtyxNullary

/- Codex developed and checked these proofs with access
   provided by an OpenAI grant. Paper II, R334.
   Form all finite trees, compute signs by bounded
   iteration, then test admission including the guard.
   Use the subtype of admitted trees as the body order.
   Compare tags, then use the supplied finite listings
   to decide equality of labels and children.
   Only nullary components are admitted. -/
namespace PtyxTwo.Nullary.Syntax
open OrderedPlaces (Order)
variable {S X : Type} {Q : Rules S Cell}

inductive Tree (Q : Rules S Cell) (X : Type) where
  | node (s : S) (p : Q.P s → X) (k : Q.N s → Tree Q X)

open Tree
def allTests {I : Type} (l : StructuredPlaces.Listing I)
    (P : I → Prop) (test : ∀ i, Decidable (P i)) :
    Decidable (∀ i, P i) := by
  let check := fun i => @decide (P i) (test i)
  apply decidable_of_iff (l.order.all check = true)
  rw [List.all_eq_true]
  exact ⟨fun h i => @of_decide_eq_true _ (test i) (h i (l.covers i)),
    fun h i _ => @decide_eq_true _ (test i) (h i)⟩

def tupleEq {I A : Type} (l : StructuredPlaces.Listing I)
    (a b : I → A) (test : ∀ i, Decidable (a i = b i)) :
    Decidable (a = b) := by
  letI := allTests l (fun i => a i = b i) test
  exact decidable_of_iff (∀ i, a i = b i) ⟨funext,congrFun⟩

def nodeEq [DecidableEq S] [DecidableEq X]
    (s : S) (p : Q.P s → X) (k : Q.N s → Tree Q X)
    (recEq : ∀ i y, Decidable (k i = y))
    (t : S) (q : Q.P t → X) (l : Q.N t → Tree Q X) :
    Decidable (node s p k = node t q l) := by
  by_cases e : s = t
  · subst t
    letI := tupleEq (Q.pts s) p q (fun _ => inferInstance)
    letI := tupleEq (Q.ids s) k l (fun i => recEq i (l i))
    apply decidable_of_iff (p = q ∧ k = l)
    constructor
    · rintro ⟨rfl,rfl⟩
      rfl
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
  · exact isFalse fun h => e (Tree.node.inj h).1

def treeEq [DecidableEq S] [DecidableEq X] :
    (a b : Tree Q X) → Decidable (a = b)
  | node s p k, node t q l =>
    nodeEq s p k (fun i y => treeEq (k i) y) t q l

instance [DecidableEq S] [DecidableEq X] : DecidableEq (Tree Q X) :=
  treeEq

#print axioms treeEq

def bound {I : Type} (f : I → Nat) : List I → Nat
  | [] => 0
  | i :: l => max (f i) (bound f l)

theorem leBound {I : Type} (f : I → Nat) (i : I) (l : List I)
    (h : i ∈ l) : f i ≤ bound f l := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [bound]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def depth : Tree Q X → Nat
  | node s _ k => bound (fun i => depth (k i)) (Q.ids s).order + 1

theorem smaller (s : S) (p : Q.P s → X) (k : Q.N s → Tree Q X) (i : Q.N s) :
    depth (k i) < depth (node s p k) := by
  rw [depth]
  exact Nat.lt_succ_of_le (leBound (fun j => depth (k j)) i _ ((Q.ids s).covers i))

variable [DecidableEq S] [DecidableEq X] (o : Order X)
abbrev Signs (Q : Rules S Cell) (X : Type) := Tree Q X → Tree Q X → Ordering

def step (c : Signs Q X) : Signs Q X
  | node s p k, node t q l =>
    Q.cmp s t (matrix o (Sum.elim p q))
      (induce (body c).fragment (Sum.elim k l))

theorem localStep {c d : Signs Q X} (x y : Tree Q X) (n : Nat)
    (hx : depth x ≤ n+1) (hy : depth y ≤ n+1)
    (h : ∀ a b, depth a ≤ n → depth b ≤ n → c a b = d a b) :
    step o c x y = step o d x y := by
  cases x with | node s p k =>
  cases y with | node t q l =>
  have b (i : Q.N s ⊕ Q.N t) : depth (Sum.elim k l i) ≤ n := by
    cases i with
    | inl i => exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller s p k i) hx)
    | inr i => exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller t q l i) hy)
  have e : restrict (body c).fragment (Sum.elim k l) =
      restrict (body d).fragment (Sum.elim k l) := by
    refine congrArg (Fragment.mk _) ?_
    funext i j
    exact congrArg BM4Four.nullCell (h _ _ (b i) (b j))
  simp only [step,induce,e]

def stage : Nat → Signs Q X
  | 0 => fun _ _ => .eq
  | n+1 => step o (stage n)

theorem stable (n m : Nat) (hm : n ≤ m) (x y : Tree Q X)
    (hx : depth x ≤ n) (hy : depth y ≤ n) :
    stage o n x y = stage o m x y := by
  induction n generalizing m x y with
  | zero => cases x; rw [depth] at hx; omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [stage,stage]
      exact localStep o x y n hx hy (ih m (Nat.le_of_succ_le_succ hm))

def cmp (x y : Tree Q X) := stage o (max (depth x) (depth y)) x y

theorem equation (x y : Tree Q X) :
    step o (cmp o) x y = cmp o x y := by
  let n := max (depth x) (depth y)
  have hx : depth x ≤ n := Nat.le_max_left _ _
  have hy : depth y ≤ n := Nat.le_max_right _ _
  refine (localStep o (d:=stage o n) x y n (Nat.le_succ_of_le hx)
    (Nat.le_succ_of_le hy) ?_).trans ?_
  · intro a b ha hb
    exact stable o _ n (Nat.max_le.mpr ⟨ha,hb⟩) a b
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · exact (stable o n (n+1) (Nat.le_succ _) x y hx hy).symm

def Valid : Tree Q X → Prop
  | node s p k =>
    (∀ i, Valid (k i)) ∧
    (∀ i, Q.ar s i = 0) ∧
    Q.test s (matrix o p) (induce (body (cmp o)).fragment k) = true ∧
    ∀ i, cmp o (k i) (node s p k) = .lt

def validTest : (x : Tree Q X) → Decidable (Valid o x)
  | node s p k => by
    letI := allTests (Q.ids s) (fun i => Valid o (k i))
      (fun i => validTest (k i))
    letI := allTests (Q.ids s) (fun i => Q.ar s i = 0)
      (fun _ => inferInstance)
    letI := allTests (Q.ids s) (fun i => cmp o (k i) (node s p k) = .lt)
      (fun _ => inferInstance)
    rw [Valid]
    infer_instance

#print axioms validTest

abbrev Admitted (Q : Rules S Cell) (o : Order X) :=
  {x : Tree Q X // Valid o x}

abbrev order : Admitted Q o → Admitted Q o → Ordering :=
  Presentation.sub (cmp o) (Valid o)

abbrev Root (Q : Rules S Cell) (o : Order X) :=
  Raw Q o (body (order (Q:=Q) o)).fragment

def raw : Admitted Q o → Root Q o
  | ⟨node s p k,h⟩ =>
    let a := (Valid.eq_1 o s p k).mp h
    ⟨s,p,fun i => ⟨k i,a.1 i⟩,funext fun i => (a.2.1 i).symm,by
      rw [← (Presentation.inclusion (cmp o) (Valid (Q:=Q) o)).induce_eq]
      exact a.2.2.1⟩

def tree (z : Root Q o) : Tree Q X :=
  node z.tag z.pts (fun i => (z.ids i).val)

theorem treeRaw (x : Admitted Q o) : tree o (raw o x) = x.val := by
  rcases x with ⟨⟨s,p,k⟩,h⟩
  rfl

theorem rawCmp (x y : Admitted Q o) :
    rawSign (raw o x) (raw o y) = order o x y := by
  rw [← renameSign (o:=o) (p:=o) ⟨id,fun _ _ => rfl⟩
    (Presentation.inclusion (cmp o) (Valid (Q:=Q) o))]
  rcases x with ⟨⟨s,p,k⟩,h⟩
  rcases y with ⟨⟨t,q,l⟩,g⟩
  exact equation o (node s p k) (node t q l)

def head (x : Admitted Q o) :=
  normalize (raw o x)

theorem expandHead (x : Admitted Q o) : expand (head o x) = raw o x := by
  exact expand_normalize _

theorem over (x : Admitted Q o) (B : Admitted Q o → Prop) :
    (∀ i, B ((head o x).v i)) ↔ ∀ i, B ((raw o x).ids i) := by
  rw [← guards,expandHead]

def presentation : Presentation Q o (order (Q:=Q) o) where
  head := head o
  inj := by
    intro x y h
    apply Subtype.ext
    rw [← treeRaw o x,← treeRaw o y,← expandHead,← expandHead,h]
  cmp x y := by
    rw [expandSign,expandHead,expandHead,rawCmp]
  depth x := depth x.val
  smaller x := by
    apply (over o x (fun y => depth y.val < depth x.val)).mpr
    rcases x with ⟨⟨s,p,k⟩,h⟩
    exact smaller s p k

theorem guard : (presentation (Q:=Q) o).Guard := by
  intro x
  apply (over o x (fun y => order o y x = .lt)).mpr
  rcases x with ⟨⟨s,p,k⟩,h⟩
  exact ((Valid.eq_1 o s p k).mp h).2.2.2

theorem collapse (l : Presentation.Laws Q o)
    (d : Presentation.Preserves Q) (w : WF o.sign) :
    Linear (order (Q:=Q) o) ∧ WF (order (Q:=Q) o) := by
  have a := (presentation o).linear l
  exact ⟨a,(presentation o).wellFounded a (guard o) d w⟩

#print axioms equation
#print axioms presentation
#print axioms guard
#print axioms collapse

-- A raw candidate already supplies admitted components.
-- Compare each opened body directly with the candidate.
def Guard (z : Root Q o) :=
  ∀ i, cmp o (z.ids i).val (tree o z) = .lt

theorem admission (z : Root Q o) : Valid o (tree o z) ↔ Guard o z := by
  rw [tree,Valid]
  refine ⟨fun h => h.2.2.2,fun h =>
    ⟨fun i => (z.ids i).property,fun i => (congrFun z.arity i).symm,?_,h⟩⟩
  have e := (Presentation.inclusion (cmp o) (Valid (Q:=Q) o)).induce_eq z.ids
  have a := z.accepts
  rw [← e] at a
  exact a

def admit (z : Root Q o) (g : Guard o z) : Admitted Q o :=
  ⟨tree o z,(admission o z).mpr g⟩

theorem rawAdmit (z : Root Q o) (g : Guard o z) : raw o (admit o z g) = z := rfl

theorem exactImage (z : Root Q o) :
    (∃ x, raw o x = z) ↔ Guard o z := by
  constructor
  · rintro ⟨x,rfl⟩
    apply (admission o _).mp
    rw [treeRaw]
    exact x.property
  · exact fun g => ⟨admit o z g,rawAdmit o z g⟩

theorem exactHeads (z : App Q o (body (order (Q:=Q) o)).fragment) :
    (∃ x, head o x = z) ↔ Guard o (expand z) := by
  rw [← exactImage]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(expandHead o x).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨x,injective ((expandHead o x).trans h)⟩

#print axioms admission
#print axioms exactHeads

theorem candidateSign (x : Admitted Q o)
    (z : App Q o (body (order (Q:=Q) o)).fragment) :
    sign (head o x) z = cmp o x.val (tree o (expand z)) := by
  rw [expandSign,expandHead,← renameSign (o:=o) (p:=o) ⟨id,fun _ _ => rfl⟩
    (Presentation.inclusion (cmp o) (Valid (Q:=Q) o))]
  rcases x with ⟨⟨s,p,k⟩,h⟩
  exact equation o (node s p k) (tree o (expand z))

-- Test against the retained application, even before
-- it has itself been admitted.
theorem normalizedAdmission (z : App Q o (body (order (Q:=Q) o)).fragment) :
    (∃ x, head o x = z) ↔ ∀ i, sign (head o (z.v i)) z = .lt := by
  rw [exactHeads,← guards z (fun u => sign (head o u) z = .lt)]
  simp only [Guard,candidateSign]

#print axioms normalizedAdmission

-- Check both branches of tree equality and admission
-- of the first two trees in the successor example.
private def zero : Tree Successor.rules Empty :=
  node false Empty.elim Empty.elim

private def one : Tree Successor.rules Empty :=
  node true Empty.elim (fun _ => zero)

#guard decide (one = one)
#guard decide (one ≠ zero)
#guard cmp BM4Four.emptyOrder zero one == .lt
#guard @decide _ (validTest BM4Four.emptyOrder zero)
#guard @decide _ (validTest BM4Four.emptyOrder one)

end PtyxTwo.Nullary.Syntax
