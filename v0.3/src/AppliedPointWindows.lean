import ForestMixed
import AppliedWindow
/- Codex and Anton Setzer. OpenAI grant-supported work.
   Rank actual point diagrams inside a fixed finite point order. -/
namespace BM4Applied.PointWindows
open ForestPlaced ForestMixed

theorem countLe {A : Type} (r : A → A → Ordering) (x : A) (s : List A) :
    count r x s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons y s ih =>
    rw [count,List.length_cons]
    split <;> omega

theorem countLt {A : Type} (r : A → A → Ordering) {x : A}
    {s : List A} (h : x ∈ s) (d : r x x ≠ .lt) :
    count r x s < s.length := by
  induction s with
  | nil => cases h
  | cons y s ih =>
    rcases List.mem_cons.mp h with rfl|m
    · have b := countLe r x s
      rw [count,ite_eq_right d,List.length_cons]
      omega
    · have b := ih m
      rw [count,List.length_cons]
      split <;> omega

theorem orderLaw {A : Type} (o : OrderedPlaces.Order A) (s : List A) : Laws o.sign s :=
  { irr := by intro a _ h; rw [o.self] at h; cases h
    flip := by intro a _ b _ h; rw [o.rev a b,h]; rfl
    same := by intro a _ b _ h c _; rw [(o.eq _ _).mp h]
    trans := by intro a _ b _ c _; exact o.trans a b c }

def diagram {n m K : Nat} (u : Fin n → Fin K) (v : Fin m → Fin K) :
    OrderedPlaces.Matrix (Fin n ⊕ Fin m) :=
  fun i j => cmp ((Sum.elim u v i).val) ((Sum.elim u v j).val)

def Realizes {n m K : Nat} (M : OrderedPlaces.Matrix (Fin n ⊕ Fin m)) : Prop :=
  ∃ (u : Fin n → Fin K) (v : Fin m → Fin K),
    Function.Injective u ∧ Function.Injective v ∧ M = diagram u v

def natPoints : OrderedPlaces.Order Nat where
  sign := cmp
  eq a b := ⟨cmpEq,fun e => by subst b; simp [cmp]⟩
  rev a b := by
    apply turn
    simpa only [show cmp a a = .eq from by simp [cmp]] using numbers a b a
  trans a b c p q := by
    have aux (x y : Nat) (e : cmp x y = .lt) : x < y := by
      unfold cmp at e
      split at e
      · assumption
      · split at e <;> cases e
    have h := Nat.lt_trans (aux a b p) (aux b c q)
    simp [cmp,h]

theorem ranks {n m K : Nat} {M : OrderedPlaces.Matrix (Fin n ⊕ Fin m)}
    (h : Realizes (K:=K) M) : Realizes (K:=n+m) M := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  let s := List.ofFn (fun i => (u i).val) ++ List.ofFn (fun i => (v i).val)
  let e := Sum.elim u v
  have len : s.length = n+m := by simp [s]
  have mem (i : Fin n ⊕ Fin m) : (e i).val ∈ s := by
    cases i <;> simp [s,e,List.mem_ofFn]
  let k (i : Fin n ⊕ Fin m) : Fin (n+m) :=
    ⟨count cmp (e i).val s,len ▸ countLt cmp (mem i) (by simp [cmp])⟩
  have sign (i j : Fin n ⊕ Fin m) : cmp (k i).val (k j).val = cmp (e i).val (e j).val :=
    (compareRank (orderLaw natPoints s) (mem i) (mem j)).symm
  have unique (i j) (z : k i = k j) : e i = e j := by
    apply Fin.ext
    apply cmpEq
    rw [← sign,z]
    simp [cmp]
  exact ⟨k ∘ Sum.inl,k ∘ Sum.inr,
    fun _ _ z => hu (unique _ _ z),fun _ _ z => hv (unique _ _ z),
    funext fun i => funext fun j => by cases i <;> cases j <;> exact (sign _ _).symm⟩

theorem enlarge {n m K L : Nat} {M : OrderedPlaces.Matrix (Fin n ⊕ Fin m)}
    (a : K ≤ L) (h : Realizes (K:=K) M) : Realizes (K:=L) M := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨Fin.castLE a ∘ u,Fin.castLE a ∘ v,
    fun i j e => hu (Fin.ext (congrArg (fun z : Fin L => z.val) e)),
    fun i j e => hv (Fin.ext (congrArg (fun z : Fin L => z.val) e)),
    funext fun i => funext fun j => by cases i <;> cases j <;> rfl⟩

theorem sameWindow {n m K L : Nat} {M : OrderedPlaces.Matrix (Fin n ⊕ Fin m)}
    (a : n+m ≤ K) (b : n+m ≤ L) : Realizes (K:=K) M ↔ Realizes (K:=L) M :=
  ⟨fun h => enlarge b (ranks h),fun h => enlarge a (ranks h)⟩


def maps : (n K : Nat) → List (Fin n → Fin K)
  | 0, _ => [Fin.elim0]
  | n+1,K => (List.finRange K).flatMap fun a => (maps n K).map (Fin.cases a)

theorem mapsComplete {n K : Nat} (f : Fin n → Fin K) : f ∈ maps n K := by
  induction n with
  | zero =>
    refine List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have e : Fin.cases (f 0) (fun i => f i.succ) = f := by
      funext i
      cases i using Fin.cases <;> rfl
    exact List.mem_flatMap.mpr ⟨f 0,List.mem_finRange _,
      List.mem_map.mpr ⟨_,ih _,e⟩⟩

def indices (n m : Nat) : List (Fin n ⊕ Fin m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

theorem indicesComplete {n m : Nat} (i : Fin n ⊕ Fin m) : i ∈ indices n m := by
  cases i <;> simp [indices]

def injectiveTest {n K : Nat} (f : Fin n → Fin K) : Bool :=
  decide (∀ i j : Fin n, f i = f j → i = j)

theorem injectiveTestIff {n K : Nat} (f : Fin n → Fin K) :
    injectiveTest f = true ↔ Function.Injective f := decide_eq_true_iff

def matrixTest {n m : Nat} (A B : OrderedPlaces.Matrix (Fin n ⊕ Fin m)) : Bool :=
  (indices n m).all fun i => (indices n m).all fun j => A i j == B i j

theorem matrixTestIff {n m : Nat} (A B : OrderedPlaces.Matrix (Fin n ⊕ Fin m)) :
    matrixTest A B = true ↔ A = B := by
  simp only [matrixTest,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h => funext (fun i => funext (fun j => h i (indicesComplete i) j (indicesComplete j))),
    fun h i _ j _ => congrFun (congrFun h i) j⟩

def test {n m : Nat} (K : Nat) (M : OrderedPlaces.Matrix (Fin n ⊕ Fin m)) : Bool :=
  (maps n K).any fun u => (maps m K).any fun v =>
    injectiveTest u && injectiveTest v && matrixTest M (diagram u v)

theorem testIff {n m K : Nat} (M : OrderedPlaces.Matrix (Fin n ⊕ Fin m)) :
    test K M = true ↔ Realizes (K:=K) M := by
  simp only [test,List.any_eq_true,Bool.and_eq_true,injectiveTestIff,matrixTestIff,Realizes]
  constructor
  · rintro ⟨u,_,v,_,⟨a,b⟩,c⟩
    exact ⟨u,v,a,b,c⟩
  · rintro ⟨u,v,a,b,c⟩
    exact ⟨u,mapsComplete u,v,mapsComplete v,⟨a,b⟩,c⟩

theorem sameTest {n m K L : Nat} (M : OrderedPlaces.Matrix (Fin n ⊕ Fin m))
    (a : n+m ≤ K) (b : n+m ≤ L) : test K M = test L M := by
  rw [Bool.eq_iff_iff,testIff,testIff]
  exact sameWindow a b


open BM4Lower BM4Kinds

def binaryKind : Kind := .mk 1 [.mk 0 [],.mk 0 []]

instance kindEq : DecidableEq Kind := fun a b =>
  decidable_of_iff (kindCode a = kindCode b) kindInj.eq_iff

def bottom (i : Fin 2) : Bottom (raised binaryKind) :=
  let a : Slot binaryKind := ⟨i.val,i.isLt⟩
  ⟨moveSlot binaryKind a, (level binaryKind a).trans
    ((by decide : ∀ j : Fin 2, (child binaryKind ⟨j.val,j.isLt⟩).level + 1 = 1) i)⟩

def oneMatrix (q : Probe 0 binaryKind) : OrderedPlaces.Matrix (Fin 2 ⊕ Fin 0) :=
  fun i j => q (bottom (Sum.elim id Fin.elim0 i)) (bottom (Sum.elim id Fin.elim0 j))

def twoMatrix (q : JointProbe 0 binaryKind binaryKind) : OrderedPlaces.Matrix (Fin 2 ⊕ Fin 2) :=
  fun i j => q (Sum.map bottom bottom i) (Sum.map bottom bottom j)

def castJoint {k l : Kind} (h : k = binaryKind) (e : l = binaryKind)
    (q : JointProbe 0 k l) : JointProbe 0 binaryKind binaryKind := by
  subst k
  subst l
  exact q

def window (K : Nat) : Window 0 where
  one k q := if h : k = binaryKind then test K (oneMatrix (h ▸ q)) else false
  two k l q := if h : k = binaryKind then if e : l = binaryKind then
      test K (twoMatrix (castJoint h e q)) else false else false

theorem stableWindow {K L : Nat} (k : 4 ≤ K) (l : 4 ≤ L) : window K = window L := by
  have one : (window K).one = (window L).one := by
    funext a q
    by_cases e : a = binaryKind
    · subst a
      exact sameTest (oneMatrix q) (by omega) (by omega)
    · simp only [window,dite_eq_right e]
  have two : (window K).two = (window L).two := by
    funext a b q
    by_cases e : a = binaryKind
    · subst a
      by_cases d : b = binaryKind
      · subst b
        exact sameTest (twoMatrix q) k l
      · simp only [window,dite_eq_right d]
    · simp only [window,dite_eq_right e]
  cases W₁ : window K
  cases W₂ : window L
  rw [W₁,W₂] at one two
  cases one
  cases two
  rfl

theorem activeDiagonal {n m K : Nat} {M : OrderedPlaces.Matrix (Fin n ⊕ Fin m)}
    (h : test K M = true) (j : Fin n ⊕ Fin m) : M j j = .eq := by
  obtain ⟨u,v,_,_,rfl⟩ := (testIff M).mp h
  simp [diagram,cmp]

def row (extra : Bool) : Presentation 0 (Fin 1) where
  kind _ := binaryKind
  same _ _ := true
  test _ q := (q (bottom 0) (bottom 1) == .lt) ||
    (extra && q (bottom 0) (bottom 0) == .gt)
  compare _ _ q := q (.inl (bottom 0)) (.inr (bottom 0))

theorem rowsAgree (K : Nat) : Agree (window K) (row true) (row false) := by
  refine ⟨rfl,rfl,?_,fun _ _ _ _ => rfl⟩
  intro x q h
  have e : q (bottom 0) (bottom 0) = .eq :=
    activeDiagonal (K:=K) (M:=oneMatrix q) h (.inl 0)
  change ((q (bottom 0) (bottom 1) == .lt) || (true && q (bottom 0) (bottom 0) == .gt)) =
    ((q (bottom 0) (bottom 1) == .lt) || (false && q (bottom 0) (bottom 0) == .gt))
  rw [e]
  rfl

theorem rowsDifferent : row true ≠ row false := by
  intro e
  have h : (row true).test = (row false).test := by injection e
  have z := congrFun (congrFun h 0) (fun _ _ => .gt)
  cases z

def twoSizes : Sizes 1 := Fin.cases 0 (fun _ => 1)

def twoTuple (extra : Bool) : Tuple twoSizes :=
  Fin.cases (motive:=fun i : Fin 2 => Component i.val (Fin (twoSizes i)))
    (fun i => Fin.elim0 i)
    (fun j => by
      have h : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      exact row extra)

def windows (K : Nat) : Windows
  | 0 => window K
  | _+1 => ⟨fun _ _ => false,fun _ _ _ => false⟩

theorem paddedValid (K : Nat) :
    Valid (F:=encode (padded (windows K) (twoTuple true)))
      (H:=encode (padded (windows K) (twoTuple false))) (fun _ => id) := by
  apply (paddedFit _ _ _ _).mpr
  refine ⟨fun _ => Function.injective_id,?_⟩
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    have e : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change Agree (window K) (row false) (row true)
    exact (agreeIff ..).mp ((agreeIff ..).mpr (rowsAgree K)).symm

theorem rawInvalid :
    ¬ Valid (F:=encode (twoTuple true)) (H:=encode (twoTuple false)) (fun _ => id) := by
  intro h
  have e := congrFun ((exactPlacement _ _ _).mp h).2 (1 : Fin 2)
  exact rowsDifferent e.symm


def paddedPlacement (K : Nat) :
    Place (encode (padded (windows K) (twoTuple true)))
      (encode (padded (windows K) (twoTuple false))) :=
  pack (fun _ => id) (paddedValid K)

def orderedProbe (reverse : Bool) : Probe 0 binaryKind :=
  fun i j => cmp (if reverse then 1-i.val.val else i.val.val)
                 (if reverse then 1-j.val.val else j.val.val)

theorem reversedStillActive :
    (window 4).one binaryKind (orderedProbe true) = true ∧
      (row false).test 0 (orderedProbe true) = false := by decide

theorem ascendingActive :
    (window 4).one binaryKind (orderedProbe false) = true ∧
      (row false).test 0 (orderedProbe false) = true := by decide

def overlapping : JointProbe 0 binaryKind binaryKind :=
  let p := Sum.elim (fun i => i.val.val) (fun j => j.val.val + 1)
  fun a b => cmp (p a) (p b)

theorem overlapActive :
    (window 4).two binaryKind binaryKind overlapping = true := by decide


def acceptReverse : Presentation 0 (Fin 1) :=
  {row false with test := fun _ _ => true}

theorem rejectedCheckRequired :
    complete (window 4) (row false) ≠ complete (window 4) acceptReverse := by
  intro h
  obtain ⟨e,_,checks,_⟩ := (agreeIff ..).mp h
  have eq : e = rfl := Subsingleton.elim _ _
  rw [eq] at checks
  have c := checks 0 (orderedProbe true) reversedStillActive.1
  change (row false).test 0 (orderedProbe true) = true at c
  rw [reversedStillActive.2] at c
  cases c

#print axioms rejectedCheckRequired
#print axioms paddedPlacement
#print axioms overlapActive
#print axioms reversedStillActive
#print axioms rawInvalid
#print axioms paddedValid
#print axioms stableWindow
#print axioms sameTest
#print axioms sameWindow
end BM4Applied.PointWindows
