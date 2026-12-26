import AppliedPointWindows
import PtyxGenerators

/- Codex and Anton Setzer. OpenAI grant-supported work.
   The order laws for bounded-arity complete comparisons
   can be tested over one finite order. -/
namespace BM4Applied.ArityLocalLaws
open ForestPlaced (count compareRank)
open PointWindows (countLt orderLaw natPoints)
open OrderedPlaces (Order)
open PtyxTwo (Generator Linear)

def points (n : Nat) : Order (Fin n) where
  sign a b := natPoints.sign a.val b.val
  eq a b := (natPoints.eq a.val b.val).trans ⟨Fin.ext, congrArg Fin.val⟩
  rev a b := natPoints.rev a.val b.val
  trans a b c := natPoints.trans a.val b.val c.val

variable {E X : Type} {G : Generator E} {n : Nat}
variable (o : Order X)

def rank (xs : List X) (bound : xs.length ≤ n) (x : {x // x ∈ xs}) : Fin n :=
  ⟨count o.sign x.val xs, Nat.lt_of_lt_of_le
    (countLt o.sign x.property (by rw [o.self]; decide)) bound⟩

theorem keepsRank (xs : List X) (bound : xs.length ≤ n) (x y : {x // x ∈ xs}) :
    (points n).sign (rank o xs bound x) (rank o xs bound y) = o.sign x.val y.val :=
  (compareRank (orderLaw o xs) x.property y.property).symm

def occurrences (a : PtyxTwo.Term G o) : List X := List.ofFn a.u

theorem occurs (a : PtyxTwo.Term G o) (i : Fin (G.ar a.name)) : a.u i ∈ occurrences o a :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

def supported (xs : List X) (a : PtyxTwo.Term G o) : Prop :=
  ∀ i, a.u i ∈ xs

def move (xs : List X) (bound : xs.length ≤ n) (a : PtyxTwo.Term G o)
    (h : supported o xs a) : PtyxTwo.Term G (points n) where
  name := a.name
  u i := rank o xs bound ⟨a.u i,h i⟩
  inc i j lt := (keepsRank o xs bound ⟨_,h i⟩ ⟨_,h j⟩).trans (a.inc i j lt)

theorem keepsTable (xs : List X) (bound : xs.length ≤ n) (a b : PtyxTwo.Term G o)
    (ha : supported o xs a) (hb : supported o xs b) :
    NormalizedCross.matrix (points n).sign
      (move o xs bound a ha).u (move o xs bound b hb).u =
      NormalizedCross.matrix o.sign a.u b.u := by
  funext i j
  cases i <;> cases j <;> exact keepsRank o xs bound _ _

theorem keepsComparison (xs : List X) (bound : xs.length ≤ n) (a b : PtyxTwo.Term G o)
    (ha : supported o xs a) (hb : supported o xs b) :
    G.eval (points n) (move o xs bound a ha) (move o xs bound b hb) = G.eval o a b := by
  unfold Generator.eval
  apply congrArg (G.cmp a.name b.name)
  apply Subtype.ext
  exact congrArg NormalizedCross.restrict (keepsTable o xs bound a b ha hb)

theorem reflectsEquality (xs : List X) (bound : xs.length ≤ n) (a b : PtyxTwo.Term G o)
    (ha : supported o xs a) (hb : supported o xs b)
    (e : move o xs bound a ha = move o xs bound b hb) : a = b := by
  have names : a.name = b.name := congrArg (fun x : PtyxTwo.Term G (points n) => x.name) e
  cases a with
  | mk s a incA =>
    cases b with
    | mk t b incB =>
      change s = t at names
      subst t
      have rankEq : (move o xs bound ⟨s,a,incA⟩ ha).u =
          (move o xs bound ⟨s,b,incB⟩ hb).u :=
        eq_of_heq (PtyxTwo.Term.mk.inj e).2
      have u : a = b := by
        funext i
        have sign := keepsRank o xs bound ⟨a i,ha i⟩ ⟨b i,hb i⟩
        have coord := congrFun rankEq i
        change rank o xs bound ⟨a i,ha i⟩ = rank o xs bound ⟨b i,hb i⟩ at coord
        rw [coord, (points n).self] at sign
        exact (o.eq ..).mp sign.symm
      subst b
      rfl

variable (G)

theorem lawfulOfFinite {k : Nat} (h : ∀ e, G.ar e ≤ k)
    (l : Linear (G.eval (points (3*k)))) : G.Lawful := by
  intro X o
  have forPair (a b : PtyxTwo.Term G o) :
      ∃ u v : PtyxTwo.Term G (points (3*k)),
        G.eval (points (3*k)) u v = G.eval o a b ∧
        G.eval (points (3*k)) v u = G.eval o b a ∧ (u = v ↔ a = b) := by
    let xs := occurrences o a ++ occurrences o b
    have bound : xs.length ≤ 3*k := by
      simp [xs,occurrences]
      have ha := h a.name
      have hb := h b.name
      omega
    have ha : supported o xs a := fun i => List.mem_append_left _ (occurs o a i)
    have hb : supported o xs b := fun i => List.mem_append_right _ (occurs o b i)
    refine ⟨move o xs bound a ha,move o xs bound b hb,
      keepsComparison o xs bound a b ha hb,keepsComparison o xs bound b a hb ha,?_⟩
    exact ⟨reflectsEquality o xs bound a b ha hb, by rintro rfl; rfl⟩
  constructor
  · intro a b
    obtain ⟨u,v,e,_,eq⟩ := forPair a b
    rw [← e]
    exact (l.eq u v).trans eq
  · intro a b
    obtain ⟨u,v,p,q,_⟩ := forPair a b
    rw [← p, ← q]
    exact l.rev u v
  · intro a b c ab bc
    let xs := occurrences o a ++ occurrences o b ++ occurrences o c
    have bound : xs.length ≤ 3*k := by
      simp [xs,occurrences]
      have ha := h a.name
      have hb := h b.name
      have hc := h c.name
      omega
    have ha : supported o xs a := fun i =>
      List.mem_append_left _ (List.mem_append_left _ (occurs o a i))
    have hb : supported o xs b := fun i =>
      List.mem_append_left _ (List.mem_append_right _ (occurs o b i))
    have hc : supported o xs c := fun i => List.mem_append_right _ (occurs o c i)
    rw [← keepsComparison o xs bound a c ha hc]
    exact l.trans _ _ _
      ((keepsComparison o xs bound a b ha hb).trans ab)
      ((keepsComparison o xs bound b c hb hc).trans bc)

theorem lawfulIffFinite {k : Nat} (h : ∀ e, G.ar e ≤ k) :
    G.Lawful ↔ Linear (G.eval (points (3*k))) :=
  ⟨fun l => l _ _, lawfulOfFinite G h⟩

def testTerm (x y : PtyxTwo.Term G (points n)) [DecidableEq E] : Bool :=
  if h : x.name = y.name then
    decide (∀ i, x.u i = y.u (Fin.cast (congrArg G.ar h) i))
  else false

theorem testTermIff [DecidableEq E] (x y : PtyxTwo.Term G (points n)) :
    testTerm G x y = true ↔ x = y := by
  cases x with
  | mk e u h =>
    cases y with
    | mk f v k =>
      unfold testTerm
      by_cases ef : e = f
      · subst f
        simp only [dite_true,decide_eq_true_eq]
        change (∀ i, u i = v i) ↔ _
        constructor
        · intro ev
          have eq := funext ev
          subst v
          rfl
        · intro hv
          exact congrFun (eq_of_heq (PtyxTwo.Term.mk.inj hv).2)
      · simp only [dite_eq_right ef,Bool.false_eq_true,false_iff]
        intro eq
        exact ef (PtyxTwo.Term.mk.inj eq).1

private instance {m : Nat} (u : Fin m → Fin n) :
    Decidable (NormalizedCross.increasing (points n).sign u) := by
  unfold NormalizedCross.increasing
  infer_instance

def enumerate (names : List E) (n : Nat) : List (PtyxTwo.Term G (points n)) :=
  names.flatMap fun e => (PointWindows.maps (G.ar e) n).filterMap fun u =>
    if h : NormalizedCross.increasing (points n).sign u then some ⟨e,u,h⟩ else none

theorem enumerateComplete {names : List E} (cover : ∀ e, e ∈ names)
    (a : PtyxTwo.Term G (points n)) : a ∈ enumerate G names n := by
  apply List.mem_flatMap.mpr
  refine ⟨a.name,cover a.name,List.mem_filterMap.mpr ⟨a.u,PointWindows.mapsComplete _,?_⟩⟩
  rw [dite_eq_left a.inc]

def checkFinite [DecidableEq E] (names : List E) (n : Nat) : Bool :=
  let ts := enumerate G names n
  let sign := G.eval (points n)
  ts.all fun a => ts.all fun b =>
    ((sign a b == .eq) == testTerm G a b) &&
    (sign b a == (sign a b).swap) &&
    ts.all fun c => decide (sign a b = .lt → sign b c = .lt → sign a c = .lt)

theorem checkFiniteIff [DecidableEq E] {names : List E} (cover : ∀ e, e ∈ names) :
    checkFinite G names n = true ↔ Linear (G.eval (points n)) := by
  simp only [checkFinite,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro check
    have pair x y := check x (enumerateComplete G cover x) y (enumerateComplete G cover y)
    constructor
    · intro x y
      exact (beq_iff_eq.symm.trans
        ((iff_of_eq (congrArg (· = true) (pair x y).1.1)).trans (testTermIff G x y)))
    · intro x y
      exact (pair x y).1.2
    · intro x y z
      exact (pair x y).2 z (enumerateComplete G cover z)
  · intro law x _ y _
    refine ⟨⟨?_, law.rev x y⟩,fun z _ => law.trans x y z⟩
    apply Bool.eq_iff_iff.mpr
    exact (beq_iff_eq.trans (law.eq x y)).trans (testTermIff G x y).symm

theorem lawfulIffCheck [DecidableEq E] {names : List E} (cover : ∀ e, e ∈ names)
    {k : Nat} (bound : ∀ e, G.ar e ≤ k) :
    checkFinite G names (3*k) = true ↔ G.Lawful :=
  (checkFiniteIff G cover).trans (lawfulIffFinite G bound).symm

#print axioms keepsTable
#print axioms lawfulIffFinite
#print axioms lawfulIffCheck
end BM4Applied.ArityLocalLaws
