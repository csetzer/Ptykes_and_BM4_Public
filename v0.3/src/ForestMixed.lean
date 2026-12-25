import ForestPaths
/- Codex and Anton Setzer. OpenAI grant-supported work.
   Joint comparison in the two openings. A cyclic triple of
   signs either consists of equalities or contains both strict
   signs. This formulation composes under first difference. -/
namespace ForestMixed
open ForestPlaced ForestPaths
variable {E : Type} {ar : E → Nat}

def Tri (a b c : Ordering) : Prop :=
  (a = .eq ∧ b = .eq ∧ c = .eq) ∨
  ((a = .lt ∨ b = .lt ∨ c = .lt) ∧ (a = .gt ∨ b = .gt ∨ c = .gt))

theorem numbers (x y z : Nat) : Tri (cmp x y) (cmp y z) (cmp z x) := by
  simp only [Tri,cmp]
  repeat' split
  all_goals simp <;> omega

theorem refineTri {a b c : Ordering} (t : Tri a b c)
    (d e f : Ordering) (h : a = .eq → b = .eq → c = .eq → Tri d e f) :
    Tri (first a d) (first b e) (first c f) := by
  rcases t with ⟨rfl,rfl,rfl⟩|⟨l,g⟩
  · exact h rfl rfl rfl
  right
  constructor
  · rcases l with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rcases g with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem diag {a} (h : Tri a a a) : a = .eq := by
  cases a <;> simp [Tri] at *

theorem turn {a b} (h : Tri a b .eq) : b = a.swap := by
  cases a <;> cases b <;> simp [Tri] at *

theorem laws {A : Type} {r : A → A → Ordering} {zs : List A}
    (h : ∀ x ∈ zs, ∀ y ∈ zs, ∀ z ∈ zs, Tri (r x y) (r y z) (r z x)) :
    Laws r zs := by
  have eq (x) (hx : x ∈ zs) := diag (h x hx x hx x hx)
  have sw (x) (hx : x ∈ zs) (y) (hy : y ∈ zs) : r y x = (r x y).swap := by
    apply turn
    rw [← eq x hx]
    exact h x hx y hy x hx
  constructor
  · intro x hx; simp [eq x hx]
  · intro x hx y hy g; rw [sw x hx y hy,g]; rfl
  · intro x hx y hy e a ha
    have t := h a ha x hx y hy
    rw [e,sw a ha y hy] at t
    cases h1 : r a x <;> cases h2 : r a y <;> simp [h1,h2,Tri] at t ⊢
  · intro x hx y hy z hz a b
    have t := h x hx y hy z hz
    rw [a,b,sw x hx z hz] at t
    cases g : r x z <;> simp [g,Tri] at t ⊢

def pair (D : Table ar) (e f : E)
    (x : Fin (ar e) → Nat) (y : Fin (ar f) → Nat) :=
  D e f (fun i j => cmp (x i) (y j))

/-- A consequence of linearity of D on finite orders.
    There is no assumption on mixed signs of the openings. -/
def Legal (D : Table ar) : Prop :=
  ∀ e f g x y z, Increasing x → Increasing y → Increasing z →
    Tri (pair D e f x y) (pair D f g y z) (pair D g e z x)

def app (D : Table ar) (e f : E)
    (x : Fin (ar e) → Body ar) (y : Fin (ar f) → Body ar) :=
  D e f (fun i j => literal D (x i) (y j))

theorem transfer {D : Table ar} {e f g : E}
    {x : Fin (ar e) → Body ar} {y : Fin (ar f) → Body ar}
    {z : Fin (ar g) → Body ar} (legal : Legal D)
    (a : Inc (literal D) x) (b : Inc (literal D) y) (c : Inc (literal D) z)
    (zs : List (Body ar)) (law : Laws (literal D) zs)
    (hx : ∀ i, x i ∈ zs) (hy : ∀ i, y i ∈ zs) (hz : ∀ i, z i ∈ zs) :
    Tri (app D e f x y) (app D f g y z) (app D g e z x) := by
  let k := fun t => count (literal D) t zs
  have ranks {n m} (u : Fin n → Body ar) (v : Fin m → Body ar)
      (hu : ∀ i, u i ∈ zs) (hv : ∀ i, v i ∈ zs) :
      (fun i j => literal D (u i) (v j)) =
      (fun i j => cmp (k (u i)) (k (v j))) :=
    funext fun i => funext fun j => compareRank law (hu i) (hv j)
  unfold app
  rw [ranks x y hx hy, ranks y z hy hz, ranks z x hz hx]
  exact legal e f g (fun i => k (x i)) (fun i => k (y i)) (fun i => k (z i))
    (fun i j h => countLT law (hx i) (hx j) (a i j h))
    (fun i j h => countLT law (hy i) (hy j) (b i j h))
    (fun i j h => countLT law (hz i) (hz j) (c i j h))

def key : Body ar → Nat
  | .nil => 0
  | .fixed _ | .hole _ => 1
  | .call b .. => 2*b + 2
  | .node b .. => 2*b + 3

def rest (D : Table ar) : Body ar → Body ar → Ordering
  | .fixed i, .fixed j | .fixed i, .hole j
  | .hole i, .fixed j | .hole i, .hole j => cmp i j
  | .call _ e xs, .call _ f ys => app D e f xs ys
  | .node _ a x u, .node _ b y v =>
    first (cmp a b) (first (literal D x y) (literal D u v))
  | _, _ => .eq

theorem splitKey (D : Table ar) (x y : Body ar) :
    literal D x y = first (cmp (key x) (key y)) (rest D x y) := by
  cases x <;> cases y <;> try rfl
  all_goals
    simp only [key,literal,readPair,rest,app]
    simp only [cmp]
    repeat' split
    all_goals first | rfl | omega

def Good (D : Table ar) : Nat → Body ar → Prop
  | 0, _ => False
  | n+1, .node _ _ x y => Good D n x ∧ Good D n y
  | n+1, .call _ _ xs => Inc (literal D) xs ∧ ∀ i, Good D n (xs i)
  | _+1, _ => True

theorem cmpEq {i j} (h : cmp i j = .eq) : i = j := by
  unfold cmp at h
  split at h
  · contradiction
  split at h
  · contradiction
  omega

theorem common {D : Table ar} (legal : Legal D) (n : Nat)
    (x y z : Body ar) (a : Good D n x) (b : Good D n y) (c : Good D n z) :
    Tri (literal D x y) (literal D y z) (literal D z x) := by
  induction n generalizing x y z with
  | zero => exact False.elim a
  | succ n ih =>
    rw [splitKey,splitKey D y z,splitKey D z x]
    apply refineTri (numbers ..)
    intro xy yz zx
    have h := cmpEq xy
    have k := cmpEq yz
    clear xy yz zx
    cases x <;> cases y <;> cases z <;>
      simp only [key] at h k <;> try (exfalso; omega)
    all_goals try (simp only [rest]; exact numbers ..)
    case nil.nil.nil => exact Or.inl ⟨rfl,rfl,rfl⟩
    case node.node.node =>
      simp only [Good] at a b c
      simp only [rest]
      apply refineTri (numbers ..)
      intro _ _ _
      apply refineTri (ih _ _ _ a.1 b.1 c.1)
      exact fun _ _ _ => ih _ _ _ a.2 b.2 c.2
    case call.call.call =>
      rename_i l e xs m f ys o g zs
      simp only [Good] at a b c
      let ws := List.ofFn xs ++ List.ofFn ys ++ List.ofFn zs
      have down : ∀ v ∈ ws, Good D n v := by
        intro v hv
        simp only [ws,List.mem_append,List.mem_ofFn] at hv
        rcases hv with ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
        · exact a.2 i
        · exact b.2 i
        · exact c.2 i
      exact transfer legal a.1 b.1 c.1 ws
        (laws (fun x hx y hy z hz => ih x y z (down x hx) (down y hy) (down z hz)))
        (fun i => by simp [ws,List.mem_ofFn])
        (fun i => by simp [ws,List.mem_ofFn])
        (fun i => by simp [ws,List.mem_ofFn])

theorem bound {n : Nat} (T : Fin n → Nat → Prop)
    (h : ∀ i, ∃ k, ∀ j ≥ k, T i j) :
    ∃ k, ∀ j ≥ k, ∀ i, T i j := by
  induction n with
  | zero => exact ⟨0, fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := h 0
    obtain ⟨k,hk⟩ := ih (fun i => T i.succ) (fun i => h i.succ)
    refine ⟨m+k,fun j hj i => ?_⟩
    cases i using Fin.cases with
    | zero => exact hm j (by omega)
    | succ i => exact hk j (by omega) i

theorem valid {D : Table ar} {P : Raw ar → Prop} (rank : Ranks D P)
    (B : Base) (p : Path) (s : Bool) (t : Raw ar)
    (shape : shaped t) (cov : covered P t) (ord : Ordinary D t) :
    ∃ k, ∀ n ≥ k, Good D n (opened B p s t) := by
  induction t generalizing p with
  | point | nil =>
    refine ⟨1, ?_⟩
    rintro (_|n) h
    · exfalso; omega
    · trivial
  | cons x xs ih it =>
    simp only [shaped,covered,Ordinary] at shape cov ord
    obtain ⟨k,hk⟩ := ih p shape.2.1 cov.1 ord.1
    obtain ⟨l,hl⟩ := it p shape.2.2.2 cov.2 ord.2
    refine ⟨k+l+1,?_⟩
    rintro (_|n) h
    · exfalso; omega
    · exact ⟨hk n (by omega),hl n (by omega)⟩
  | tree b a i xs ih =>
    simp only [shaped,covered,Ordinary] at shape cov ord
    obtain ⟨k,hk⟩ := ih ((b,a / (B.d+1))::p) shape.2 cov.2 ord
    refine ⟨k+2,?_⟩
    rintro (_|_|n) h
    · exfalso; omega
    · exfalso; omega
    · simp only [opened,code,openedTree]
      split
      · trivial
      · exact ⟨hk (n+1) (by omega),True.intro⟩
  | app b i e xs ih =>
    simp only [shaped,covered,Ordinary] at shape cov ord
    obtain ⟨k,hk⟩ := bound (fun j n => Good D n (opened B p s (xs j)))
      (fun j => ih j p (shape j).2 (cov.2 j) (ord.2.2 j))
    refine ⟨k+1,?_⟩
    rintro (_|n) h
    · exfalso; omega
    · simp only [opened,code,openedApp]
      split
      · trivial
      · refine ⟨?_,hk n (by omega)⟩
        intro j l jl
        exact (sameSigns B p s rank _ _ (shape j).2 (shape l).2
          ((shape j).1.trans (shape l).1.symm) (cov.2 j) (cov.2 l)).trans
          (ord.2.1 j l jl)

theorem mixed {D : Table ar} (legal : Legal D)
    {P : Raw ar → Prop} (rank : Ranks D P)
    (B : Base) (p : Path) (t : Raw ar)
    (shape : shaped t) (cov : covered P t) (ord : Ordinary D t) :
    Mixed D B p t := by
  induction t generalizing p with
  | point | nil => trivial
  | cons x xs ih it =>
    simp only [shaped,covered,Ordinary] at shape cov ord
    exact ⟨ih p shape.2.1 cov.1 ord.1,it p shape.2.2.2 cov.2 ord.2⟩
  | tree b a i xs ih =>
    simp only [shaped,covered,Ordinary] at shape cov ord
    exact fun _ => ih _ shape.2 cov.2 ord
  | app b i e xs ih =>
    simp only [shaped,covered,Ordinary] at shape cov ord
    refine fun _ => ⟨?_, fun j => ih j p (shape j).2 (cov.2 j) (ord.2.2 j)⟩
    let us := fun j => opened B p true (xs j)
    let vs := fun j => opened B p false (xs j)
    have both (s : Bool) :=
      bound (fun j n => Good D n (opened B p s (xs j)))
        (fun j => valid rank B p s (xs j) (shape j).2 (cov.2 j) (ord.2.2 j))
    obtain ⟨k,hk⟩ := both true
    obtain ⟨l,hl⟩ := both false
    have all : ∀ v ∈ unionArgs us vs, Good D (k+l) v := by
      intro v hv
      simp only [unionArgs,List.mem_append,List.mem_ofFn] at hv
      rcases hv with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact hk _ (by omega) j
      · exact hl _ (by omega) j
    exact laws (fun x hx y hy z hz =>
      common legal _ x y z (all x hx) (all y hy) (all z hz))

/-- No assumption about the order of the opened arguments. -/
theorem strictWeak {D : Table ar} (legal : Legal D)
    {P : Raw ar → Prop} (rank : Ranks D P)
    (B : Base) (p : Path) (t : Raw ar)
    (shape : shaped t) (cov : covered P t) (ord : Ordinary D t) :
    literal D (opened B p true t) (opened B p false t) ≠ .gt :=
  ForestPaths.strictWeak rank B p t shape cov ord
    (mixed legal rank B p t shape cov ord)

#print axioms common
#print axioms strictWeak
end ForestMixed
