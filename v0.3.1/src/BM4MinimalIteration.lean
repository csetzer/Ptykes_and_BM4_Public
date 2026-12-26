import Std

/- Codex and Anton Setzer. OpenAI grant-supported work.
   Syntax and the stagewise reduction for Paper II.
   The semantic interface names the required embeddings
   and the support-preserving congruence of the binder. -/
namespace BM4MinimalIteration

/-- The indices count free order and generator variables.
    The collapse binds index zero of both sorts in its body. -/
inductive Expr : Nat → Nat → Type where
  | zero : Expr n g
  | point : Fin n → Expr n g
  | apply : Fin g → Expr n g → Expr n g
  | strict : Expr n g → Expr n g
  | weak : Expr n g → Expr n g
  | sum : Expr n g → Expr n g → Expr n g
  | collapse : Expr (n+1) (g+1) → Expr n g → Expr n g

def rename (p : Fin n → Fin m) (q : Fin g → Fin h) :
    Expr n g → Expr m h
  | .zero => .zero
  | .point i => .point (p i)
  | .apply e x => .apply (q e) (rename p q x)
  | .strict x => .strict (rename p q x)
  | .weak x => .weak (rename p q x)
  | .sum x y => .sum (rename p q x) (rename p q y)
  | .collapse c x => .collapse
      (rename (Fin.cases 0 (Fin.succ ∘ p))
        (Fin.cases 0 (Fin.succ ∘ q)) c) (rename p q x)

def lift (x : Expr n g) : Expr (n+1) (g+1) :=
  rename Fin.succ Fin.succ x

def minimalSum (x y : Expr n g) : Expr n g :=
  .collapse (lift y) x

def naturals : Expr n g :=
  .collapse (minimalSum (.strict .zero) (.apply 0 .zero)) .zero

def weakBound (x : Expr n g) : Expr n g :=
  .strict (.strict (minimalSum naturals x))

def reduce : Expr n g → Expr n g
  | .zero => .zero
  | .point i => .point i
  | .apply e x => .apply e (reduce x)
  | .strict x => .strict (reduce x)
  | .weak x => weakBound (reduce x)
  | .sum x y => minimalSum (reduce x) (reduce y)
  | .collapse c x => .collapse (reduce c) (reduce x)

/-- Renaming through a binder fixes its newly bound variables. -/
theorem renameCompose (x : Expr n g) (p : Fin n → Fin m)
    (q : Fin g → Fin h) (u : Fin m → Fin k) (v : Fin h → Fin l) :
    rename u v (rename p q x) = rename (u ∘ p) (v ∘ q) x := by
  induction x generalizing m h k l with
  | zero => rfl
  | point => rfl
  | apply e x ih => simp only [rename,ih,Function.comp_apply]
  | strict x ih => simp only [rename,ih]
  | weak x ih => simp only [rename,ih]
  | sum x y ix iy => simp only [rename,ix,iy]
  | collapse c x ic ix =>
    simp only [rename,ic,ix]
    have square {a b c : Nat} (f : Fin a → Fin b) (g : Fin b → Fin c) :
        Fin.cases 0 (Fin.succ ∘ g) ∘ Fin.cases 0 (Fin.succ ∘ f) =
          Fin.cases 0 (Fin.succ ∘ (g ∘ f)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [square p u,square q v]

theorem renameLift (x : Expr n g) (p : Fin n → Fin m) (q : Fin g → Fin h) :
    rename (Fin.cases 0 (Fin.succ ∘ p)) (Fin.cases 0 (Fin.succ ∘ q)) (lift x) =
      lift (rename p q x) := by
  simp only [lift,renameCompose]
  rfl

theorem renameMinimalSum (x y : Expr n g) (p : Fin n → Fin m) (q : Fin g → Fin h) :
    rename p q (minimalSum x y) = minimalSum (rename p q x) (rename p q y) := by
  simp only [minimalSum,rename,renameLift]

theorem renameNaturals (p : Fin n → Fin m) (q : Fin g → Fin h) :
    rename p q (naturals : Expr n g) = (naturals : Expr m h) := by
  simp only [naturals,rename,renameMinimalSum]
  rfl

theorem renameWeakBound (x : Expr n g) (p : Fin n → Fin m) (q : Fin g → Fin h) :
    rename p q (weakBound x) = weakBound (rename p q x) := by
  simp only [weakBound,rename,renameMinimalSum,renameNaturals]

theorem reduceRename (x : Expr n g) (p : Fin n → Fin m) (q : Fin g → Fin h) :
    reduce (rename p q x) = rename p q (reduce x) := by
  induction x generalizing m h with
  | zero => rfl
  | point => rfl
  | apply e x ih => simp only [rename,reduce,ih]
  | strict x ih => simp only [rename,reduce,ih]
  | weak x ih => simp only [rename,reduce,ih,renameWeakBound]
  | sum x y ix iy => simp only [rename,reduce,ix,iy,renameMinimalSum]
  | collapse c x ic ix => simp only [rename,reduce,ic,ix]

inductive Minimal : Expr n g → Prop where
  | zero : Minimal .zero
  | point (i : Fin n) : Minimal (.point i)
  | apply (e : Fin g) {x : Expr n g} : Minimal x → Minimal (.apply e x)
  | strict {x : Expr n g} : Minimal x → Minimal (.strict x)
  | collapse {x : Expr n g} {c : Expr (n+1) (g+1)} :
      Minimal c → Minimal x → Minimal (.collapse c x)

theorem Minimal.rename {x : Expr n g} (a : Minimal x)
    (p : Fin n → Fin m) (q : Fin g → Fin h) :
    Minimal (rename p q x) := by
  induction a generalizing m h with
  | zero => exact .zero
  | point i => exact .point _
  | apply e hx ih => exact .apply _ (ih p q)
  | strict hx ih => exact .strict (ih p q)
  | collapse hc hx ic ix => exact .collapse (ic _ _) (ix p q)

theorem minimalSumMinimal {x y : Expr n g} (a : Minimal x) (b : Minimal y) :
    Minimal (minimalSum x y) :=
  .collapse (b.rename Fin.succ Fin.succ) a

theorem naturalsMinimal : Minimal (naturals : Expr n g) :=
  .collapse (minimalSumMinimal (.strict .zero) (.apply 0 .zero)) .zero

theorem reduceMinimal (x : Expr n g) : Minimal (reduce x) := by
  induction x with
  | zero => exact .zero
  | point i => exact .point _
  | apply e x ih => exact .apply _ ih
  | strict x ih => exact .strict ih
  | weak x ih => exact .strict (.strict (minimalSumMinimal naturalsMinimal ih))
  | sum x y ix iy => exact minimalSumMinimal ix iy
  | collapse c x ic ix => exact .collapse ic ix

/-- Expands application of the identity plus a list of
    generators. The order of the tagged summands is fixed. -/
def applySum (es : List (Fin g)) (x : Expr n g) : Expr n g :=
  es.foldl (fun prior e => .sum prior (.apply e x)) x

theorem applySumSnoc (es : List (Fin g)) (e : Fin g) (x : Expr n g) :
    applySum (es++[e]) x = .sum (applySum es x) (.apply e x) := by
  simp [applySum,List.foldl_append]

def triple (es : List (Fin g)) (x : Expr n g) : Expr n g :=
  applySum es (applySum es (applySum es x))

/-- K at a generator written as identity plus a list of
    variables. X + Y adds a new order variable at zero. -/
def stage : Nat → List (Fin g) → Expr n g → Expr n g
  | 0, es, x => triple es x
  | s+1, es, x => .collapse
      (.weak (stage s ((es.map Fin.succ)++[0])
        (.sum (lift x) (.point 0)))) (triple es x)

def closed (s : Nat) : Expr 0 0 := stage s [] .zero

def closedMinimal (s : Nat) : Expr 0 0 := reduce (closed s)

/-- Compute the restricted stage directly, using reduced constructors
    at each iteration. Give it an already reduced context input. -/
def minimalApply (es : List (Fin g)) (x : Expr n g) : Expr n g :=
  es.foldl (fun prior e => minimalSum prior (.apply e x)) x

def minimalTriple (es : List (Fin g)) (x : Expr n g) : Expr n g :=
  minimalApply es (minimalApply es (minimalApply es x))

def minimalStage : Nat → List (Fin g) → Expr n g → Expr n g
  | 0, es, x => minimalTriple es x
  | s+1, es, x => .collapse
      (weakBound (minimalStage s ((es.map Fin.succ)++[0])
        (minimalSum (lift x) (.point 0)))) (minimalTriple es x)

private theorem applyReduction (es : List (Fin g)) (x : Expr n g) :
    reduce (applySum es x) = minimalApply es (reduce x) := by
  have aux (es : List (Fin g)) (r : Expr n g) :
      reduce (es.foldl (fun prior e => Expr.sum prior (.apply e x)) r) =
        es.foldl (fun prior e => minimalSum prior (.apply e (reduce x))) (reduce r) := by
    induction es generalizing r with
    | nil => rfl
    | cons e es ih => exact ih _
  exact aux es x

theorem tripleReduction (es : List (Fin g)) (x : Expr n g) :
    reduce (triple es x) = minimalTriple es (reduce x) := by
  simp only [triple,minimalTriple,applyReduction]

theorem stageReduction (s : Nat) (es : List (Fin g)) (x : Expr n g) :
    reduce (stage s es x) = minimalStage s es (reduce x) := by
  induction s generalizing n g with
  | zero => exact tripleReduction es x
  | succ s ih =>
    simp only [stage,minimalStage,reduce,tripleReduction,ih]
    rw [show reduce (lift x) = lift (reduce x) from reduceRename x _ _]

theorem closedMinimalOnly (s : Nat) : Minimal (closedMinimal s) :=
  reduceMinimal _

abbrev Relation := {n g : Nat} → Expr n g → Expr n g → Prop

/-- Instantiate R with existence of a natural order embedding
    preserving exact support. The binder clause is the semantic
    transport lemma, and is a premise of this syntax result. -/
structure Rules (R : Relation) : Prop where
  refl {n g : Nat} (x : Expr n g) : R x x
  trans {n g : Nat} {x y z : Expr n g} : R x y → R y z → R x z
  applyCongr {n g : Nat} (e : Fin g) {x y : Expr n g} : R x y → R (.apply e x) (.apply e y)
  strictCongr {n g : Nat} {x y : Expr n g} : R x y → R (.strict x) (.strict y)
  weakCongr {n g : Nat} {x y : Expr n g} : R x y → R (.weak x) (.weak y)
  sumCongr {n g : Nat} {x y u v : Expr n g} : R x u → R y v → R (.sum x y) (.sum u v)
  bindCongr {n g : Nat} {c d : Expr (n+1) (g+1)} {x y : Expr n g} :
    R c d → R x y → R (.collapse c x) (.collapse d y)
  sumBound {n g : Nat} (x y : Expr n g) : R (.sum x y) (minimalSum x y)
  listBound {n g : Nat} (x : Expr n g) : R (.weak x) (weakBound x)

theorem reduceEmbeds {R : Relation} (laws : Rules R) (x : Expr n g) :
    R x (reduce x) := by
  induction x with
  | zero => exact laws.refl _
  | point i => exact laws.refl _
  | apply e x ih => exact laws.applyCongr e ih
  | strict x ih => exact laws.strictCongr ih
  | weak x ih => exact laws.trans (laws.weakCongr ih) (laws.listBound _)
  | sum x y ix iy => exact laws.trans (laws.sumCongr ix iy) (laws.sumBound _ _)
  | collapse c x ic ix => exact laws.bindCongr ic ix

theorem stageEmbeds {R : Relation} (laws : Rules R) (s : Nat) :
    R (closed s) (closedMinimal s) :=
  reduceEmbeds laws _

#print axioms closedMinimalOnly
#print axioms stageEmbeds
#print axioms stageReduction
#print axioms reduceRename
end BM4MinimalIteration
