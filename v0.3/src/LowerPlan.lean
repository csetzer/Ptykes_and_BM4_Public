import LowerJoint

/- Recipes for building tables. A seed can be any family
   of full tables on fixed arities. After a bracket step
   the computed family can itself be used for further
   comparisons or as the context of another construction.
   Exact tests are data: no use of decidability of equality
   on arbitrary function spaces is made. -/
namespace BM4Lower

open BM4Kinds

structure Test (n : Nat) (k : Kind) where
  fixed : One (Old n) k
  before : One (Old n) k → Bool
  after : One (New n) k → Bool
  oldLaw : ∀ u, before u = true ↔ u = fixed
  newLaw : ∀ u, after u = true ↔ u = translate fixed

-- An old exact test alone suffices to construct one.
def testOf {n : Nat} {k : Kind} (f : One (Old n) k) (chk : One (Old n) k → Bool)
    (law : ∀ u, chk u = true ↔ u = f) : Test n k where
  fixed := f
  before := chk
  after u := chk (restore u)
  oldLaw := law
  newLaw u := by
    rw [law,← tableIff]
    exact iff_of_eq (congrArg (· = translate f) ((lower n _ _ _).forth u))

inductive Plan : Nat → (X I : Type) → (I → Kind) → Type 1 where
  | seed {n X I a} (d : Old n X I a) : Plan n X I a
  | select {n X I a Y J b} (d : Plan n X I a) (p : Positions X a Y b) : Plan n Y J b
  | sum {n X I a Y J b} (e : Plan n X I a) (h : Plan n Y J b) :
      Plan n (X ⊕ Y) (I ⊕ J) (Sum.elim a b)
  | bind {n X I a L T t V} {v : V → Kind}
      (d : Plan (n+1) L T t) (e : Plan n X I a)
      (same : V → V → Bool) (tests : ∀ i, Test n (v i))
      (body : ∀ i, Body t X a (v i)) : Plan (n+1) Empty V v

variable {n : Nat} {X I T V L : Type} {a : I → Kind} {t : T → Kind} {v : V → Kind}

def Plan.old {n : Nat} {X I : Type} {a : I → Kind} : Plan n X I a → Old n X I a
  | .seed d => d
  | .select d p => p.read pickNulls d.old
  | .sum e h => extend addNulls _ e.old h.old
  | .bind d e s f b => compileOld d.old e.old s (fun i => (f i).before) b

def Plan.new {n : Nat} {X I : Type} {a : I → Kind} : Plan n X I a → New n X I a
  | .seed d => translate d
  | .select d p => p.read pickMatrix d.new
  | .sum e h => extend addMatrix _ e.new h.new
  | .bind d e s f b => compileNew d.new e.new s (fun i => (f i).after) b

theorem Plan.correct (p : Plan n X I a) : translate p.old = p.new := by
  induction p with
  | seed => rfl
  | select d p ih => rw [old,new,read,ih]
  | sum e h ih jh => rw [old,new,append,ih,jh]
  | bind d e s f b ih jh =>
    rw [old,new,← ih,← jh]
    apply compile
    exact fun i => exactCheck (f i).fixed _ _ (f i).oldLaw (f i).newLaw

theorem Plan.sign (d : Plan (n+1) L T t) (e : Plan n X I a) (x y : Record t X a) :
    pair pickMatrix d.new e.new x y = pair pickNulls d.old e.old x y := by
  rw [← d.correct,← e.correct,comparison]

#print axioms testOf
#print axioms Plan.correct
#print axioms Plan.sign
end BM4Lower
