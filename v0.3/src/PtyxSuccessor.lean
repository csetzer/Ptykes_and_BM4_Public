import PtyxRestriction
import FourGenerator

/- Codex, with access from an OpenAI grant.
   Paper II, Section 7.1. The body 1 + E(0) of the
   elementary expression for omega. The empty input
   to E is represented by its nullary names. -/
namespace PtyxTwo.Successor
open BM4Four (Null nullOrder zeroSign readNull nullWF)
open OrderedPlaces (Order)
variable {X E : Type}

def places : Bool → Type
  | false => Empty
  | true => Unit

def rules : Rules Bool Cell where
  P _ := Empty
  pts _ := ⟨[],fun i => nomatch i⟩
  N := places
  ids
    | false => ⟨[],fun i => nomatch i⟩
    | true => ⟨[()],by intro i; cases i; exact List.mem_cons_self⟩
  ar _ _ := 0
  test _ _ _ := true
  cmp
    | false,false,_,_ => .eq
    | false,true,_,_ => .lt
    | true,false,_,_ => .gt
    | true,true,_,k => zeroSign (k.table (.inl ()) (.inr ()))

/-- Add a least point before the argument order. -/
def plusOne (p : Order X) : Option X → Option X → Ordering
  | none,none => .eq
  | none,some _ => .lt
  | some _,none => .gt
  | some x,some y => p.sign x y

theorem linear (p : Order X) : Linear (plusOne p) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [plusOne,p.eq]
  · intro x y
    cases x <;> cases y <;> try rfl
    exact p.rev _ _
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [plusOne]
    exact p.trans _ _ _

theorem wellOrdered (p : Order X) (w : WF p.sign) : WF (plusOne p) := by
  let r := fun x y => plusOne p x y = .lt
  have base : Acc r none := by
    constructor
    intro y hy
    cases y <;> contradiction
  constructor
  intro x
  cases x with
  | none => exact base
  | some a =>
    apply w.induction (C:=fun b => Acc r (some b)) a
    intro b ih
    constructor
    intro y hy
    cases y with
    | none => exact base
    | some c => exact ih c hy

variable [DecidableEq E] {G : Generator E} {o : Order X}

def encode (o : Order X) : Option (Null G) → Raw rules o G.fragment
  | none => ⟨false,Empty.elim,Empty.elim,(funext fun i => nomatch i),rfl⟩
  | some a => ⟨true,Empty.elim,fun _ => a.val,funext fun _ => a.property,rfl⟩

def decode : Raw rules o G.fragment → Option (Null G)
  | ⟨false,_,_,_,_⟩ => none
  | ⟨true,_,v,h,_⟩ => some ⟨v (),congrFun h ()⟩

theorem left (o : Order X) (a : Option (Null G)) : decode (encode o a) = a := by
  cases a <;> rfl

theorem right (x : Raw rules o G.fragment) : encode o (decode x) = x := by
  obtain ⟨b,p,v,h,k⟩ := x
  have e : p = Empty.elim := funext fun i => nomatch i
  subst p
  cases b with
  | false =>
    have e : v = Empty.elim := funext fun i => nomatch i
    subst v
    rfl
  | true =>
    have e : v = fun _ => v () := funext fun i => by change Unit at i; cases i; rfl
    generalize d : v () = z at e
    subst v
    rfl

theorem signs (l : G.Lawful) (a b : Option (Null G)) :
    rawSign (encode o a) (encode o b) = plusOne (nullOrder G l) a b := by
  cases a <;> cases b <;> try rfl
  exact readNull l _ _

theorem raw (l : G.Lawful) (x y : Raw rules o G.fragment) :
    rawSign x y = plusOne (nullOrder G l) (decode x) (decode y) := by
  rw [← signs (o:=o),right,right]

theorem lawful (l : G.Lawful) :
    Linear (rawSign (Q:=rules) (D:=G.fragment) (o:=o)) := by
  have h := linear (nullOrder G l)
  constructor
  · intro x y
    rw [raw l,h.eq]
    exact (Function.LeftInverse.injective (right (G:=G) (o:=o))).eq_iff
  · intro x y
    rw [raw l,raw l,h.rev]
  · intro x y z
    rw [raw l,raw l,raw l]
    exact h.trans _ _ _

theorem finite (l : G.Lawful) (o : Order X) : FiniteLaws rules o G.fragment :=
  finite_iff.mp (linear_iff.mp (lawful l))

theorem sound (d : G.Dilator) : (generated rules G).Dilator := by
  refine ⟨laws (fun _ _ => lawful d.1),preserves_iff.mpr ?_⟩
  intro Y p _
  exact pullWF decode (raw d.1) (wellOrdered _ (nullWF d))

theorem ties (l : G.Lawful) :
    Reindex.TieOrder (generated rules G).fragment Reindex.cellTie :=
  Reindex.cellOrder (Reindex.generatedOrder (finite l Reindex.indices))

open BM4Four (emptyOrder asTerm asNull asNull_asTerm asTerm_asNull)

theorem nullary (z : Output rules G.fragment) : (generated rules G).ar z = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨i,_⟩ := z.sym.points.onto ⟨0,h⟩
  exact nomatch i

def atZero (z : Output rules G.fragment) : Term (generated rules G) emptyOrder :=
  asTerm (G:=generated rules G) ⟨z,nullary z⟩

def toName (a : Option (Null G)) : Output rules G.fragment :=
  (writeTerm (encode emptyOrder a)).name

def fromName (z : Output rules G.fragment) : Option (Null G) :=
  decode (readTerm (atZero z))

theorem readName (a : Option (Null G)) : fromName (toName a) = a := by
  have e : atZero (toName a) = writeTerm (encode emptyOrder a) :=
    asTerm_asNull (writeTerm (encode emptyOrder a))
  rw [fromName,e,read_write,left]

theorem writeName (z : Output rules G.fragment) : toName (fromName z) = z := by
  rw [toName,fromName,right,write_read]
  rfl

theorem namesTable (l : G.Lawful) (z w : Output rules G.fragment) :
    (generated rules G).fragment.table z w = BM4Four.nullCell
      (plusOne (nullOrder G l) (fromName z) (fromName w)) := by
  have law : (generated rules G).Lawful := laws (fun _ _ => lawful l)
  exact (BM4Four.nullTable law ⟨z,nullary z⟩ ⟨w,nullary w⟩).trans
    (congrArg BM4Four.nullCell
      ((readSign (atZero z) (atZero w)).trans (raw l _ _)))

theorem nameComparison (l : G.Lawful) (z w : Output rules G.fragment) :
    Reindex.byArity (generated rules G).fragment Reindex.cellTie z w =
      decide (plusOne (nullOrder G l) (fromName z) (fromName w) ≠ .gt) := by
  have e : (generated rules G).fragment.ar z =
      (generated rules G).fragment.ar w :=
    (nullary z).trans (nullary w).symm
  rw [Reindex.byArity,ite_eq_left e,namesTable l]
  rfl

#print axioms namesTable
#print axioms nameComparison
#print axioms nullary
#print axioms readName
#print axioms writeName
#print axioms left
#print axioms right
#print axioms raw
#print axioms finite
#print axioms sound
#print axioms ties
end PtyxTwo.Successor
