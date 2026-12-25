import FourGenerator

/- R94. Append a fresh generator at the base layer, leaving
   each old and fresh rectangle intact. The cross entries
   are constant even at positive arities. After restricting
   to nullary symbols we obtain exactly the ordered sum of
   the two restrictions, including its entire cell table.
   No comparison of symbols themselves is used. The next
   level must transport its arguments along these inclusions. -/
namespace BM4Four.LowerSum
open OrderedPlaces (Order)
open PtyxTwo

variable {E F X Y J : Type}

def sumSign (r : X → X → Ordering) (s : Y → Y → Ordering) :
    X ⊕ Y → X ⊕ Y → Ordering
  | .inl x, .inl y => r x y
  | .inl _, .inr _ => .lt
  | .inr _, .inl _ => .gt
  | .inr x, .inr y => s x y

variable {r : X → X → Ordering} {s : Y → Y → Ordering}

theorem sumLinear (a : Linear r) (b : Linear s) : Linear (sumSign r s) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp only [sumSign, a.eq, b.eq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
  · intro x y
    cases x <;> cases y
    · exact a.rev _ _
    · rfl
    · rfl
    · exact b.rev _ _
  · intro x y z
    cases x <;> cases y <;> cases z <;>
      first | exact a.trans _ _ _ | exact b.trans _ _ _ | exact fun _ _ => rfl |
        exact nofun | exact fun _ => nofun

def sumOrder (a : Order X) (b : Order Y) : Order (X ⊕ Y) :=
  let h := sumLinear (r:=a.sign) (s:=b.sign)
    ⟨a.eq,a.rev,a.trans⟩ ⟨b.eq,b.rev,b.trans⟩
  ⟨sumSign a.sign b.sign,h.eq,h.rev,h.trans⟩

theorem sumWF (a : WF r) (b : WF s) : WF (sumSign r s) := by
  let R := fun x y => sumSign r s x y = .lt
  have left (x : X) : Acc R (.inl x) := by
    refine a.induction (C:=fun x => Acc R (.inl x)) x ?_
    intro z ih
    constructor
    intro u h
    cases u with
    | inl u => exact ih u h
    | inr => cases h
  constructor
  intro v
  cases v with
  | inl x => exact left x
  | inr y =>
    refine b.induction (C:=fun y => Acc R (.inr y)) y ?_
    intro z ih
    constructor
    intro u h
    cases u with
    | inl x => exact left x
    | inr y => exact ih y h

def sumGen (G : Generator E) (H : Generator F) : Generator (E ⊕ F) where
  ar := Sum.elim G.ar H.ar
  cmp
    | .inl a, .inl b => G.cmp a b
    | .inl _, .inr _ => fun _ => .lt
    | .inr _, .inl _ => fun _ => .gt
    | .inr a, .inr b => H.cmp a b

variable {G : Generator E} {H : Generator F} {o : Order X}

def old (G : Generator E) (H : Generator F) :
    Renaming G.fragment (sumGen G H).fragment :=
  ⟨Sum.inl,fun _ _ => Sum.inl.inj,rfl⟩

def fresh (G : Generator E) (H : Generator F) :
    Renaming H.fragment (sumGen G H).fragment :=
  ⟨Sum.inr,fun _ _ => Sum.inr.inj,rfl⟩

theorem oldFresh (i : E) (j : F) (M : Rect (G.ar i) (H.ar j)) :
    (sumGen G H).cmp (.inl i) (.inr j) M = .lt := rfl

theorem freshOld (i : F) (j : E) (M : Rect (H.ar i) (G.ar j)) :
    (sumGen G H).cmp (.inr i) (.inl j) M = .gt := rfl

def joinTerm : Term G o ⊕ Term H o → Term (sumGen G H) o
  | .inl x => ⟨.inl x.name,x.u,x.inc⟩
  | .inr y => ⟨.inr y.name,y.u,y.inc⟩

def splitTerm : Term (sumGen G H) o → Term G o ⊕ Term H o
  | ⟨.inl a,u,h⟩ => .inl ⟨a,u,h⟩
  | ⟨.inr a,u,h⟩ => .inr ⟨a,u,h⟩

theorem splitJoin (x : Term G o ⊕ Term H o) : splitTerm (joinTerm x) = x := by
  cases x <;> rfl

theorem joinSplit (x : Term (sumGen G H) o) : joinTerm (splitTerm x) = x := by
  rcases x with ⟨a|a,u,h⟩ <;> rfl

theorem termSign (x y : Term G o ⊕ Term H o) :
    (sumGen G H).eval o (joinTerm x) (joinTerm y) =
      sumSign (G.eval o) (H.eval o) x y := by
  cases x <;> cases y <;> rfl

theorem splitSign (x y : Term (sumGen G H) o) :
    (sumGen G H).eval o x y =
      sumSign (G.eval o) (H.eval o) (splitTerm x) (splitTerm y) := by
  rw [← termSign,joinSplit,joinSplit]

theorem lawful (l : G.Lawful) (k : H.Lawful) : (sumGen G H).Lawful := by
  intro A p
  have m := sumLinear (l A p) (k A p)
  constructor
  · intro x y
    rw [splitSign,m.eq]
    exact (Function.LeftInverse.injective joinSplit).eq_iff
  · intro x y
    rw [splitSign,splitSign,m.rev]
  · intro x y z
    rw [splitSign,splitSign,splitSign]
    exact m.trans _ _ _

theorem preserves (l : G.Preserves) (k : H.Preserves) :
    (sumGen G H).Preserves := by
  intro A p w
  exact pullWF splitTerm splitSign (sumWF (l A p w) (k A p w))

theorem dilator (l : G.Dilator) (k : H.Dilator) : (sumGen G H).Dilator :=
  ⟨lawful l.1 k.1,preserves l.2 k.2⟩

def joinNull : Null G ⊕ Null H → Null (sumGen G H)
  | .inl x => ⟨.inl x.val,x.property⟩
  | .inr y => ⟨.inr y.val,y.property⟩

def splitNull : Null (sumGen G H) → Null G ⊕ Null H
  | ⟨.inl a,h⟩ => .inl ⟨a,h⟩
  | ⟨.inr a,h⟩ => .inr ⟨a,h⟩

theorem splitJoinNull (x : Null G ⊕ Null H) : splitNull (joinNull x) = x := by
  cases x <;> rfl

theorem joinSplitNull (x : Null (sumGen G H)) : joinNull (splitNull x) = x := by
  rcases x with ⟨a|a,h⟩ <;> rfl

theorem nullSign (l : G.Lawful) (k : H.Lawful) (x y : Null G ⊕ Null H) :
    (nullOrder (sumGen G H) (lawful l k)).sign (joinNull x) (joinNull y) =
      sumSign (nullOrder G l).sign (nullOrder H k).sign x y := by
  cases x <;> cases y <;> rfl

theorem nullSplitSign (l : G.Lawful) (k : H.Lawful) (x y : Null (sumGen G H)) :
    (nullOrder (sumGen G H) (lawful l k)).sign x y =
      (sumOrder (nullOrder G l) (nullOrder H k)).sign (splitNull x) (splitNull y) := by
  have e := nullSign l k (splitNull x) (splitNull y)
  rw [joinSplitNull,joinSplitNull] at e
  exact e

theorem joint (l : G.Lawful) (k : H.Lawful) (v : J → Null G ⊕ Null H) :
    restrict (sumGen G H).fragment (fun i => (joinNull (v i)).val) =
      ⟨fun _ => 0,fun i j => nullCell
        (sumSign (nullOrder G l).sign (nullOrder H k).sign (v i) (v j))⟩ := by
  rw [nullFragment (lawful l k) (fun i => joinNull (v i))]
  exact congrArg (Fragment.mk _) (funext fun i => funext fun j =>
    congrArg nullCell (nullSign l k (v i) (v j)))

#print axioms old
#print axioms fresh
#print axioms oldFresh
#print axioms freshOld
#print axioms nullSplitSign
#print axioms lawful
#print axioms dilator
#print axioms termSign
#print axioms splitJoinNull
#print axioms joinSplitNull
#print axioms nullSign
#print axioms joint
end BM4Four.LowerSum
