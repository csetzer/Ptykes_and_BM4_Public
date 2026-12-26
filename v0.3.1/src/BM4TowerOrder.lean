import BM4Strict
import BM4TowerBase

/- The unrestricted order of finite empty-binder trees.
   A marker compares by stage first and then by its child.
   A word compares its children only after ties in the
   lower letters. The equations hold before admission.
   This module proves strict linearity, independently of
   any induction principle on the resulting order. -/

namespace BM4Tower
open Node BM4Relabel BM4Strict
variable {A I : Type} (r : A → A → Prop) (c : I → I → Prop)

mutual
def lt : Node A I → Node A I → Prop
  | atom i, atom j => c i j
  | atom _, _ => True
  | mark _ _, atom _ => False
  | mark j b, mark k b' => j < k ∨ j = k ∧ lt b b'
  | mark _ _, word _ => True
  | word u, word v => wordLt u v
  | word _, _ => False

def wordLt : Word A (Node A I) → Word A (Node A I) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | (a,x)::u, (b,y)::v => (r a b ∨ a=b ∧ lt x y) ∨ ((a,x)=(b,y) ∧ wordLt u v)
end

theorem wordIff (u v : Word A (Node A I)) :
    wordLt r c u v ↔ Less r (lt r c) u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨nofun,nofun⟩
    | cons _ _ => exact ⟨fun _ => .nil,fun _ => trivial⟩
  | cons a u ih =>
    cases v with
    | nil => exact ⟨nofun,nofun⟩
    | cons b v =>
      obtain ⟨a,x⟩ := a
      obtain ⟨b,y⟩ := b
      rw [wordLt,ih]
      constructor
      · rintro (h|⟨e,h⟩)
        · exact .rel (Prod.lex_def.mpr h)
        · cases e; exact .cons h
      · intro h
        cases h with
        | rel h => exact .inl (Prod.lex_def.mp h)
        | cons h => exact .inr ⟨rfl,h⟩

@[simp] theorem atomLtAtom (i j : I) :
    lt r c (atom i) (atom j) ↔ c i j := Iff.rfl
@[simp] theorem atomLtMark (i : I) (j : Nat) (x : Node A I) :
    lt r c (atom i) (mark j x) ↔ True := Iff.rfl
@[simp] theorem atomLtWord (i : I) (u : Word A (Node A I)) :
    lt r c (atom i) (word u) ↔ True := Iff.rfl
@[simp] theorem markLtAtom (j : Nat) (x : Node A I) (i : I) :
    lt r c (mark j x) (atom i) ↔ False := Iff.rfl
@[simp] theorem markLtMark (j : Nat) (x : Node A I) (k : Nat) (y : Node A I) :
    lt r c (mark j x) (mark k y) ↔ j < k ∨ j = k ∧ lt r c x y := Iff.rfl
@[simp] theorem markLtWord (j : Nat) (x : Node A I) (u : Word A (Node A I)) :
    lt r c (mark j x) (word u) ↔ True := Iff.rfl
@[simp] theorem wordLtAtom (u : Word A (Node A I)) (i : I) :
    lt r c (word u) (atom i) ↔ False := Iff.rfl
@[simp] theorem wordLtMark (u : Word A (Node A I)) (j : Nat) (x : Node A I) :
    lt r c (word u) (mark j x) ↔ False := Iff.rfl
@[simp] theorem wordLtWord (u v : Word A (Node A I)) :
    lt r c (word u) (word v) ↔ Less r (lt r c) u v :=
  wordIff r c u v

-- Prove the three laws at one fixed left argument.
-- Then only the immediate subtrees of that argument
-- need induction hypotheses, even for transitivity.
private structure At {T : Type} (s : T → T → Prop) (x : T) : Prop where
  irr : ¬ s x x
  tr : ∀ {y z}, s x y → s y z → s x z
  tri : ∀ y, s x y ∨ x = y ∨ s y x

private theorem atOfLinear {T : Type} {s : T → T → Prop} (S : Linear s) (x : T) :
    At s x :=
  ⟨S.irrefl x,fun {_ _} => S.trans,S.tri x⟩

private theorem prod {T V : Type} {s : T → T → Prop} {t : V → V → Prop}
    {a : T} {x : V} (S : At s a) (T' : At t x) : At (Prod.Lex s t) (a,x) := by
  constructor
  · intro h
    cases h with
    | left _ _ h => exact S.irr h
    | right _ h => exact T'.irr h
  · intro y z h k
    cases h with
    | left _ _ h =>
      cases k with
      | left _ _ k => exact .left _ _ (S.tr h k)
      | right _ _ => exact .left _ _ h
    | right _ h =>
      cases k with
      | left _ _ k => exact .left _ _ k
      | right _ k => exact .right _ (T'.tr h k)
  · rintro ⟨b,y⟩
    rcases S.tri b with l|rfl|l
    · exact .inl (.left _ _ l)
    · exact (T'.tri y).imp (.right a) (Or.imp (congrArg (Prod.mk a)) (.right a))
    · exact .inr (.inr (.left _ _ l))

private theorem nil {T : Type} {s : T → T → Prop} : At (List.Lex s) [] := by
  constructor
  · exact nofun
  · intro y z _ k
    cases z with
    | nil => cases k
    | cons _ _ => exact .nil
  · rintro (_|⟨x,xs⟩)
    · exact .inr (.inl rfl)
    · exact .inl .nil

private theorem cons {T : Type} {s : T → T → Prop} {x : T} {xs : List T}
    (S : At s x) (L : At (List.Lex s) xs) : At (List.Lex s) (x :: xs) := by
  constructor
  · intro h
    cases h with
    | rel h => exact S.irr h
    | cons h => exact L.irr h
  · intro y z h k
    cases h with
    | rel h =>
      cases k with
      | rel k => exact .rel (S.tr h k)
      | cons _ => exact .rel h
    | cons h =>
      cases k with
      | rel k => exact .rel k
      | cons k => exact .cons (L.tr h k)
  · intro ys
    cases ys with
    | nil => exact .inr (.inr .nil)
    | cons y ys =>
      rcases S.tri y with l|rfl|l
      · exact .inl (.rel l)
      · exact (L.tri ys).imp .cons (Or.imp (congrArg (List.cons x)) .cons)
      · exact .inr (.inr (.rel l))

variable {r c}

private theorem point (R : Linear r) (C : Linear c) (x : Node A I) : At (lt r c) x := by
  refine Node.rec (motive_1 := At (lt r c))
    (motive_2 := At (Less r (lt r c)))
    (motive_3 := At (Prod.Lex r (lt r c))) ?_ ?_ ?_ nil
    (fun _ _ => cons) (fun a _ => prod (atOfLinear R a)) x
  · intro i
    constructor
    · exact C.irrefl i
    · rintro (j|⟨j,y⟩|v) (k|⟨k,z⟩|w) h g <;>
        first | exact C.trans h g | trivial | cases h | cases g
    · rintro (j|⟨j,y⟩|v)
      · exact (C.tri i j).imp id (Or.imp (congrArg atom) id)
      · exact .inl trivial
      · exact .inl trivial
  · intro j b ih
    have J : At (fun a b : Nat => a < b) j :=
      ⟨Nat.lt_irrefl _,fun {_ _} => Nat.lt_trans,Nat.lt_trichotomy _⟩
    have L := prod J ih
    constructor
    · exact fun h => L.irr (Prod.lex_def.mpr h)
    · rintro (i|⟨k,y⟩|v) (l|⟨m,z⟩|w) h g <;>
        first | exact False.elim h | exact False.elim g | exact True.intro | skip
      exact Prod.lex_def.mp (L.tr (y:=(k,y)) (z:=(m,z))
        (Prod.lex_def.mpr h) (Prod.lex_def.mpr g))
    · rintro (i|⟨k,y⟩|v)
      · exact .inr (.inr trivial)
      · exact (L.tri (k,y)).imp Prod.lex_def.mp
          (Or.imp (congrArg (fun q : Nat × Node A I => mark q.1 q.2)) Prod.lex_def.mp)
      · exact .inl trivial
  · intro u ih
    constructor
    · exact fun h => ih.irr ((wordLtWord r c _ _).mp h)
    · rintro (i|⟨j,y⟩|v) (k|⟨m,z⟩|w) h g <;>
        first | exact False.elim h | exact False.elim g | skip
      exact (wordLtWord r c _ _).mpr (ih.tr
        ((wordLtWord r c _ _).mp h) ((wordLtWord r c _ _).mp g))
    · rintro (i|⟨j,y⟩|v)
      · exact .inr (.inr trivial)
      · exact .inr (.inr trivial)
      · exact (ih.tri v).imp (wordLtWord r c _ _).mpr
          (Or.imp (congrArg word) (wordLtWord r c _ _).mpr)

theorem linear (R : Linear r) (C : Linear c) : Linear (lt r c) :=
  ⟨fun x => (point R C x).irr,fun {x _ _} => (point R C x).tr,
    fun x => (point R C x).tri⟩

#print axioms wordLtWord
#print axioms linear

end BM4Tower
