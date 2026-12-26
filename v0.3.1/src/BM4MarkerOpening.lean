import BM4MarkerTransport

/- Paper II, Theorem 4.4. One empty-binder collapse with
   arbitrary finite recursive bodies over the d earlier
   literal stages of BM4Marker. A height is an upper
   bound, never a tag used to compare terms.

   At a head of height at most n+1 its bodies have height
   at most n. They are read as names in the head table.
   To open one, raise it to height n+1 and compare it
   with the head itself. Admission is checked separately,
   so the sign does not presume the guard.

   We work with the entire family of finite bounds and
   compatible inclusions. There are no fresh binders and
   no well-ordering claim for the union of the bounds. -/

namespace BM4MarkerOpening
open BM4Relabel BM4Marker BM4MarkerTransport

variable {A I E X Y : Type} (d : Nat)

def Tree (A : Type) (d : Nat) (E : Type) : Nat → Type
  | 0 => Empty
  | n+1 => Raw A d E (Tree A d E n)

variable (r : A → A → Prop) (p : E → E → Prop)

def below : (n : Nat) → Tree A d E n → Tree A d E n → Prop
  | 0, _, _ => False
  | n+1, h, k => lt r d p (below n) h k

def raise : (n : Nat) → Tree A d E n → Tree A d E (n+1)
  | 0, h => Empty.elim h
  | n+1, h => act d id (raise n) h

theorem raiseEmb (n : Nat) :
    Emb (raise d n) (below d r p n) (below d r p (n+1)) := by
  induction n with
  | zero => exact ⟨fun a => Empty.elim a, fun {a} => Empty.elim a⟩
  | succ n ih =>
    have e : Emb id p p := ⟨fun _ _ h => h, Iff.rfl⟩
    exact ⟨actInj d id _ e.inj ih.inj, fun {x y} => ltIff d id _ r e ih x y⟩

-- A single law transports the condition on all the names
-- in the immediate table, including multiply used names.
def allUsed (h : Raw A d E X) (P : X → Prop) :=
  ∀ a, occurs d h (.inr a) → P a

theorem allUsedAct (h : Raw A d E X) (f : X → Y) (P : Y → Prop) :
    allUsed d (act d id f h) P ↔ allUsed d h (fun a => P (f a)) := by
  constructor
  · intro ok a m
    exact ok _ ((actOccurs d id f h _).mpr ⟨.inr a,m,rfl⟩)
  · intro ok b m
    obtain ⟨a|a,u,e⟩ := (actOccurs d id f h _).mp m
    · cases e
    · exact (Sum.inr.inj e) ▸ ok a u

def passes (n : Nat) (h : Tree A d E (n+1)) :=
  allUsed d h (fun a => below d r p (n+1) (raise d n a) h)

theorem raisePasses (n : Nat) (h : Tree A d E (n+1)) :
    passes d r p (n+1) (raise d (n+1) h) ↔ passes d r p n h := by
  unfold passes
  refine Iff.trans (allUsedAct d h (raise d n) _) ?_
  exact forall_congr' (fun _ => imp_congr_right (fun _ => (raiseEmb d r p (n+1)).cmp))

variable (U : Word A I → Prop) (c : I → I → Prop)

def admitted : (n : Nat) → Tree A d E n → Prop
  | 0, _ => False
  | n+1, h =>
    valid U r c d p (below d r p n) h ∧
    allUsed d h (admitted n) ∧ passes d r p n h

-- Inverting one height inclusion only needs to check
-- each finite body, starting with the empty stage.
theorem raiseDecoded (n : Nat) : Decodes (raise d (A := A) (E := E) n) := by
  induction n with
  | zero => exact ⟨fun _ => none, fun _ x => Empty.elim x⟩
  | succ n ih => exact actDecoded d id _ decodesId ih

theorem raiseAdmitted (n : Nat) (h : Tree A d E n) :
    admitted d r p U c (n+1) (raise d n h) ↔ admitted d r p U c n h := by
  induction n with
  | zero => exact Empty.elim h
  | succ n ih =>
    have e : Emb id p p := ⟨fun _ _ a => a, Iff.rfl⟩
    refine and_congr (validDecoded d id _ r U c e (raiseEmb d r p n)
      decodesId (raiseDecoded d n) h)
      (and_congr ?_ (raisePasses d r p n h))
    refine Iff.trans (allUsedAct d h (raise d n) _) ?_
    exact forall_congr' (fun a => imp_congr_right (fun _ => ih a))

-- Literal bodies have no recursive children.
def leaf (A : Type) (d n : Nat) (e : E) : Tree A d E (n+1) := literal A d e

theorem leafEmb (n : Nat) : Emb (leaf A d n) p (below d r p (n+1)) := by
  refine ⟨?_,fun {x y} => literalCmp r d p _ x y⟩
  intro a b h
  have e : literal A d (X := Tree A d E n) a = literal A d b := h
  have k := (literalOccurs (A := A) d a (Sum.inl (β := Tree A d E n) a)).mpr rfl
  rw [e] at k
  exact Sum.inl.inj ((literalOccurs d b _).mp k)

theorem leafAdmitted (n : Nat) (a : E) :
    admitted d r p U c (n+1) (leaf A d n a) := by
  refine ⟨literalValid r c d p _ a,?_,?_⟩
  · intro x m
    cases (literalOccurs d a _).mp m
  · intro x m
    cases (literalOccurs d a _).mp m

theorem raiseLeaf (n : Nat) (a : E) :
    raise d (n+1) (leaf A d n a) = leaf A d (n+1) a :=
  actLiteral d id (raise d n) a

-- Replace each name b by the actual body of the bracket
-- with empty binder and literal head b.
def includeRaw (n : Nat) (h : Raw A d E E) : Tree A d E (n+2) :=
  act d id (leaf A d n) h

theorem raiseInclude (n : Nat) (h : Raw A d E E) :
    raise d (n+2) (includeRaw d n h) = includeRaw d (n+1) h := by
  refine (actComp d id (leaf A d n) id (raise d (n+1)) h).trans ?_
  rw [show raise d (n+1) ∘ leaf A d (E := E) n = leaf A d (n+1)
    from funext (raiseLeaf d n)]
  rfl

private theorem same : Emb id p p := ⟨fun _ _ a => a, Iff.rfl⟩

theorem includeEmb (n : Nat) :
    Emb (includeRaw d n) (lt r d p p) (below d r p (n+2)) :=
  ⟨actInj d id _ (same p).inj (leafEmb d r p n).inj,
    fun {h k} => ltIff d id _ r (same p) (leafEmb d r p n) h k⟩

theorem includePasses (n : Nat) (h : Raw A d E E) :
    passes d r p (n+1) (includeRaw d n h) ↔ BM4Marker.guard r d p h := by
  unfold passes
  refine Iff.trans (allUsedAct d h (leaf A d n) _) ?_
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  have eq : raise d (n+1) (leaf A d n b) = includeRaw d n (literal A d b) :=
    (raiseLeaf d n b).trans (actLiteral d id (leaf A d n) b).symm
  dsimp only
  rw [eq]
  exact (includeEmb d r p n).cmp

theorem includeValid (n : Nat) (h : Raw A d E E) :
    valid U r c d p (below d r p (n+1)) (includeRaw d n h) ↔
      valid U r c d p p h :=
  validDecoded d id _ r U c (same p) (leafEmb d r p n) decodesId (literalDecoded d) h

theorem includeAdmitted (n : Nat) (h : Raw A d E E) :
    admitted d r p U c (n+2) (includeRaw d n h) ↔
      valid U r c d p p h ∧ BM4Marker.guard r d p h := by
  refine and_congr (includeValid d r p U c n h) ?_
  have ok : allUsed d (includeRaw d n h) (admitted d r p U c (n+1)) :=
    (allUsedAct d h (leaf A d n) _).mpr fun a _ => leafAdmitted d r p U c n a
  exact (and_iff_right ok).trans (includePasses d r p n h)

abbrev Stage (n : Nat) := Subtype (admitted d r p U c n)

def prior (n : Nat) (x y : Stage d r p U c n) := below d r p n x.val y.val

def fromClosed (n : Nat) (h : Term U r c d) : Stage d r c U c (n+2) :=
  ⟨includeRaw d n h.val,(includeAdmitted d r c U c n h.val).mpr h.property⟩

theorem closedEmb (n : Nat) :
    Emb (fromClosed d r U c n) (earlier r c d) (prior d r c U c (n+2)) :=
  ⟨fun _ _ e => Subtype.ext ((includeEmb d r c n).inj (congrArg Subtype.val e)),
    fun {_ _} => (includeEmb d r c n).cmp⟩

theorem wordEmb (n : Nat) :
    Emb (fromClosed d r U c n ∘ embed r c d) (order U r c)
      (prior d r c U c (n+2)) :=
  ⟨(closedEmb d r U c n).inj.comp (embedding r c d).1,
    fun {x y} => (closedEmb d r U c n).cmp.trans ((embedding r c d).2 x y)⟩

-- A comparison of two bounded trees can be read at any
-- common bound. Neither input must be admitted beforehand.
variable {i j k l : Nat}

def up (x : Tree A d E i) : (j : Nat) → i ≤ j → Tree A d E j
  | 0, h => (show i = 0 by omega) ▸ x
  | j+1, h =>
    if e : i ≤ j then raise d j (up x j e) else (show i = j+1 by omega) ▸ x

theorem upRefl (x : Tree A d E i) : up d x i (Nat.le_refl i) = x := by
  cases i with
  | zero => rfl
  | succ i => rw [up,dite_eq_right (Nat.not_succ_le_self i)]

theorem upSucc (x : Tree A d E i) (h : i ≤ j) :
    up d x (j+1) (Nat.le_succ_of_le h) = raise d j (up d x j h) := by
  rw [up,dite_eq_left h]

theorem upAdmitted (x : Tree A d E i) (h : i ≤ j) :
    admitted d r p U c j (up d x j h) ↔ admitted d r p U c i x := by
  induction h with
  | refl => rw [upRefl]
  | step h ih => rw [upSucc d x h,raiseAdmitted,ih]

theorem upInclude (x : Raw A d E E) (h : i ≤ j) :
    up d (includeRaw d i x) (j+2) (Nat.add_le_add_right h 2) = includeRaw d j x := by
  induction h with
  | refl => rw [upRefl]
  | step h ih =>
    rw [upSucc d _ (Nat.add_le_add_right h 2),ih,raiseInclude]

theorem stable (x : Tree A d E i) (y : Tree A d E j)
    (a : i ≤ k) (b : j ≤ k) (e : k ≤ l) :
    below d r p l (up d x l (Nat.le_trans a e)) (up d y l (Nat.le_trans b e)) ↔
      below d r p k (up d x k a) (up d y k b) := by
  induction e with
  | refl => rfl
  | step e ih =>
    rw [upSucc d _ (Nat.le_trans a e),upSucc d _ (Nat.le_trans b e)]
    exact (raiseEmb d r p _).cmp.trans ih

theorem common (x : Tree A d E i) (y : Tree A d E j)
    (a : i ≤ k) (b : j ≤ k) (a' : i ≤ l) (b' : j ≤ l) :
    below d r p k (up d x k a) (up d y k b) ↔
      below d r p l (up d x l a') (up d y l b') := by
  cases Nat.le_total k l with
  | inl e => exact (stable d r p x y a b e).symm
  | inr e => exact stable d r p x y a' b' e

-- The extension is strict already for a palette with one
-- colour and a field of words of lengths zero and one.
-- The parent uses the empty word as a body. On opening,
-- that word precedes the singleton by the prefix rule.
namespace Example

def field (w : Word Unit Unit) : Prop := w.length ≤ 1
def no (_ _ : Unit) : Prop := False

def body : Tree Unit d Unit 1 := write d []
def parent : Tree Unit d Unit 2 := write d [((),body d)]

theorem bodyOk : admitted d no no field no 1 (body d) := by
  refine ⟨(accepted no no d no _ []).mpr ?_,?_,?_⟩
  · refine ⟨⟨[],by unfold field; decide⟩,fun _ => none,?_,.nil⟩
    intro i j x y e
    cases e
  · intro a m
    obtain ⟨_,h,_⟩ := (exactSupport d [] _).mp m
    cases h
  · intro a m
    obtain ⟨_,h,_⟩ := (exactSupport d [] _).mp m
    cases h

theorem bodyOccurs (x : Tree Unit d Unit 1) :
    occurs d (parent d) (.inr x) ↔ x = body d := by
  unfold parent
  rw [exactSupport]
  simp

theorem beyond :
    admitted d no no field no 2 (parent d) ∧
      ¬ ∃ h, includeRaw d 0 h = parent d := by
  constructor
  · refine ⟨(accepted no no d no _ [((),body d)]).mpr ?_,?_,?_⟩
    · refine ⟨⟨[((),())],by unfold field; decide⟩,fun _ => some (body d),?_,.cons rfl .nil⟩
      rintro ⟨⟩ ⟨⟩ x y hx hy
      cases hx
      cases hy
      refine ⟨?_,⟨fun _ => rfl,fun _ => rfl⟩⟩
      change lt no d no (below d no no 0) (write d []) (write d []) ↔ False
      rw [BM4Marker.compare]
      exact ⟨(fun e => by cases e),False.elim⟩
    · intro a m
      obtain rfl := (bodyOccurs d a).mp m
      exact bodyOk d
    · intro a m
      obtain rfl := (bodyOccurs d a).mp m
      have e : raise d 1 (body d) =
          write d (E := Unit) (X := Tree Unit d Unit 1) (A := Unit) [] :=
        actWrite d id (raise d 0) []
      rw [e]
      exact (BM4Marker.compare no d no _ [] [((),body d)]).mpr .nil
  · rintro ⟨h,e⟩
    have m := (bodyOccurs d (body d)).mpr rfl
    rw [← e] at m
    obtain ⟨a|a,_,u⟩ := (actOccurs d id (leaf Unit d 0) h _).mp m
    · cases u
    · have eq : literal Unit d (X := Tree Unit d Unit 0) a = write d [] :=
        Sum.inr.inj u
      have o := (literalOccurs (A := Unit) d a
        (Sum.inl (β := Tree Unit d Unit 0) a)).mpr rfl
      rw [eq] at o
      obtain ⟨_,m,_⟩ := (exactSupport d [] _).mp o
      cases m

end Example

#print axioms raiseAdmitted
#print axioms includePasses
#print axioms wordEmb
#print axioms common
#print axioms Example.beyond
end BM4MarkerOpening
