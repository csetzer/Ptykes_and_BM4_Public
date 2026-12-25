import BM4Raise
import BM4Supported

/- The final empty-binder collapse, with no fixed height.
   A class identifies raw trees which become equal when
   raised to a common height. All comparisons and head
   calculations take place before admission. -/
namespace BM4Union
open BM4MarkerOpening BM4MarkerTransport BM4Marker BM4Relabel

variable {A I E : Type} (d : Nat) {i j k : Nat}

abbrev Rep (A E : Type) := Σ n, Tree A d E n

def Same (x y : Rep d A E) :=
  ∃ k, ∃ a : x.fst ≤ k, ∃ b : y.fst ≤ k,
    up d x.snd k a = up d y.snd k b

theorem higher {x y : Rep d A E} (s : Same d x y)
    (a : x.fst ≤ k) (b : y.fst ≤ k) :
    up d x.snd k a = up d y.snd k b := by
  obtain ⟨m,u,v,e⟩ := s
  exact (BM4Raise.commonEq d _ _ u v a b).mp e

def eqv (A E : Type) : Setoid (Rep d A E) where
  r := Same d
  iseqv := by
    constructor
    · exact fun x => ⟨x.fst,Nat.le_refl _,Nat.le_refl _,rfl⟩
    · rintro _ _ ⟨_,a,b,h⟩
      exact ⟨_,b,a,h.symm⟩
    · intro x y z l m
      let n := x.fst + y.fst + z.fst
      have a : x.fst ≤ n := by unfold n; omega
      have b : y.fst ≤ n := by unfold n; omega
      have c : z.fst ≤ n := by unfold n; omega
      exact ⟨n,a,c,(higher d l a b).trans (higher d m b c)⟩

abbrev Space (A E : Type) := Quotient (eqv d A E)

def put (i : Nat) (x : Tree A d E i) : Space d A E := Quotient.mk _ ⟨i,x⟩

theorem putUp (x : Tree A d E i) (a : i ≤ k) :
    put d k (up d x k a) = put d i x := by
  apply Quotient.sound
  exact ⟨k,Nat.le_refl _,a,upRefl d _⟩

theorem putInj (i : Nat) : Function.Injective (put (A:=A) (E:=E) d i) := by
  intro x y h
  have s : Same d ⟨i,x⟩ ⟨i,y⟩ := Quotient.exact h
  have e : up d x i (Nat.le_refl _) = up d y i (Nat.le_refl _) :=
    higher d s (Nat.le_refl _) (Nat.le_refl _)
  simpa only [upRefl] using e

theorem represent (q : Space d A E) : ∃ i x, put d i x = q := by
  induction q using Quotient.inductionOn with
  | _ z => exact ⟨z.fst,z.snd,rfl⟩

variable (r : A → A → Prop) (p : E → E → Prop)

def less (a b : Space d A E) :=
  ∃ n x y, put d n x = a ∧ put d n y = b ∧ below d r p n x y

theorem putEmb (i : Nat) : Emb (put d i) (below d r p i) (less d r p) := by
  refine ⟨putInj d i,?_⟩
  intro x y
  constructor
  · rintro ⟨j,a,b,e,f,l⟩
    have u := Nat.le_max_left i j
    have v := Nat.le_max_right i j
    have h : up d a _ v = up d x _ u :=
      putInj d _ ((putUp d a v).trans (e.trans (putUp d x u).symm))
    have g : up d b _ v = up d y _ u :=
      putInj d _ ((putUp d b v).trans (f.trans (putUp d y u).symm))
    have C (n : Nat) (k : Nat) (x y : Tree A d E n) (s : n ≤ k) :
        below d r p k (up d x k s) (up d y k s) ↔ below d r p n x y := by
      simpa only [upRefl] using common d r p x y s s (Nat.le_refl _) (Nat.le_refl _)
    have L := (C _ _ a b v).mpr l
    rw [h,g] at L
    exact (C _ _ x y u).mp L
  · exact fun l => ⟨_,_,_,rfl,rfl,l⟩

theorem laws (R : Tr r) (T : Tri r) (P : Tr p) (Q : Tri p) :
    Tr (less d r p) ∧ Tri (less d r p) := by
  have L (n : Nat) : Tr (below d r p n) ∧ Tri (below d r p n) := by
    induction n with
    | zero => exact ⟨fun {x} => Empty.elim x, fun x => Empty.elim x⟩
    | succ n ih =>
      exact BM4Supported.laws (r:=r) (p:=p) (s:=below d r p n)
        d R T P Q ih.1 ih.2
  constructor
  · intro x y z
    obtain ⟨i,a,rfl⟩ := represent d x
    obtain ⟨j,b,rfl⟩ := represent d y
    obtain ⟨k,c,rfl⟩ := represent d z
    let m := i+j+k
    rw [← putUp d a (show i ≤ m by unfold m;omega),
        ← putUp d b (show j ≤ m by unfold m;omega),
        ← putUp d c (show k ≤ m by unfold m;omega)]
    have f := putEmb d r p m
    exact fun s t => f.cmp.mpr ((L m).1 (f.cmp.mp s) (f.cmp.mp t))
  · intro x y
    obtain ⟨i,a,rfl⟩ := represent d x
    obtain ⟨j,b,rfl⟩ := represent d y
    rw [← putUp d a (Nat.le_max_left i j),← putUp d b (Nat.le_max_right i j)]
    have f := putEmb d r p (max i j)
    exact ((L _).2 _ _).imp f.cmp.mpr (Or.imp (congrArg _) f.cmp.mpr)

-- A head records actual children as classes. Moving a
-- representative up a stage does not change this head.
def read (i : Nat) (x : Tree A d E (i+1)) : Raw A d E (Space d A E) :=
  act d id (put d i) x

theorem readUp (x : Tree A d E (i+1)) (a : i ≤ j) :
    read d j (up d x (j+1) (Nat.succ_le_succ a)) = read d i x := by
  unfold read
  rw [BM4Raise.step d x a]
  refine (actComp d id (fun z : Tree A d E i => up d z j a) id (put d j) x).trans ?_
  have e : (put (A:=A) (E:=E) d j ∘ (fun z : Tree A d E i => up d z j a)) =
      put d i := funext (fun z => putUp d z a)
  rw [e]
  rfl

theorem readEq (x : Tree A d E (i+1)) (y : Tree A d E (j+1))
    (e : put d (i+1) x = put d (j+1) y) : read d i x = read d j y := by
  have a := Nat.succ_le_succ (Nat.le_max_left i j)
  have b := Nat.succ_le_succ (Nat.le_max_right i j)
  have f := putInj d _ ((putUp d x a).trans (e.trans (putUp d y b).symm))
  rw [← readUp d x (Nat.le_max_left i j),← readUp d y (Nat.le_max_right i j),f]

def Has (q : Space d A E) (n : Nat) := ∃ x, put d n x = q

private theorem least (q : Space d A E) :
    ∃ n, Has d q (n+1) ∧ ∀ k, Has d q k → n+1 ≤ k := by
  have aux (i : Nat) (h : Has d q i) : ∃ n, Has d q (n+1) ∧ ∀ k, Has d q k → n+1 ≤ k := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases a : ∃ k, k < i ∧ Has d q k
      · obtain ⟨k,l,m⟩ := a
        exact ih k l m
      cases i with
      | zero => obtain ⟨x,_⟩ := h; exact Empty.elim x
      | succ n => exact ⟨n,h,fun k m => Nat.le_of_not_lt (fun l => a ⟨k,l,m⟩)⟩
  obtain ⟨n,h⟩ := represent d q
  exact aux n h

noncomputable def depth (q : Space d A E) := Classical.choose (least d q)
theorem minimal (q : Space d A E) :
    Has d q (depth d q+1) ∧ ∀ k, Has d q k → depth d q+1 ≤ k :=
  Classical.choose_spec (least d q)
noncomputable def root (q : Space d A E) : Tree A d E (depth d q+1) :=
  Classical.choose (minimal d q).1
theorem rootEq (q : Space d A E) : put d (depth d q+1) (root d q) = q :=
  Classical.choose_spec (minimal d q).1

noncomputable def head (q : Space d A E) := read d _ (root d q)

theorem headEq (x : Tree A d E (i+1)) :
    head d (put d (i+1) x) = read d i x := readEq d _ x (rootEq d _)

theorem joint (x y : Space d A E) :
    ∃ i a b, put d (i+1) a = x ∧ put d (i+1) b = y := by
  let i := depth d x
  let j := depth d y
  exact ⟨max i j,_,_,
    (putUp d (root d x) (Nat.succ_le_succ (Nat.le_max_left i j))).trans (rootEq d x),
    (putUp d (root d y) (Nat.succ_le_succ (Nat.le_max_right i j))).trans (rootEq d y)⟩

theorem headEmb : Emb (head d) (less d r p) (lt r d p (less d r p)) := by
  have F : Emb id p p := ⟨fun _ _ e => e,Iff.rfl⟩
  constructor
  · intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := joint d x y
    rw [headEq,headEq]
    exact fun e => congrArg _ (actInj d id _ F.inj (putInj d i) e)
  · intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := joint d x y
    rw [headEq,headEq]
    exact (ltIff d id _ r F (putEmb d r p i) a b).trans (putEmb d r p (i+1)).cmp.symm

variable (U : Word A I → Prop) (c : I → I → Prop)

def live (q : Space d A E) :=
  ∃ i x, put d i x = q ∧ admitted d r p U c i x

theorem liveIff (x : Tree A d E i) :
    live d r p U c (put d i x) ↔ admitted d r p U c i x := by
  constructor
  · rintro ⟨j,y,e,h⟩
    have a := Nat.le_max_left i j
    have b := Nat.le_max_right i j
    have f := putInj d _ ((putUp d y b).trans (e.trans (putUp d x a).symm))
    apply (upAdmitted d r p U c x a).mp
    rw [← f]
    exact (upAdmitted d r p U c y b).mpr h
  · exact fun h => ⟨i,x,rfl,h⟩

#print axioms laws
#print axioms headEmb
#print axioms liveIff
end BM4Union
