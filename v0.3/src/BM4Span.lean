import BM4Pass

/- A source name may have different images in the two
   readings. Require agreement only on the joint diagram
   of occurrences and their chosen images. -/
namespace BM4Span
open BM4Section BM4Transport BM4Pass BM4Inner BM4Last BM4Supply
open BM4Record BM4Names BM4Rise BM4Balance

variable {A D X Y : Type} {n m : Nat}

structure Diagram (e : Env A) (d : Env D) (c : Cmp X) (b : Cmp Y) where
  old : A → D → Prop
  pts : X → Y → Prop
  info : ∀ a z, old a z → d.info z = e.info a
  entry : ∀ a z a' z', old a z → old a' z' → d.entry z z' = e.entry a a'
  sign : ∀ x y x' y', pts x y → pts x' y' → b y y' = c x x'

namespace Diagram
variable {e : Env A} {d : Env D} {c : Cmp X} {b : Cmp Y}
variable (s : Diagram e d c b)

abbrev OldPairs := {a : A × D // s.old a.1 a.2}
abbrev Points := {x : X × Y // s.pts x.1 x.2}
def joint : Env s.OldPairs where
  info a := e.info a.val.1
  entry a z := e.entry a.val.1 z.val.1
def jointCmp : Cmp s.Points := fun x y => c x.val.1 y.val.1

def left (t : Tree s.OldPairs n s.Points) : Tree A n X :=
  act (fun a => a.val.1) n (fun x => x.val.1) t
def right (t : Tree s.OldPairs n s.Points) : Tree D n Y :=
  act (fun a => a.val.2) n (fun x => x.val.2) t

theorem oldLeft : Same s.joint e (fun a => a.val.1) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩
theorem oldRight : Same s.joint d (fun a => a.val.2) :=
  ⟨fun a => s.info _ _ a.property,fun a z => s.entry _ _ _ _ a.property z.property⟩
theorem ptsLeft : carries s.jointCmp c (fun x => x.val.1) := fun _ _ => rfl
theorem ptsRight : carries s.jointCmp b (fun x => x.val.2) :=
  fun x y => s.sign _ _ _ _ x.property y.property

def Reads (x : Tree A n X) (y : Tree D n Y) :=
  ∃ t : Tree s.OldPairs n s.Points, s.left t = x ∧ s.right t = y

theorem exactDomain (x : Tree A n X) :
    (∃ y, s.Reads (n:=n) x y) ↔
    covers (fun a => ∃ z, s.old a z) n (fun u => ∃ v, s.pts u v) x := by
  have I {U V : Type} (R : U → V → Prop) :
      imageOf (fun a : {z : U × V // R z.1 z.2} => a.val.1) = fun u => ∃ v, R u v := by
    funext u
    apply propext
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨_,z.property⟩
    · rintro ⟨v,h⟩; exact ⟨⟨(u,v),h⟩,rfl⟩
  rw [← I s.old,← I s.pts,← rawImage]
  constructor
  · rintro ⟨_,t,h,_⟩; exact ⟨t,h⟩
  · rintro ⟨t,h⟩; exact ⟨_,t,h,rfl⟩

theorem compare (P : Rules) {x : Tree A n X} {y : Tree D n Y}
    {u : Tree A m X} {v : Tree D m Y} (h : s.Reads x y) (k : s.Reads u v) :
    cmp P d n m b y v = cmp P e n m c x u := by
  obtain ⟨t,rfl,rfl⟩ := h
  obtain ⟨w,rfl,rfl⟩ := k
  exact (comparison P s.oldRight n m s.ptsRight t w).trans
    (comparison P s.oldLeft n m s.ptsLeft t w).symm

theorem legal (P : Rules) {x : Tree A n X} {y : Tree D n Y}
    (h : s.Reads x y) :
    admitted P d n b y ↔ admitted P e n c x := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact (admission P s.oldRight n s.ptsRight t).trans
    (admission P s.oldLeft n s.ptsLeft t).symm
end Diagram

variable {r l u v : Nat} {p q : Spot} {T : Tags}
variable (c : Cuts l r) {d : Env D} {b : Cmp Y}
variable (s : Diagram (priorEnv c) d (pointCmp (env c) r) b)

theorem sectionPair {j : Section (env c) r n} {k : Section (env c) r m}
    (H : Represents c T u p n j) (G : Represents c T v q m k)
    {x : Tree D n Y} {y : Tree D m Y} (L : s.Reads j x) (R : s.Reads k y) :
    admitted (rules (r+1) T.book) d n b x ∧ admitted (rules (r+1) T.book) d m b y ∧
    cmp (rules (r+1) T.book) d n m b x y = treeOrder p q :=
  ⟨(s.legal _ L).mpr (certified c H).1,(s.legal _ R).mpr (certified c G).1,
   (s.compare _ L R).trans (compareJ c H G)⟩

theorem weaken (P R : A → Prop) (Q S : X → Prop)
    (a : ∀ i, P i → R i) (f : ∀ i, Q i → S i) (n : Nat) (x : Tree A n X) :
    covers P n Q x → covers R n S x := by
  induction n generalizing X with
  | zero => exact f x
  | succ n ih =>
    cases x with
    | inl z => exact f z
    | inr h =>
      rw [covers,covers]
      rintro ⟨L,M,N⟩
      refine ⟨fun i e => a i (L i e),fun i e => f i (M i e),fun z e => ?_⟩
      exact ih (skip Q) (skip S) (by rintro (t|t); exact f t; exact id) z.2 (N z e)

theorem readSection {j : Section (env c) r n}
    (H : test c p.w u n (.inr j))
    (O : ∀ a, Allowed p.w r u a → ∃ z, s.old a z)
    (F : ∀ x : Point (env c) r, Port p.w r u x.val.sym → ∃ y, s.pts x y) :
    ∃ y, s.Reads (n:=n) j y := by
  apply (s.exactDomain _).mpr
  change covers (Allowed p.w r u) n _ j at H
  exact weaken (Allowed p.w r u) _ (fun x : Point (env c) r => Port p.w r u x.val.sym) _ O F n j H

theorem Diagram.graph {e : Env A} {d : Env D} {c : Cmp X} {b : Cmp Y}
    (s : Diagram e d c b) (f : A → D) (g : X → Y) {x : Tree A n X}
    (h : covers (fun i => s.old i (f i)) n (fun i => s.pts i (g i)) x) :
    s.Reads x (act f n g x) := by
  let U := {i // s.old i (f i)}
  let V := {i // s.pts i (g i)}
  let F : U → s.OldPairs := fun i => ⟨(i.val,f i.val),i.property⟩
  let G : V → s.Points := fun i => ⟨(i.val,g i.val),i.property⟩
  have I {Z : Type} (P : Z → Prop) : imageOf (@Subtype.val Z P) = P := by
    funext a
    exact propext ⟨by rintro ⟨z,rfl⟩;exact z.property,fun k => ⟨⟨a,k⟩,rfl⟩⟩
  rw [← I (fun i => s.old i (f i)),← I (fun i => s.pts i (g i)),← rawImage] at h
  obtain ⟨t,rfl⟩ := h
  refine ⟨act F n G t,?_,?_⟩
  · unfold Diagram.left
    rw [compose]
    rfl
  · unfold Diagram.right
    rw [compose,compose]
    rfl

-- Side indices select independent readings, including when both
-- occurrences have the same source name. Only the finite support
-- of each side needs to be included in the diagram.
theorem placed {j : Section (env c) r n} {k : Section (env c) r m}
    (H : Represents c T u p n j) (G : Represents c T v q m k)
    (f g : Prior → D) (a z : Point (env c) r → Y)
    (L : covers (fun i => s.old i (f i)) n (fun i => s.pts i (a i)) j)
    (R : covers (fun i => s.old i (g i)) m (fun i => s.pts i (z i)) k) :
    admitted (rules (r+1) T.book) d n b (act f n a j) ∧
    admitted (rules (r+1) T.book) d m b (act g m z k) ∧
    cmp (rules (r+1) T.book) d n m b (act f n a j) (act g m z k) = treeOrder p q :=
  sectionPair c s H G (s.graph f a L) (s.graph g z R)

#print axioms placed
end BM4Span
