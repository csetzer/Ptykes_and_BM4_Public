import BM4FiniteThinning

/- R74. For a fixed finite set of top values, take the
   order of words obtained by arbitrary increasing changes
   of the values actually used. A point is a word, not a
   word with a chosen history or a chosen labelling.
   Preservation for this operation is equivalent to the
   original well-foundedness question. This supplies a
   relative dilator and does not establish the BM4 bound. -/
namespace BM4Relabel
variable {A I X : Type} {r : A → A → Prop} {c : I → I → Prop} {s : X → X → Prop}

abbrev Word (A I : Type) := List (A × I)
abbrev Less (r : A → A → Prop) (c : I → I → Prop) := List.Lex (Prod.Lex r c)

inductive Ren (f : I → Option X) : Word A I → Word A X → Prop where
  | nil : Ren f [] []
  | cons {a i x u v} (h : f i = some x) (p : Ren f u v) :
    Ren f ((a,i) :: u) ((a,x) :: v)

def MapOn (c : I → I → Prop) (s : X → X → Prop) (f : I → Option X) :=
  ∀ {i j x y}, f i = some x → f j = some y →
    (s x y ↔ c i j) ∧ (x = y ↔ i = j)

def Tri (s : X → X → Prop) := ∀ x y, s x y ∨ x = y ∨ s y x
def Tr (s : X → X → Prop) := ∀ {x y z}, s x y → s y z → s x z

theorem trans (R : Tr r) (S : Tr s) : Tr (Less r s) := by
  intro u v w h1 h2
  refine List.lex_trans ?_ h1 h2
  intro a b d h k
  cases h with
  | left _ _ h =>
    cases k with
    | left _ _ k => exact .left _ _ (R h k)
    | right _ _ => exact .left _ _ h
  | right _ h =>
    cases k with
    | left _ _ k => exact .left _ _ k
    | right _ k => exact .right _ (S h k)

variable {f g : I → Option X} {u v : Word A I} {a b : Word A X}

theorem raiseAt (T : Tri s) (m : ∀ i, ¬ Option.lt s (g i) (f i)) {i x}
    (h : f i = some x) : ∃ y, g i = some y ∧ (x = y ∨ s x y) := by
  have l := m i
  rw [h] at l
  cases e : g i with
  | none => rw [e] at l; exact False.elim (l trivial)
  | some y =>
    rw [e] at l
    exact ⟨y,rfl,(T y x).elim (fun k => False.elim (l k)) (fun k => k.imp Eq.symm id)⟩

theorem reflects (T : Tri s) (S : Tr s) (G : MapOn c s g)
    (m : ∀ i, ¬ Option.lt s (g i) (f i))
    (hu : Ren f u a) (hv : Ren g v b) (h : Less r s b a) : Less r c v u := by
  induction hu generalizing v b with
  | nil => cases h
  | @cons l i x u a e p ih =>
    cases hv with
    | nil => exact .nil
    | @cons d j y v b k q =>
      obtain ⟨z,Z,C⟩ := raiseAt T m e
      have R := G k Z
      cases h with
      | rel h =>
        cases h with
        | left _ _ h => exact .rel (.left _ _ h)
        | right _ h =>
          exact .rel (.right _ (R.1.mp (C.elim (fun E => E ▸ h) (S h))))
      | cons h =>
        cases C with
        | inl a =>
          have eq := R.2.mp a
          subst j
          exact .cons (ih q h)
        | inr a => exact .rel (.right _ (R.1.mp a))

def image (U : Word A I → Prop) (c : I → I → Prop) (s : X → X → Prop)
    (a : Word A X) :=
  ∃ (u : Subtype U) (f : I → Option X), MapOn c s f ∧ Ren f u.val a

def order (U : Word A I → Prop) (r : A → A → Prop) (c : I → I → Prop)
    (x y : Subtype U) := Less r c x.val y.val

theorem path {Y : Type} {l : Y → Y → Prop} (W : ¬ WellFounded l) :
    ∃ h : Nat → Y, ∀ n, l (h (n+1)) (h n) := by
  let Bad := {x : Y // ¬ Acc l x}
  have start : Nonempty Bad := by
    apply Classical.byContradiction
    exact fun no => W ⟨fun x => Classical.byContradiction fun b => no ⟨⟨x,b⟩⟩⟩
  have step (x : Bad) : ∃ y : Bad, l y.val x.val := by
    apply Classical.byContradiction
    intro no
    exact x.property (.intro _ fun y h => Classical.byContradiction fun b => no ⟨⟨y,b⟩,h⟩)
  let z : Nat → Bad := Nat.rec (Classical.choice start) (fun _ x => Classical.choose (step x))
  exact ⟨fun n => (z n).val,fun n => Classical.choose_spec (step (z n))⟩

theorem noPath {Y : Type} {l : Y → Y → Prop} (W : WellFounded l)
    (f : Nat → Y) (d : ∀ n, l (f (n+1)) (f n)) : False := by
  have never y : ∀ i, y ≠ f i := by
    induction y using W.induction with
    | h y ih =>
      rintro i rfl
      exact ih _ (d i) (i+1) rfl
  exact never _ 0 rfl

theorem later {Y : Type} {l : Y → Y → Prop} (t : Tr l) (f : Nat → Y)
    (d : ∀ n, l (f (n+1)) (f n)) {i j : Nat} (e : i < j) : l (f j) (f i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst i; exact d _
    exact t (d _) (ih (by omega))

open BM4FiniteThinning
variable {U : Word A I → Prop}

theorem preservation (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (W : WellFounded (order U r c))
    (S : Tr s) (T : Tri s) (V : WellFounded s) :
    WellFounded (order (image U c s) r s) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,h⟩ := path bad
  let w (i) := Classical.choose (z i).property
  let p (i) := Classical.choose (Classical.choose_spec (z i).property)
  have a (i) : MapOn c s (p i) ∧ Ren (p i) (w i).val (z i).val :=
    Classical.choose_spec (Classical.choose_spec (z i).property)
  obtain ⟨d,D,m⟩ := vectors (optionWF V) xs cover p
  apply noPath W (fun i => w (d i))
  intro i
  exact reflects T S (a _).1 (m i (i+1) (Nat.lt_succ_self i)) (a _).2 (a _).2
    (later (l:=Less r s) (trans (r:=r) (s:=s) R S) (fun n => (z n).val) h (D i (i+1) (Nat.lt_succ_self i)))

theorem identity (c : I → I → Prop) (x : Subtype U) : image U c c x.val := by
  refine ⟨x,some,?_,?_⟩
  · rintro i j t u h k
    cases h; cases k
    exact ⟨Iff.rfl,Iff.rfl⟩
  · generalize x.val = l
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons rfl ih

theorem recover (W : WellFounded (order (image U c c) r c)) :
    WellFounded (order U r c) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,h⟩ := path bad
  exact noPath W (fun i => ⟨(z i).val,identity c (z i)⟩) h

theorem equivalence (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (C : Tr c) (T : Tri c) (V : WellFounded c) :
    WellFounded (order U r c) ↔
      ∀ (X : Type) (s : X → X → Prop), Tr s → Tri s → WellFounded s →
        WellFounded (order (image U c s) r s) :=
  ⟨fun h _ _ => preservation xs cover R h,fun h => recover (h I c C T V)⟩


section embeddings
variable {Y : Type} {t : Y → Y → Prop}
variable (e : X → Y)

structure Emb (s : X → X → Prop) (t : Y → Y → Prop) : Prop where
  inj : Function.Injective e
  cmp : ∀ {x y}, t (e x) (e y) ↔ s x y

def change (w : Word A X) : Word A Y := w.map fun p => (p.1,e p.2)

theorem composition {Z : Type} (d : Y → Z) (w : Word A X) :
    change d (change e w) = change (d ∘ e) w := by
  simp [change,Function.comp_def]

theorem compareChange (E : Emb e s t) :
    Less r t (change e a) (change e b) ↔ Less r s a b := by
  induction a generalizing b with
  | nil => cases b <;> constructor <;> intro h <;> first | cases h; done | exact .nil
  | cons p a ih =>
    cases b with
    | nil => constructor <;> intro h <;> cases h
    | cons q b =>
      obtain ⟨d,x⟩ := p
      obtain ⟨k,y⟩ := q
      simp only [change,List.map_cons] at *
      constructor
      · intro h
        have split {x y : A × Y} {l m : Word A Y} (u : Less r t (x::l) (y::m)) :
            Prod.Lex r t x y ∨ (x = y ∧ Less r t l m) := by
          cases u with
          | rel g => exact .inl g
          | cons g => exact .inr ⟨rfl,g⟩
        rcases split h with g|⟨g,u⟩
        · cases g with
          | left _ _ j => exact .rel (.left _ _ j)
          | right _ j => exact .rel (.right _ (E.cmp.mp j))
        · obtain ⟨rfl,hxy⟩ := Prod.mk.inj g
          obtain rfl := E.inj hxy
          exact .cons (ih.mp u)
      · intro h
        cases h with
        | rel g =>
          cases g with
          | left _ _ j => exact .rel (.left _ _ j)
          | right _ j => exact .rel (.right _ (E.cmp.mpr j))
        | cons g => exact .cons (ih.mpr g)

open Classical in
noncomputable def back (z : Option Y) : Option X :=
  if h : ∃ x, z = some (e x) then some (choose h) else none

theorem backIff (E : Emb e s t) {z x} :
    back e z = some x ↔ z = some (e x) := by
  unfold back
  split
  · rename_i h
    have k := Classical.choose_spec h
    simp only [Option.some.injEq]
    constructor
    · intro a; rw [← a]; exact k
    · intro a
      exact E.inj (Option.some.inj (k.symm.trans a))
  · rename_i h
    exact iff_of_false (by simp) (fun j => h ⟨_,j⟩)

-- A partial inverse can be supplied explicitly for the
-- concrete syntax maps. In particular it need not decide
-- membership in the range of an arbitrary embedding.
def Decodes : Prop := ∃ b : Y → Option X, ∀ y x, b y = some x ↔ y = e x

theorem decodesId : Decodes (@id X) :=
  ⟨some,fun _ _ => by simp⟩

theorem decodesInr : Decodes (Sum.inr : X → Y ⊕ X) := by
  refine ⟨Sum.elim (fun _ => none) some,?_⟩
  rintro (y|x) a <;> simp

theorem decodesInl : Decodes (Sum.inl : X → X ⊕ Y) := by
  refine ⟨Sum.elim some (fun _ => none),?_⟩
  rintro (x|y) a <;> simp

theorem Decodes.comp {Z : Type} {e : X → Y} {d : Y → Z}
    (D : Decodes d) (B : Decodes e) : Decodes (d ∘ e) := by
  obtain ⟨u,U⟩ := D
  obtain ⟨b,B⟩ := B
  refine ⟨fun z => (u z).bind b,?_⟩
  intro z x
  simp only [Option.bind_eq_some_iff,U,B,Function.comp_apply]
  exact ⟨fun ⟨_,h,q⟩ => q ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem Decodes.sum {M N : Type} {e : X → Y} {d : M → N}
    (B : Decodes e) (D : Decodes d) : Decodes (Sum.map e d) := by
  obtain ⟨b,B⟩ := B
  obtain ⟨u,U⟩ := D
  refine ⟨Sum.elim (fun y => (b y).map Sum.inl) (fun z => (u z).map Sum.inr),?_⟩
  rintro (y|z) (x|m) <;> simp [Option.map_eq_some_iff,B,U]

theorem decodesOfEmb (E : Emb e s t) : Decodes e :=
  ⟨fun y => back e (some y),fun y x => by simp [backIff e E]⟩

theorem naturalDecoded (E : Emb e s t) (D : Decodes e) :
    image U c t (change e a) ↔ image U c s a := by
  obtain ⟨b,B⟩ := D
  have inv {z : Option Y} {x} : z.bind b = some x ↔ z = some (e x) := by
    cases z <;> simp [B]

  constructor
  · rintro ⟨w,f,F,J⟩
    refine ⟨w,fun i => (f i).bind b,?_,?_⟩
    · intro i j x y m n
      have h := F (inv.mp m) (inv.mp n)
      exact ⟨E.cmp.symm.trans h.1,⟨fun k => h.2.mp (congrArg e k),
        fun k => E.inj (h.2.mpr k)⟩⟩
    · generalize w.val = u at *
      induction a generalizing u with
      | nil => cases J; exact .nil
      | cons p a ih =>
        obtain ⟨d,x⟩ := p
        cases J with
        | cons m p => exact .cons (inv.mpr m) (ih _ p)
  · rintro ⟨w,f,F,J⟩
    refine ⟨w,fun i => (f i).map e,?_,?_⟩
    · intro i j x y m n
      obtain ⟨p,l,rfl⟩ := Option.map_eq_some_iff.mp m
      obtain ⟨q,k,rfl⟩ := Option.map_eq_some_iff.mp n
      have h := F l k
      exact ⟨E.cmp.trans h.1,⟨fun a => h.2.mp (E.inj a),
        fun a => congrArg e (h.2.mpr a)⟩⟩
    · generalize w.val = u at *
      induction J with
      | nil => exact .nil
      | cons k _ ih => exact .cons (by simp [k]) ih

theorem natural (E : Emb e s t) :
    image U c t (change e a) ↔ image U c s a :=
  naturalDecoded e E (decodesOfEmb e E)

end embeddings

#print axioms reflects
#print axioms preservation
#print axioms equivalence
#print axioms naturalDecoded
#print axioms natural
#print axioms compareChange
end BM4Relabel
