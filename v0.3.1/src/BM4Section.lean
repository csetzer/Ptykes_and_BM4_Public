import BM4Transport

/- The height recursion of the open-component rule, with an
additional free parameter sort. Only the input tables are
parameters. In particular no invariance of the guard is assumed. -/
namespace BM4Section
open BM4Transport BM4Names

structure Frame (A X B : Type) where
  tag : Nat
  old : List A
  labels : List X
  kids : List (Nat × B)

def Tree (A : Type) : Nat → Type → Type
  | 0, X => X
  | n+1, X => X ⊕ Frame A X (Tree A n (X ⊕ Nat))

abbrev Head (A : Type) (n : Nat) (X : Type) := Frame A X (Tree A n (X ⊕ Nat))

def up (g : X → Y) : X ⊕ Nat → Y ⊕ Nat := Sum.map g id

def frame (f : A → D) (g : X → Y) (k : B → C) (h : Frame A X B) : Frame D Y C :=
  ⟨h.tag,h.old.map f,h.labels.map g,h.kids.map (Prod.map id k)⟩

def act (f : A → D) : (n : Nat) → {X Y : Type} → (X → Y) → Tree A n X → Tree D n Y
  | 0, _, _, g => g
  | n+1, _, _, g => Sum.map g (frame f g (act f n (up g)))

def headMap (f : A → D) (n : Nat) (g : X → Y) : Head A n X → Head D n Y :=
  frame f g (act f n (up g))

theorem compose (f : A → D) (r : D → E) (n : Nat) (g : X → Y) (s : Y → Z)
    (x : Tree A n X) : act r n s (act f n g x) = act (r ∘ f) n (s ∘ g) x := by
  induction n generalizing X Y Z with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr h =>
      have e : up s ∘ up g = up (s ∘ g) := by funext a; cases a <;> rfl
      simp only [act,Sum.map_inr,frame,List.map_map]
      congr 2
      apply List.map_congr_left
      rintro ⟨a,b⟩ _
      simp [Prod.map,ih,e]

def place (p : Nat → Nat) : X ⊕ Nat → X ⊕ Nat := Sum.map id p

theorem commute (f : A → D) (n : Nat) (g : X → Y) (p : Nat → Nat)
    (x : Tree A n (X ⊕ Nat)) :
    act id n (place p) (act f n (up g) x) =
    act f n (up g) (act id n (place p) x) := by
  have e : place p ∘ up g = up g ∘ place p := by funext a; cases a <;> rfl
  rw [compose,compose,e]; rfl

-- All parameter data are read through a table. Matrix entries
-- involving components are supplied as functions of placements.
structure Env (A : Type) where
  info : A → Nat × Nat
  entry : A → A → Matrix → Ordering

structure Cross where
  earlier : List (List (Matrix → Ordering))
  ords : List (List Ordering)
  bodies : List (List ((Nat → Nat) → (Nat → Nat) → Ordering))

structure View where
  tag : Nat
  old : List (Nat × Nat)
  arities : List Nat
  own : Cross

structure Rules where
  check : View → Bool
  sign : View → View → Cross → Cross → Ordering

def grid (r : A → B → C) (x : List A) (y : List B) :=
  x.map fun a => y.map (r a)

def ext (c : Cmp X) := sumCmp c compare (B:=Nat)

def cross (e : Env A) (c : Cmp X) (n m : Nat)
    (recCmp : Tree A n (X ⊕ Nat) → Tree A m (X ⊕ Nat) → Ordering)
    (x : Head A n X) (y : Head A m X) : Cross :=
  ⟨grid e.entry x.old y.old,grid c x.labels y.labels,
   grid (fun a b p q => recCmp (act id n (place p) a.2)
     (act id m (place q) b.2)) x.kids y.kids⟩

def view (e : Env A) (x : Frame A X B) (own : Cross) : View :=
  ⟨x.tag,x.old.map e.info,x.kids.map Prod.fst,own⟩

def cmp (P : Rules) (e : Env A) (n m : Nat) {X : Type} (c : Cmp X)
    (x : Tree A n X) (y : Tree A m X) : Ordering :=
  match n,m,x,y with
  | 0,0,x,y => c x y
  | 0,_+1,x,.inl y => c x y
  | 0,_+1,_,.inr _ => .lt
  | _+1,0,.inl x,y => c x y
  | _+1,0,.inr _,_ => .gt
  | _+1,_+1,.inl x,.inl y => c x y
  | _+1,_+1,.inl _,.inr _ => .lt
  | _+1,_+1,.inr _,.inl _ => .gt
  | n+1,m+1,.inr x,.inr y =>
    P.sign (view e x (cross e c n n (cmp P e n n (ext c)) x x))
      (view e y (cross e c m m (cmp P e m m (ext c)) y y))
      (cross e c n m (cmp P e n m (ext c)) x y)
      (cross e c m n (cmp P e m n (ext c)) y x)
termination_by max n m
decreasing_by all_goals omega

structure Same (e : Env A) (d : Env D) (f : A → D) : Prop where
  info : ∀ a, d.info (f a) = e.info a
  entry : ∀ a b, d.entry (f a) (f b) = e.entry a b

variable {e : Env A} {d : Env D} {f : A → D}
  {c : Cmp X} {b : Cmp Y} {g : X → Y}

theorem extendMap (h : carries c b g) : carries (ext c) (ext b) (up g) := by
  intro x y
  cases x <;> cases y <;> first | rfl | exact h _ _

theorem gridMap (r : A → B → C) (s : D → E → C) (u : A → D) (v : B → E)
    (x : List A) (y : List B) (h : ∀ a b, s (u a) (v b) = r a b) :
    grid s (x.map u) (y.map v) = grid r x y := by
  simp only [grid,List.map_map]
  apply List.map_congr_left
  intro a _
  exact List.map_congr_left (fun z _ => h a z)

def stable (P : Rules) (e : Env A) (d : Env D) (f : A → D) (n m : Nat) :=
  ∀ {X Y : Type} {c : Cmp X} {b : Cmp Y} {g : X → Y}, carries c b g →
    ∀ x y, cmp P d n m b (act f n g x) (act f m g y) = cmp P e n m c x y

theorem crossMap (P : Rules) (h : Same e d f) (l : carries c b g)
    (n m : Nat) (ih : stable P e d f n m) (x : Head A n X) (y : Head A m X) :
    cross d b n m (cmp P d n m (ext b)) (headMap f n g x) (headMap f m g y) =
      cross e c n m (cmp P e n m (ext c)) x y := by
  simp only [cross,headMap,frame]
  congr 1
  · exact gridMap _ _ _ _ _ _ h.entry
  · exact gridMap _ _ _ _ _ _ l
  · apply gridMap
    intro a u
    funext p q
    simp only [Prod.map,commute]
    exact ih (extendMap l) _ _

theorem viewMap (h : Same e d f) (g : X → Y) (n : Nat) (x : Head A n X) (z : Cross) :
    view d (headMap f n g x) z = view e x z := by
  simp only [view,headMap,frame,List.map_map]
  congr 1
  exact List.map_congr_left (fun a _ => h.info a)

theorem comparison (P : Rules) (h : Same e d f) (n m : Nat) :
    stable P e d f n m := by
  intro X Y c b g l x y
  cases n with
  | zero =>
    cases m with
    | zero => rw [cmp,cmp]; exact l _ _
    | succ m => cases y <;> simp only [act,Sum.map_inl,Sum.map_inr,cmp] <;> erw [cmp] <;> try exact l _ _
  | succ n =>
    cases m with
    | zero => cases x <;> simp only [act,Sum.map_inl,Sum.map_inr,cmp] <;> erw [cmp] <;> try exact l _ _
    | succ m =>
      cases x <;> cases y <;> simp only [act,Sum.map_inl,Sum.map_inr,cmp,l _ _]
      rename_i x y
      have E (k : Nat) (x : Head A k X) :
          frame f g (act f k (up g)) x = headMap f k g x := rfl
      rw [E n x,E m y,crossMap P h l n n (comparison P h n n),
        crossMap P h l m m (comparison P h m m),
        crossMap P h l n m (comparison P h n m),
        crossMap P h l m n (comparison P h m n),viewMap h,viewMap h]
termination_by max n m
decreasing_by all_goals omega

-- A predicate on every free occurrence. Beneath each bracket
-- its own new points automatically pass the ambient test.
def skip (Q : X → Prop) : X ⊕ Nat → Prop := Sum.elim Q (fun _ => True)

def covers (R : A → Prop) : (n : Nat) → {X : Type} → (X → Prop) → Tree A n X → Prop
  | 0, _, Q, x => Q x
  | _+1, _, Q, .inl x => Q x
  | n+1, _, Q, .inr h =>
    (∀ a ∈ h.old, R a) ∧ (∀ x ∈ h.labels, Q x) ∧
    ∀ z ∈ h.kids, covers R n (skip Q) z.2

theorem covMap (f : A → D) (n : Nat) (g : X → Y) (R : D → Prop)
    (Q : Y → Prop) (x : Tree A n X) :
    covers R n Q (act f n g x) ↔ covers (R ∘ f) n (Q ∘ g) x := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr h =>
      have k : skip Q ∘ up g = skip (Q ∘ g) := by funext a; cases a <;> rfl
      simp only [act,Sum.map_inr,covers,frame,List.forall_mem_map,Prod.map,ih,k,
        Function.comp_apply]

def fullBlock (n a : Nat) (x : Tree A n (X ⊕ Nat)) :=
  covers (fun _ => True) n (Sum.elim (fun _ => True) (· < a)) x ∧
  ∀ j < a, ¬ covers (fun _ => True) n (Sum.elim (fun _ => True) (· ≠ j)) x

theorem fullMap (f : A → D) (n a : Nat) (g : X → Y) (x : Tree A n (X ⊕ Nat)) :
    fullBlock n a (act f n (up g) x) ↔ fullBlock n a x := by
  have E (Q : Nat → Prop) : Sum.elim (fun _ : Y => True) Q ∘ up g =
      Sum.elim (fun _ : X => True) Q := by funext y; cases y <;> rfl
  simp only [fullBlock,covMap,E,Function.comp_def]

def opening (P : Rules) (e : Env A) (c : Cmp X) (n : Nat)
    (x : Tree A n (X ⊕ Nat)) (h : Head A n X) :=
  cmp P e n (n+1) (ext c) x
    (act id (n+1) Sum.inl (Sum.inr h)) = .lt

def candidate (P : Rules) (e : Env A) (c : Cmp X) (n : Nat) (h : Head A n X) :=
  P.check (view e h (cross e c n n (cmp P e n n (ext c)) h h)) = true

def admitted (P : Rules) (e : Env A) : (n : Nat) → {X : Type} →
    Cmp X → Tree A n X → Prop
  | 0, _, _, _ => True
  | _+1, _, _, .inl _ => True
  | n+1, _, c, .inr h =>
    (∀ z ∈ h.kids, fullBlock n z.1 z.2 ∧ admitted P e n (ext c) z.2) ∧
    candidate P e c n h ∧ ∀ z ∈ h.kids, opening P e c n z.2 h

theorem headSquare (f : A → D) (n : Nat) (g : X → Y) (h : Head A n X) :
    act id (n+1) Sum.inl (Sum.inr (headMap f n g h)) =
    act f (n+1) (up g) (act id (n+1) Sum.inl (Sum.inr h)) := by
  change act id (n+1) (Sum.inl : Y → Y ⊕ Nat)
    (act f (n+1) g (Sum.inr h)) = _
  erw [compose,compose]
  rfl

theorem openMap (P : Rules) (u : Same e d f) (l : carries c b g)
    (n : Nat) (x : Tree A n (X ⊕ Nat)) (h : Head A n X) :
    opening P d b n (act f n (up g) x) (headMap f n g h) ↔ opening P e c n x h := by
  unfold opening
  rw [headSquare,comparison P u n (n+1) (extendMap l)]

theorem candidateMap (P : Rules) (u : Same e d f) (l : carries c b g)
    (n : Nat) (h : Head A n X) :
    candidate P d b n (headMap f n g h) ↔ candidate P e c n h := by
  unfold candidate
  rw [crossMap P u l n n (comparison P u n n),viewMap u]

theorem admission (P : Rules) (u : Same e d f) (n : Nat)
    (l : carries c b g) (x : Tree A n X) :
    admitted P d n b (act f n g x) ↔ admitted P e n c x := by
  induction n generalizing X Y with
  | zero => simp [admitted]
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr h =>
      change admitted P d (n+1) b (.inr (headMap f n g h)) ↔ _
      rw [admitted,admitted,candidateMap P u l]
      have kids : (headMap f n g h).kids = h.kids.map (Prod.map id (act f n (up g))) := rfl
      simp only [kids,List.forall_mem_map,Prod.map,id_eq,fullMap,
        ih (extendMap l),openMap P u l]


theorem splitImage (g : X → Y) : imageOf (up g) = skip (imageOf g) := by
  funext y
  apply propext
  cases y with
  | inl a =>
    constructor
    · rintro ⟨x,h⟩; cases x <;> simp [up] at h
      exact ⟨_,h⟩
    · rintro ⟨x,rfl⟩; exact ⟨.inl x,rfl⟩
  | inr i => exact iff_of_true ⟨.inr i,rfl⟩ trivial

theorem rawImage (f : A → D) (n : Nat) (g : X → Y) (y : Tree D n Y) :
    imageOf (act f n g) y ↔ covers (imageOf f) n (imageOf g) y := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih =>
    cases y with
    | inl y =>
      constructor
      · rintro ⟨x,h⟩; cases x <;> simp [act] at h
        exact ⟨_,Sum.inl.inj h⟩
      · rintro ⟨x,rfl⟩; exact ⟨.inl x,rfl⟩
    | inr h =>
      have k (z : Nat × Tree D n (Y ⊕ Nat)) :
          imageOf (Prod.map (id : Nat → Nat) (act f n (up g))) z ↔
          covers (imageOf f) n (skip (imageOf g)) z.2 := by
        rw [← splitImage,← ih]
        constructor
        · rintro ⟨x,rfl⟩; exact ⟨x.2,rfl⟩
        · rintro ⟨x,hx⟩; exact ⟨(z.1,x),by simp [Prod.map,hx]⟩
      cases h with
      | mk t a x z =>
        rw [covers]
        simp only [← k,← imageList]
        constructor
        · rintro ⟨w,hw⟩
          cases w with
          | inl => contradiction
          | inr w =>
            simp [act,frame] at hw
            have hw := Frame.mk.inj (Sum.inr.inj hw)
            exact ⟨⟨w.old,hw.2.1⟩,⟨w.labels,hw.2.2.1⟩,⟨w.kids,hw.2.2.2⟩⟩
        · rintro ⟨⟨a,rfl⟩,⟨x,rfl⟩,⟨z,rfl⟩⟩
          exact ⟨.inr ⟨t,a,x,z⟩,rfl⟩

theorem exactImage (P : Rules) (u : Same e d f) (n : Nat)
    (l : carries c b g) (y : Tree D n Y) (ok : admitted P d n b y) :
    (∃ x, admitted P e n c x ∧ act f n g x = y) ↔
      covers (imageOf f) n (imageOf g) y := by
  rw [← rawImage]
  constructor
  · rintro ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩; exact ⟨x,(admission P u n l x).mp ok,rfl⟩


-- J_i has the earlier symbols and ordinal labels as parameters.
-- The ordinal argument of U_{i+1} is the admitted part of L_i.
def prior (p : Family S X) : Env (S ⊕ X) where
  info
    | .inl a => (2 * p.gen a,p.tab.arity a)
    | .inr x => (2 * p.block x + 1,0)
  entry
    | .inl a, .inl a' => p.tab.entry a a'
    | .inr x, .inr x' => fun _ => p.ord x x'
    | .inl _, .inr _ => fun _ => .lt
    | .inr _, .inl _ => fun _ => .gt

variable {p : Family S X} {q : Family T Y} {F : S → T} {G : X → Y}

theorem priorMap (h : Emb p q F G) :
    Same (prior p) (prior q) (Sum.map F G) := by
  constructor
  · intro a; cases a <;> simp [prior,h.incl.ar,h.colour,h.tag]
  · intro x y
    funext M
    cases x <;> cases y <;> first | rfl | exact h.incl.cmp _ _ _ | exact h.ord _ _

abbrev Point (p : Family S X) (i : Nat) := {l : Low S X // lowOk p i l}
def pointMap (h : Emb p q F G) (i : Nat) (x : Point p i) : Point q i :=
  ⟨liftApp F G x.val,(lowReflect h i x.val).mpr x.property⟩
def pointCmp (p : Family S X) (i : Nat) : Cmp (Point p i) :=
  fun x y => lowCmp p x.val y.val

theorem pointOrder (h : Emb p q F G) (i : Nat) :
    carries (pointCmp p i) (pointCmp q i) (pointMap h i) :=
  fun x y => lowMap h x.val y.val

def priorReq (F : S → T) (G : X → Y) : T ⊕ Y → Prop :=
  Sum.elim (imageOf F) (imageOf G)

def pointReq (F : S → T) (G : X → Y) (q : Family T Y) (i : Nat) (l : Point q i) :=
  imageOf F l.val.sym ∧ ∀ x ∈ l.val.vals, imageOf G x

theorem priorImage (F : S → T) (G : X → Y) :
    imageOf (Sum.map F G) = priorReq F G := by
  funext a
  apply propext
  cases a with
  | inl t =>
    constructor
    · rintro ⟨x,h⟩; cases x <;> simp at h
      exact ⟨_,h⟩
    · rintro ⟨s,rfl⟩; exact ⟨.inl s,rfl⟩
  | inr y =>
    constructor
    · rintro ⟨x,h⟩; cases x <;> simp at h
      exact ⟨_,h⟩
    · rintro ⟨x,rfl⟩; exact ⟨.inr x,rfl⟩

theorem pointImage (h : Emb p q F G) (i : Nat) :
    imageOf (pointMap h i) = pointReq F G q i := by
  funext l
  apply propext
  unfold pointReq
  rw [← lowImage h i l.val l.property]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,e⟩; exact ⟨⟨x,hx⟩,Subtype.ext e⟩

abbrev Section (p : Family S X) (i n : Nat) := Tree (S ⊕ X) n (Point p i)
def valid (P : Rules) (p : Family S X) (i n : Nat) :=
  admitted P (prior p) n (pointCmp p i)

def transport (h : Emb p q F G) (i n : Nat) :=
  act (Sum.map F G) n (pointMap h i)

theorem sectionAdmission (P : Rules) (h : Emb p q F G) (i n : Nat) (x : Section p i n) :
    valid P q i n (transport h i n x) ↔ valid P p i n x :=
  admission P (priorMap h) n (pointOrder h i) x

theorem sectionComparison (P : Rules) (h : Emb p q F G) (i n m : Nat)
    (x : Section p i n) (y : Section p i m) :
    cmp P (prior q) n m (pointCmp q i) (transport h i n x) (transport h i m y) =
      cmp P (prior p) n m (pointCmp p i) x y :=
  comparison P (priorMap h) n m (pointOrder h i) x y

theorem sectionImage (P : Rules) (h : Emb p q F G) (i n : Nat)
    (y : Section q i n) (ok : valid P q i n y) :
    (∃ x, valid P p i n x ∧ transport h i n x = y) ↔
      covers (priorReq F G) n (pointReq F G q i) y := by
  rw [← priorImage,← pointImage h]
  exact exactImage P (priorMap h) n (pointOrder h i) y ok

-- One opening suffices. The placements need only be read on
-- the finitely many indices in scope. Here they are extended
-- to increasing self maps of the final copy of Nat.
theorem identical (e : Env A) : Same e e id :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem placement (c : Cmp X) (p : Nat → Nat)
    (hp : carries compare compare p) :
    carries (ext c) (ext c) (place p) := by
  intro x y
  cases x <;> cases y <;> first | rfl | exact hp _ _

theorem fixedHead (n : Nat) (p : Nat → Nat) (h : Head A n X) :
    act id (n+1) (place p) (act id (n+1) Sum.inl (Sum.inr h)) =
    act id (n+1) Sum.inl (Sum.inr h) := by
  erw [compose]
  rfl

theorem oneOpening (P : Rules) (e : Env A) (c : Cmp X) (n : Nat)
    (x : Tree A n (X ⊕ Nat)) (h : Head A n X)
    (p : Nat → Nat) (hp : carries compare compare p) :
    opening P e c n (act id n (place p) x) h ↔ opening P e c n x h := by
  have E := comparison P (identical e) n (n+1) (placement c p hp)
    x (act id (n+1) Sum.inl (Sum.inr h))
  rw [fixedHead] at E
  unfold opening
  rw [E]

-- Realize a finite, strictly increasing list by such a map.
-- The tail is continued in unit steps from the last used value.
def completeMap (a : Nat) (v : Nat → Nat) (j : Nat) :=
  if j < a then v j else if a = 0 then j else v (a-1) + (j+1-a)

theorem completeStrict (a : Nat) (v : Nat → Nat)
    (h : ∀ i j, i < j → j < a → v i < v j) :
    carries compare compare (completeMap a v) := by
  have k (i j : Nat) (lt : i < j) : completeMap a v i < completeMap a v j := by
    unfold completeMap
    by_cases hj : j < a
    · simp [hj,show i < a by omega,h i j lt hj]
    by_cases hi : i < a
    · have h' : v i ≤ v (a-1) := by
        by_cases e : i = a-1
        · simp [e]
        · exact Nat.le_of_lt (h i (a-1) (by omega) (by omega))
      simp only [ite_eq_left hi,ite_eq_right hj,ite_eq_right (show a ≠ 0 by omega)]
      omega
    · simp only [ite_eq_right hi,ite_eq_right hj]; split <;> omega
  intro i j
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · rw [Nat.compare_eq_lt.mpr l,Nat.compare_eq_lt.mpr (k i j l)]
  · simp
  · rw [Nat.compare_eq_gt.mpr l,Nat.compare_eq_gt.mpr (k j i l)]

theorem actCongr (f : A → D) (n : Nat) (g r : X → Y) (Q : X → Prop)
    (x : Tree A n X) (hx : covers (fun _ => True) n Q x)
    (e : ∀ a, Q a → g a = r a) : act f n g x = act f n r x := by
  induction n generalizing X Y with
  | zero => exact e x hx
  | succ n ih =>
    cases x with
    | inl a => exact congrArg Sum.inl (e a hx)
    | inr h =>
      rw [covers] at hx
      simp only [act,Sum.map_inr,frame]
      have l : h.labels.map g = h.labels.map r :=
        List.map_congr_left (fun a ha => e a (hx.2.1 a ha))
      rw [l]
      congr 2
      apply List.map_congr_left
      intro z hz
      have u : ∀ a, skip Q a → up g a = up r a := by
        intro a ha
        cases a with
        | inl a => exact congrArg Sum.inl (e a ha)
        | inr _ => rfl
      simp only [Prod.map,ih _ _ _ _ (hx.2.2 z hz) u]

theorem finiteOpening (P : Rules) (e : Env A) (c : Cmp X) (n a : Nat)
    (x : Tree A n (X ⊕ Nat)) (h : Head A n X) (hx : fullBlock n a x)
    (v : Nat → Nat) (iv : ∀ i j, i < j → j < a → v i < v j) :
    opening P e c n (act id n (place v) x) h ↔ opening P e c n x h := by
  have E : act id n (place v) x = act id n (place (completeMap a v)) x := by
    apply actCongr _ _ _ _ _ _ hx.1
    intro z hz
    cases z with
    | inl => rfl
    | inr j =>
      change j < a at hz
      simp [place,completeMap,hz]
  rw [E,oneOpening P e c n x h _ (completeStrict a v iv)]

-- Padding the common height bound. A label stays a label.
def pad (A : Type) : (n : Nat) → {X : Type} → Tree A n X → Tree A (n+1) X
  | 0, _, x => .inl x
  | _+1, _, .inl x => .inl x
  | n+1, _, .inr h => .inr (frame id id (pad A n) h)

theorem padAct (f : A → D) (n : Nat) (g : X → Y) (x : Tree A n X) :
    act f (n+1) g (pad A n x) = pad D n (act f n g x) := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr h =>
      simp only [act,pad,Sum.map_inr,frame,List.map_id,List.map_map]
      congr 2
      apply List.map_congr_left
      intro z _
      exact congrArg (Prod.mk z.1) (ih (up g) z.2)

theorem padCovers (R : A → Prop) (n : Nat) (Q : X → Prop) (x : Tree A n X) :
    covers R (n+1) Q (pad A n x) ↔ covers R n Q x := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr h =>
      simp only [pad,frame,covers,List.map_id,List.forall_mem_map,Prod.map,ih]

def padHead (A : Type) (n : Nat) {X : Type} : Head A n X → Head A (n+1) X :=
  frame id id (pad A n)

theorem padView (e : Env A) (n : Nat) (h : Head A n X) (z : Cross) :
    view e (padHead A n h) z = view e h z := by
  simp only [view,padHead,frame,List.map_id,List.map_map]
  rfl

def invariant (P : Rules) (e : Env A) (n m : Nat) :=
  ∀ {X : Type} (c : Cmp X) x y,
    cmp P e (n+1) (m+1) c (pad A n x) (pad A m y) = cmp P e n m c x y

theorem padCross (P : Rules) (e : Env A) (c : Cmp X)
    (n m : Nat) (ih : invariant P e n m) (x : Head A n X) (y : Head A m X) :
    cross e c (n+1) (m+1) (cmp P e (n+1) (m+1) (ext c))
      (padHead A n x) (padHead A m y) =
      cross e c n m (cmp P e n m (ext c)) x y := by
  simp only [cross,padHead,frame,List.map_id]
  congr 1
  apply gridMap
  intro a u
  funext p q
  simp only [Prod.map,padAct]
  exact ih _ _ _

theorem padComparison (P : Rules) (e : Env A) (n m : Nat) :
    invariant P e n m := by
  intro X c x y
  cases n with
  | zero =>
    cases m with
    | zero => simp only [pad,cmp] <;> erw [cmp]
    | succ m => cases y <;> simp only [pad,cmp] <;> erw [cmp]
  | succ n =>
    cases m with
    | zero => cases x <;> simp only [pad,cmp] <;> erw [cmp]
    | succ m =>
      cases x <;> cases y <;> simp only [pad,cmp]
      rename_i x y
      have E (k : Nat) (x : Head A k X) :
          frame id id (pad A k) x = padHead A k x := rfl
      rw [E n x,E m y,padCross P e c n n (padComparison P e n n),
        padCross P e c m m (padComparison P e m m),
        padCross P e c n m (padComparison P e n m),
        padCross P e c m n (padComparison P e m n),padView,padView]
termination_by max n m
decreasing_by all_goals omega

theorem padOpening (P : Rules) (e : Env A) (c : Cmp X) (n : Nat)
    (x : Tree A n (X ⊕ Nat)) (h : Head A n X) :
    opening P e c (n+1) (pad A n x) (padHead A n h) ↔ opening P e c n x h := by
  unfold opening
  have E : (Sum.inr (padHead A n h) : Tree A (n+2) X) =
      pad A (n+1) (Sum.inr h) := rfl
  erw [E,padAct,padComparison P e n (n+1)]

theorem padAdmission (P : Rules) (e : Env A) (n : Nat) (c : Cmp X) (x : Tree A n X) :
    admitted P e (n+1) c (pad A n x) ↔ admitted P e n c x := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr h =>
      change admitted P e (n+2) c (.inr (padHead A n h)) ↔ _
      rw [admitted,admitted]
      have kids : (padHead A n h).kids = h.kids.map (Prod.map id (pad A n)) := rfl
      simp only [candidate,kids,List.forall_mem_map,Prod.map,id_eq,
        fullBlock,padCovers,ih,padOpening,padCross P e c n n (padComparison P e n n),
        padView]

-- The one-entry cases of Example 2.4. Tag 0 is a singleton
-- ordinal list. Tag 1 is a single generator application.
-- For zero or one argument the two labels determine the ranks.
namespace Example
def emptyEnv : Env Unit := ⟨fun _ => (0,0), fun _ _ _ => .eq⟩
def first (c : Cross) := (c.ords.headD []).headD .eq

def sample : Rules where
  check v := decide ((v.tag = 0 ∧ v.arities = [] ∧ v.own.ords.length = 1) ∨
    (v.tag = 1 ∧ v.arities = [v.own.ords.length] ∧ v.own.ords.length ≤ 1))
  sign v w xy _ :=
    if v.tag = 0 then if w.tag = 0 then first xy else .lt
    else if w.tag = 0 then .gt
    else match xy.bodies with
    | (f::_)::_ => f (fun _ => if first xy == .gt then 1 else 0)
                      (fun _ => if first xy == .lt then 1 else 0)
    | _ => .eq

def label (x : X) : Tree Unit 1 X := .inr ⟨0,[],[x],[]⟩
def unary (x : X) : Tree Unit 2 X :=
  .inr ⟨1,[],[x],[(1,label (.inr 0))]⟩
def closed (a : X) : Tree Unit 2 X :=
  .inr ⟨1,[],[],[(0,label (.inl a))]⟩

theorem unaryOK (x : Nat) : admitted sample emptyEnv 2 compare (unary x) := by
  simp [unary,label,admitted,fullBlock,covers,opening,candidate,view,cross,
    sample,act,frame,grid,cmp]

theorem closedOK (a : Nat) : admitted sample emptyEnv 2 compare (closed a) := by
  simp [closed,label,admitted,fullBlock,covers,opening,candidate,view,cross,
    sample,act,frame,grid,cmp]

theorem fresh (a x : Nat) :
    cmp sample emptyEnv 2 2 compare (closed a) (unary x) = .lt := by
  simp [closed,unary,label,cmp,sample,view,cross,grid,act,frame,first,place,ext,sumCmp]

theorem original (a x : Nat) (h : x < a) :
    cmp sample emptyEnv 1 1 compare (label a) (label x) = .gt := by
  simp [label,cmp,sample,view,cross,grid,first,Nat.compare_eq_gt.mpr h]

theorem sameSymbol (x y : Nat) (h : x < y) :
    cmp sample emptyEnv 2 2 compare (unary x) (unary y) = .lt := by
  simp [unary,label,cmp,sample,view,cross,grid,act,frame,first,place,ext,sumCmp,
    Nat.compare_eq_lt.mpr h]
  decide

-- Example 2.5. Tag 0 is s, tag 1 the last point b.
def lastRule : Rules where
  check v := decide (v.own.ords = [] ∧
    ((v.tag = 0 ∧ v.arities = [0]) ∨ (v.tag = 1 ∧ v.arities = [])))
  sign v w xy _ :=
    if v.tag = 0 ∧ w.tag = 0 then
      match xy.bodies with
      | (f::_)::_ => f id id
      | _ => .eq
    else compare v.tag w.tag

def lastPoint : Tree Unit 1 X := .inr ⟨1,[],[],[]⟩
def successor : Head Unit 1 Nat := ⟨0,[],[],[(0,lastPoint)]⟩
theorem fails :
    admitted lastRule emptyEnv 1 (ext (compare (α:=Nat))) lastPoint ∧
    candidate lastRule emptyEnv compare 1 successor ∧
    ¬ admitted lastRule emptyEnv 2 compare (.inr successor) := by
  simp [admitted,candidate,lastRule,lastPoint,successor,view,grid,cross,
    fullBlock,covers,opening,act,frame,cmp]
  decide
end Example

#print axioms comparison
#print axioms openMap
#print axioms admission
#print axioms exactImage
#print axioms sectionAdmission
#print axioms sectionComparison
#print axioms sectionImage
#print axioms finiteOpening
#print axioms padComparison
#print axioms padAdmission
#print axioms Example.unaryOK
#print axioms Example.closedOK
#print axioms Example.fresh
#print axioms Example.original
#print axioms Example.sameSymbol
#print axioms Example.fails
end BM4Section
