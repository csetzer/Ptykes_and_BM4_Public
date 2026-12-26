import BM4Rise

/- Finite transport. The two maps need only preserve the signs
on the names actually used, including cross comparisons. -/
namespace BM4Transport
open Std BM4Names BM4Rise BM4Scan BM4CutWitness

abbrev MapK := Key → Key
def preserves (f : MapK) (s : List Key) :=
  ∀ x ∈ s, ∀ y ∈ s, compare (f x) (f y) = compare x y

theorem restrict {f : MapK} {s : List Key} (h : preserves f s)
    (t : List Key) (m : ∀ x ∈ t, x ∈ s) : preserves f t :=
  fun x hx y hy => h x (m x hx) y (m y hy)

theorem reflects {f : MapK} {s : List Key} (h : preserves f s)
    {x y : Key} (hx : x ∈ s) (hy : y ∈ s) : f x = f y ↔ x = y := by
  rw [← LawfulEqOrd.compare_eq_iff_eq,h x hx y hy,LawfulEqOrd.compare_eq_iff_eq]

theorem pairMap {f : MapK} {s : List Key}
    (R : Key → Key → Prop) (e : ∀ x ∈ s, ∀ y ∈ s, R (f x) (f y) ↔ R x y) :
    (s.map f).Pairwise R ↔ s.Pairwise R := by

  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons,List.pairwise_cons,List.mem_map]
    rw [ih (fun a ha b hb => e a (by simp [ha]) b (by simp [hb]))]
    simp only [forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    exact and_congr_left' (forall_congr' fun y => forall_congr' fun hy =>
      e x (by simp) y (by simp [hy]))

theorem admissible {f : MapK} {s : List Key} (h : preserves f s) :
    ((s.map f).Nodup ↔ s.Nodup) ∧
    ((s.map f).Pairwise (fun a b => leKey a b = true) ↔
      s.Pairwise (fun a b => leKey a b = true)) := by
  constructor
  · exact pairMap (f:=f) (s:=s) (· ≠ ·) (fun _ hx _ hy => not_congr (reflects h hx hy))
  · exact pairMap (f:=f) (s:=s) _ (fun x hx y hy => by simp [leKey,h x hx y hy])

theorem enumerateKeys {f : MapK} {s : List Key} (h : preserves f s) :
    places (s.map f) = (places s).map f := by
  have k := admissible (restrict h (places s) (fun x => (places_mem x s).mp))
  refine List.Perm.eq_of_pairwise (fun a b _ _ => anti a b) (sorted _)
    (k.2.mpr (sorted _)) ?_
  rw [List.perm_ext_iff_of_nodup (places_nd _) (k.1.mpr (places_nd _))]
  simp

theorem index {f : MapK} {s : List Key} (h : preserves f s)
    (nd : s.Nodup) (x : Key) (hx : x ∈ s) : (s.map f).idxOf (f x) = s.idxOf x := by
  have i := List.idxOf_lt_length_iff.mpr hx
  have k := List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem (f:=f) hx)
  have j : s.idxOf x < (s.map f).length := by simpa using i
  apply ((admissible h).1.mpr nd).getElem_inj (hi:=k) (hj:=j) |>.mp
  rw [List.getElem_idxOf,List.getElem_map,List.getElem_idxOf]

def old : Cell α → Option Key
  | .old _ x => some x
  | _ => none

def free (s : List (Cell α)) := s.filterMap old

def rename (f : MapK) : Cell α → Cell α
  | .old d x => .old d (f x)
  | .slot d x => .slot d x
  | .node d m j => .node d m j

def move (f : MapK) (s : Symbol) : Symbol :=
  ⟨s.arity,s.code.map (rename f)⟩

def act (f g : MapK) (w : Body) := w.map (rename f ∘ change g)

theorem freeAct (f g : MapK) (w : Body) :
    free (act f g w) = (free w).map f := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp_all [List.filterMap_cons,act,free,old,rename,change]

theorem argsAct (f g : MapK) (w : Body) :
    args (act f g w) = (args w).map g := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp_all [List.filterMap_cons,act,args,arg,rename,change]

theorem abstraction (f g : MapK) (w : Body) (h : preserves g (args w)) :
    abstractBody (act f g w) = move f (abstractBody w) ∧
    tuple (act f g w) = (tuple w).map g := by
  have e : tuple (act f g w) = (tuple w).map g := by
    unfold tuple
    rw [argsAct,enumerateKeys h]
  refine ⟨?_,e⟩
  simp only [abstractBody,move,e,List.length_map,Symbol.mk.injEq,true_and]
  unfold act
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro c hc
  cases c with
  | old | node => rfl
  | slot d x =>
    have k := restrict h (tuple w) (fun y => (places_mem y _).mp)
    have hx : x ∈ tuple w := (places_mem x _).mpr ((memArg w x).mpr ⟨d,hc⟩)
    simp [change,rename,index k (places_nd _) x hx]

theorem signs (f : MapK) (C D : α → α → Ordering) (a b : List (Cell α))
    (hf : preserves f (free a ++ free b))
    (hg : ∀ x ∈ args a, ∀ y ∈ args b, C x y = D x y) :
    List.compareLex (sign C) (a.map (rename f)) (b.map (rename f)) =
      List.compareLex (sign D) a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons c a ih =>
    cases b with
    | nil => rfl
    | cons d b =>
      rw [List.map_cons,List.map_cons,List.compareLex_cons_cons,List.compareLex_cons_cons]
      have inc (x : Cell α) (s : List (Cell α)) (p : Cell α → Option Key) :
          ∀ y ∈ s.filterMap p, y ∈ (x::s).filterMap p := by
        intro y hy
        rw [List.filterMap_cons]; split <;> simp [hy]
      have sub : preserves f (free a ++ free b) := by
        apply restrict hf
        intro x hx
        rw [List.mem_append] at *
        exact hx.imp (inc c a old x) (inc d b old x)
      have ag (x : Cell α) (s : List (Cell α)) : ∀ y ∈ args s, y ∈ args (x::s) := by
        intro y hy
        obtain ⟨k,hk⟩ := (memArg s y).mp hy
        exact (memArg _ _).mpr ⟨k,by simp [hk]⟩
      rw [ih b sub (fun x hx y hy => hg x (ag c a x hx) y (ag d b y hy))]
      have e : sign C (rename f c) (rename f d) = sign D c d := by
        cases c <;> cases d <;> try rfl
        · rename_i i x j y
          simp [sign,payload,rename,dep,hf x (by simp [free,old]) y (by simp [free,old])]
        · rename_i i x j y
          simp [sign,payload,rename,dep,hg x (by simp [args,arg]) y (by simp [args,arg])]
      rw [e]

theorem guard (f : MapK) (s t : Symbol)
    (h : preserves f (free s.code ++ free t.code)) :
    passes (move f s) (move f t) = passes s t := by
  unfold passes reads move
  simp only
  rw [signs f _ _ _ _ h (by intros; rfl)]

def shift (f g : MapK) (x : Call) : Call :=
  ⟨move f x.head,x.values.map g⟩

def ready (x : Call) := ∀ i ∈ args x.head.code, i < x.values.length

theorem callTable (f g : MapK) (x y : Call) (hx : ready x) (hy : ready y)
    (hf : preserves f (free x.head.code ++ free y.head.code))
    (hg : preserves g (x.values ++ y.values)) :
    compareCalls (shift f g x) (shift f g y) = compareCalls x y := by
  unfold compareCalls reads shift move
  simp only
  apply signs f _ _ _ _ hf
  intro i hi j hj
  have a := hx i hi
  have b := hy j hj
  have e := hg x.values[i] (List.mem_append_left _ (List.getElem_mem a))
    y.values[j] (List.mem_append_right _ (List.getElem_mem b))
  simpa [joint,atKey,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] using e

theorem substitution (f g : MapK) (x : Call) (hx : ready x) :
    instantiate (shift f g x).head (shift f g x).values =
      act f g (instantiate x.head x.values) := by
  simp only [instantiate,shift,move,act,List.map_map]
  apply List.map_congr_left
  intro c hc
  cases c with
  | old | node => rfl
  | slot d i =>
    have h := hx i ((memArg _ _).mpr ⟨d,hc⟩)
    simp [rename,change,atKey,List.getElem?_eq_getElem h]

variable {w : Word} {strict : Bool}

theorem isReady (good : accepted w strict = true)
    (a b v : Nat) (h : a ≤ b) (hv : v < w.length)
    (step : level w v = b ∨ level w v = b+1) :
    ready (localCall w a b v) := by
  rw [localExact good a b v h hv step]
  exact fun i hi => (full _ i).mp hi

theorem relocated {z : Word} {mode : Bool}
    (good : accepted w strict = true) (other : accepted z mode = true)
    (a b c v j : Nat) (h : a ≤ b) (k : a ≤ c)
    (hv : v < w.length) (hj : j < z.length)
    (l : level w v = b ∨ level w v = b+1)
    (r : level z j = c ∨ level z j = c+1)
    (f g : MapK)
    (hf : preserves f (free (localCall w a b v).head.code ++
      free (localCall z a c j).head.code))
    (hg : preserves g ((localCall w a b v).values ++ (localCall z a c j).values)) :
    compareCalls (shift f g (localCall w a b v)) (shift f g (localCall z a c j)) =
      compare (read w v true false) (read z j true false) := by
  rw [callTable f g _ _ (isReady good a b v h hv l) (isReady other a c j k hj r) hf hg]
  exact assembledSign good other a b c v j h k hv hj l r

theorem transportedGuards (good : accepted w strict = true)
    (u : Nat) (hu : u < w.length) (f : MapK)
    (hf : ∀ v, reports w u (children w u) v →
      preserves f (free (atCaller w u v).head.code ++ free (atCaller w u u).head.code))
    (s : Symbol) (used : s ∈ support (level w) (colour w)
      (fun v => move f (atCaller w u v).head) u (children w u)) :
    passes s (move f (atCaller w u u).head) = true := by
  have a := complete good u hu
  obtain ⟨v,hv,rfl⟩ := (intervalSupport _ _ _ _ a.shape a.fits s).mp used
  rw [guard _ _ _ (hf v hv)]
  exact allGuards good u hu _ ((intervalSupport _ _ _ _ a.shape a.fits _).mpr ⟨v,hv,rfl⟩)

-- The full comparison table of two symbols, including matrices
-- other than the one at the present evaluation.
theorem allMatrices (f : MapK) (s t : Symbol)
    (h : preserves f (free s.code ++ free t.code)) (M : Matrix) :
    reads (move f s) (move f t) M = reads s t M :=
  signs f _ _ _ _ h (by intros; rfl)

def imageOf (f : α → β) (y : β) := ∃ x, f x = y

theorem imageList (f : α → β) (l : List β) :
    imageOf (List.map f) l ↔ ∀ y ∈ l, imageOf f y := by
  constructor
  · rintro ⟨xs,rfl⟩ y hy
    obtain ⟨x,_,e⟩ := List.mem_map.mp hy
    exact ⟨x,e⟩
  · induction l with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons y ys ih =>
      intro h
      obtain ⟨x,rfl⟩ := h y (by simp)
      obtain ⟨xs,rfl⟩ := ih (fun z hz => h z (by simp [hz]))
      exact ⟨x::xs,rfl⟩

theorem imageMove (f : MapK) (s : Symbol) :
    imageOf (move f) s ↔ ∀ k ∈ free s.code, imageOf f k := by
  constructor
  · rintro ⟨t,rfl⟩ k hk
    obtain ⟨c,hc,e⟩ := List.mem_filterMap.mp hk
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    cases d <;> simp [rename,old] at e
    exact ⟨_,e⟩
  · intro h
    have lift : imageOf (List.map (rename f)) s.code := by
      apply (imageList _ _).mpr
      intro c hc
      cases c with
      | old d x =>
        obtain ⟨y,rfl⟩ := h x (List.mem_filterMap.mpr ⟨_,hc,rfl⟩)
        exact ⟨.old d y,rfl⟩
      | slot d j => exact ⟨.slot d j,rfl⟩
      | node d m t => exact ⟨.node d m t,rfl⟩
    obtain ⟨code,e⟩ := lift
    exact ⟨⟨s.arity,code⟩,by simp [move,e]⟩

theorem imageCall (f g : MapK) (x : Call) :
    imageOf (shift f g) x ↔
      (∀ k ∈ free x.head.code, imageOf f k) ∧
      (∀ k ∈ x.values, imageOf g k) := by
  rw [← imageMove,← imageList]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.head,rfl⟩,⟨y.values,rfl⟩⟩
  · rintro ⟨⟨s,hs⟩,⟨v,hv⟩⟩
    exact ⟨⟨s,v⟩,by simp [shift,hs,hv]⟩

theorem naturalCompile (f : α → β) (m t : Nat → Nat) (i : Nat)
    (name : Nat → α) (k : Nat → Bool) (s : Forest) :
    BM4Scan.rename f (compile m t i name k s) = compile m t i (f ∘ name) k s := by
  induction s generalizing k with
  | nil => rfl
  | node v cs rs hc hr =>
    by_cases h : k (m v) = true <;> by_cases l : i < t v <;>
      by_cases e : t v = i <;> simp [compile,BM4Scan.rename,h,l,e,hc,hr]

-- Exact lifting for the projected calls. A reported occurrence
-- is decorated with its actual arguments as well as its symbol.
def calls (w : Word) (u : Nat) :=
  compile (level w) (colour w) (colour w u) (atCaller w u)
    (fun l => decide (level w u ≤ l)) (children w u)

theorem liftCalls (good : accepted w strict = true) (u : Nat) (hu : u < w.length)
    (f g : MapK) :
    imageOf (BM4Scan.rename (shift f g)) (calls w u) ↔
      ∀ v, reports w u (children w u) v →
      (∀ k ∈ free (atCaller w u v).head.code, imageOf f k) ∧
      (∀ k ∈ (atCaller w u v).values, imageOf g k) := by
  have a := complete good u hu
  unfold imageOf calls
  rw [liftIff _ _ _ _ _ a.shape a.fits]
  exact forall_congr' fun v => forall_congr' fun _ => imageCall f g _

-- Independent generator inputs. A symbol includes its summand
-- tag. In a sum, compare different tags by their indices.
structure Tables (S : Type) where
  arity : S → Nat
  entry : S → S → Matrix → Ordering

structure App (S A : Type) where
  sym : S
  vals : List A

abbrev Cmp (A : Type) := A → A → Ordering
def carries (c : Cmp A) (d : Cmp B) (g : A → B) :=
  ∀ x y, d (g x) (g y) = c x y

structure Includes (s : Tables S) (t : Tables T) (f : S → T) : Prop where
  ar : ∀ x, t.arity (f x) = s.arity x
  cmp : ∀ x y m, t.entry (f x) (f y) m = s.entry x y m

def entryAt (xs ys : List A) : Place → Option A
  | .inl i => xs[i]?
  | .inr i => ys[i]?

-- Out-of-domain entries are padded uniformly.
def diagramOf (c : Cmp A) (xs ys : List A) : Matrix := fun p q =>
  match entryAt xs ys p, entryAt xs ys q with
  | some a, some b => c a b
  | _, _ => .eq

def evalCmp (t : Tables S) (c : Cmp A) : Cmp (App S A) :=
  fun x y => t.entry x.sym y.sym (diagramOf c x.vals y.vals)

def okApp (t : Tables S) (c : Cmp A) (x : App S A) :=
  x.vals.length = t.arity x.sym ∧ x.vals.Pairwise (fun a b => c a b = .lt)

def liftApp (f : S → T) (g : A → B) (x : App S A) : App T B :=
  ⟨f x.sym,x.vals.map g⟩

variable {s : Tables S} {t : Tables T} {c : Cmp A} {d : Cmp B}
  {f : S → T} {g : A → B}

theorem matrixMap (e : carries c d g) (xs ys : List A) :
    diagramOf d (xs.map g) (ys.map g) = diagramOf c xs ys := by
  have h (p : Place) : entryAt (xs.map g) (ys.map g) p =
      (entryAt xs ys p).map g := by cases p <;> simp [entryAt]
  funext p q
  simp only [diagramOf,h]
  cases entryAt xs ys p <;> cases entryAt xs ys q <;> simp [e _ _]

theorem evalMap (i : Includes s t f) (e : carries c d g) :
    carries (evalCmp s c) (evalCmp t d) (liftApp f g) := by
  intro x y
  simp only [evalCmp,liftApp,matrixMap e,i.cmp]

theorem reflectsApp (i : Includes s t f) (e : carries c d g) (x : App S A) :
    okApp t d (liftApp f g x) ↔ okApp s c x := by
  simp only [okApp,liftApp,List.length_map,i.ar,List.pairwise_map,e _ _]

theorem appImage (f : S → T) (g : A → B) (x : App T B) :
    imageOf (liftApp f g) x ↔ imageOf f x.sym ∧ ∀ y ∈ x.vals, imageOf g y := by
  rw [← imageList]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.sym,rfl⟩,⟨y.vals,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨v,hv⟩⟩
    exact ⟨⟨a,v⟩,by simp [liftApp,ha,hv]⟩

theorem admittedImage (i : Includes s t f) (e : carries c d g) (x : App T B)
    (ok : okApp t d x) :
    (∃ y, okApp s c y ∧ liftApp f g y = x) ↔
      imageOf f x.sym ∧ ∀ a ∈ x.vals, imageOf g a := by
  rw [← appImage]
  constructor
  · rintro ⟨y,_,rfl⟩; exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩; exact ⟨y,(reflectsApp i e y).mp ok,rfl⟩

-- The L and H calculation. X and S carry summand indices.
-- Only tags j<l≤i of X are allowed as arguments at colour j.
structure Family (S X : Type) where
  tab : Tables S
  ord : Cmp X
  gen : S → Nat
  block : X → Nat

abbrev Low (S X : Type) := App S X
abbrev High (S X : Type) := App S (X ⊕ Low S X)

def sumCmp (c : Cmp A) (d : Cmp B) : Cmp (A ⊕ B)
  | .inl x, .inl y => c x y
  | .inl _, .inr _ => .lt
  | .inr _, .inl _ => .gt
  | .inr x, .inr y => d x y

def lowCmp (p : Family S X) := evalCmp p.tab p.ord
def highArgs (p : Family S X) := sumCmp p.ord (lowCmp p)
def highCmp (p : Family S X) := evalCmp p.tab (highArgs p)
def later (p : Family S X) (i : Nat) (s : S) (x : X) :=
  p.gen s < p.block x ∧ p.block x ≤ i

def lowOk (p : Family S X) (i : Nat) (x : Low S X) :=
  p.gen x.sym ≤ i ∧ okApp p.tab p.ord x ∧ ∀ z ∈ x.vals, later p i x.sym z

def argOk (p : Family S X) (i : Nat) (s : S) : X ⊕ Low S X → Prop
  | .inl x => later p i s x
  | .inr x => lowOk p i x

def highOk (p : Family S X) (i : Nat) (x : High S X) :=
  p.gen x.sym ≤ i ∧ okApp p.tab (highArgs p) x ∧ ∀ z ∈ x.vals, argOk p i x.sym z

structure Emb (p : Family S X) (q : Family T Y) (F : S → T) (G : X → Y) : Prop where
  incl : Includes p.tab q.tab F
  ord : carries p.ord q.ord G
  colour : ∀ s, q.gen (F s) = p.gen s
  tag : ∀ x, q.block (G x) = p.block x

variable {p : Family S X} {q : Family T Y} {F : S → T} {G : X → Y}

def raiseArgs (F : S → T) (G : X → Y) := Sum.map G (liftApp F G)
def raiseHigh (F : S → T) (G : X → Y) := liftApp F (raiseArgs F G)

theorem lowMap (h : Emb p q F G) :
    carries (lowCmp p) (lowCmp q) (liftApp F G) := evalMap h.incl h.ord

theorem lowReflect (h : Emb p q F G) (i : Nat) (x : Low S X) :
    lowOk q i (liftApp F G x) ↔ lowOk p i x := by
  unfold lowOk
  rw [reflectsApp h.incl h.ord]
  simp [liftApp,later,h.tag,h.colour]

theorem argMap (h : Emb p q F G) :
    carries (highArgs p) (highArgs q) (raiseArgs F G) := by
  intro x y
  cases x <;> cases y <;> first | rfl | exact h.ord _ _ | exact lowMap h _ _

theorem highMap (h : Emb p q F G) :
    carries (highCmp p) (highCmp q) (raiseHigh F G) := evalMap h.incl (argMap h)

theorem highReflect (h : Emb p q F G) (i : Nat) (x : High S X) :
    highOk q i (raiseHigh F G x) ↔ highOk p i x := by
  have a (z : X ⊕ Low S X) :
      argOk q i (F x.sym) (raiseArgs F G z) ↔ argOk p i x.sym z := by
    cases z with
    | inl y => simp [raiseArgs,argOk,later,h.colour,h.tag]
    | inr y => exact lowReflect h i y
  unfold highOk raiseHigh
  rw [reflectsApp h.incl (argMap h)]
  simp [liftApp,h.colour,a]

def needs (F : S → T) (G : X → Y) : Y ⊕ Low T Y → Prop
  | .inl y => imageOf G y
  | .inr l => imageOf F l.sym ∧ ∀ y ∈ l.vals, imageOf G y

theorem argImage (F : S → T) (G : X → Y) (z : Y ⊕ Low T Y) :
    imageOf (raiseArgs F G) z ↔ needs F G z := by
  cases z with
  | inl y =>
    constructor
    · rintro ⟨x,h⟩; cases x <;> simp [raiseArgs] at h
      exact ⟨_,h⟩
    · rintro ⟨x,rfl⟩; exact ⟨.inl x,rfl⟩
  | inr l =>
    rw [needs,← appImage]
    constructor
    · rintro ⟨x,h⟩; cases x <;> simp [raiseArgs] at h
      exact ⟨_,h⟩
    · rintro ⟨x,rfl⟩; exact ⟨.inr x,rfl⟩

theorem highImage (h : Emb p q F G) (i : Nat) (y : High T Y) (ok : highOk q i y) :
    (∃ x, highOk p i x ∧ raiseHigh F G x = y) ↔
      imageOf F y.sym ∧ ∀ z ∈ y.vals, needs F G z := by
  simp only [← argImage,← appImage]
  constructor
  · rintro ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩; exact ⟨x,(highReflect h i x).mp ok,rfl⟩

-- A J record projected onto its earlier generator symbols,
-- old ordinal names and the newly supplied L parameters.
abbrev FreeName (S X : Type) := S ⊕ (X ⊕ Low S X)
def under (F : S → T) (G : X → Y) := Sum.map F (raiseArgs F G)
def required (F : S → T) (G : X → Y) : FreeName T Y → Prop
  | .inl s => imageOf F s
  | .inr z => needs F G z

theorem underImage (F : S → T) (G : X → Y) (r : Record (FreeName T Y)) :
    imageOf (BM4Scan.rename (under F G)) r ↔
      ∀ a ∈ uses r, required F G a := by
  unfold imageOf
  rw [BM4Scan.image]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  cases a with
  | inl s =>
    constructor
    · rintro ⟨x,h⟩; cases x <;> simp [under] at h
      exact ⟨_,h⟩
    · rintro ⟨x,rfl⟩; exact ⟨.inl x,rfl⟩
  | inr z =>
    rw [required,← argImage]
    constructor
    · rintro ⟨x,h⟩; cases x <;> simp [under] at h
      exact ⟨_,h⟩
    · rintro ⟨x,rfl⟩; exact ⟨.inr x,rfl⟩

-- Connect the independent-table interface to the concrete
-- sections. A local set of old points suffices for all entries.
def sectionTable : Tables Symbol := ⟨Symbol.arity,reads⟩
def within (xs : List Key) := {s : Symbol // ∀ x ∈ free s.code, x ∈ xs}

def restricted (xs : List Key) : Tables (within xs) :=
  ⟨fun s => s.val.arity, fun s t => reads s.val t.val⟩

theorem sectionMap (xs : List Key) (f : MapK) (h : preserves f xs) :
    Includes (restricted xs) sectionTable (fun s => move f s.val) := by
  constructor
  · intro s; rfl
  · intro s t m
    apply allMatrices
    apply restrict h
    intro x hx
    exact (List.mem_append.mp hx).elim (s.property x) (t.property x)

def application (x : Call) : App Symbol Key := ⟨x.head,x.values⟩

theorem bridge (x y : Call) (hx : ready x) (hy : ready y) :
    evalCmp sectionTable compare (application x) (application y) = compareCalls x y := by
  unfold evalCmp sectionTable application compareCalls reads
  simp only
  apply onLists
  intro i hi j hj
  simp [diagramOf,entryAt,joint,atKey,List.getElem?_eq_getElem (hx i hi),
    List.getElem?_eq_getElem (hy j hj)]

theorem callOk (good : accepted w strict = true)
    (a b v : Nat) (h : a ≤ b) (hv : v < w.length)
    (step : level w v = b ∨ level w v = b+1) :
    okApp sectionTable compare (application (localCall w a b v)) := by
  rw [localExact good a b v h hv step]
  refine ⟨rfl,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  exact increasing _ i j hi hj lt

-- Even singleton lists require cross entries. The old name
-- map is immaterial here: the head consists of one slot.
def single (x : Key) : Call := ⟨⟨1,[.slot 0 0]⟩,[x]⟩
def flipKey (k : Key) : Key := if k = [[0]] then [[1]] else [[0]]
theorem separateFails :
    preserves flipKey [[ [0] ]] ∧ preserves flipKey [[ [1] ]] ∧
    compareCalls (single [[0]]) (single [[1]]) = .lt ∧
    compareCalls (shift id flipKey (single [[0]]))
      (shift id flipKey (single [[1]])) = .gt := by
  refine ⟨?_,?_,by decide,by decide⟩ <;> simp [preserves]


theorem lowImage (h : Emb p q F G) (i : Nat) (y : Low T Y) (ok : lowOk q i y) :
    (∃ x, lowOk p i x ∧ liftApp F G x = y) ↔
      imageOf F y.sym ∧ ∀ z ∈ y.vals, imageOf G z := by
  rw [← appImage]
  constructor
  · rintro ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩; exact ⟨x,(lowReflect h i x).mp ok,rfl⟩

-- Relabel the interior keys independently at each level.
-- Their level tags are structural data for changing the cut.
def onKey (ρ : Nat → MapK) : MapK
  | [m]::x => [m]::ρ m x
  | x => x

def onRaw (ρ : Nat → MapK) : Raw → Raw
  | .exit d m x => .exit d m (ρ m x)
  | .node d m j => .node d m j

theorem onClass (ρ : Nat → MapK) (a : Nat) (r : RawBody) :
    (r.map (onRaw ρ)).map (classify a) =
      act (onKey ρ) (onKey ρ) (r.map (classify a)) := by
  simp only [act,List.map_map]
  apply List.map_congr_left
  intro c _
  cases c with
  | node => rfl
  | exit d m x => by_cases l : m < a <;> simp [onRaw,classify,l,rename,change,onKey]

theorem atCut (ρ : Nat → MapK) (a : Nat) (r : RawBody)
    (h : preserves (onKey ρ) (names a r)) :
    symbol a (r.map (onRaw ρ)) = move (onKey ρ) (symbol a r) ∧
    names a (r.map (onRaw ρ)) = (names a r).map (onKey ρ) := by
  unfold symbol names
  rw [onClass]
  exact abstraction _ _ _ (restrict h _ (fun x => (places_mem x _).mpr))

theorem changeCut (ρ : Nat → MapK) (a b : Nat) (le : a ≤ b) (r : RawBody)
    (h : preserves (onKey ρ) (names a r)) :
    extend a (move (onKey ρ) (symbol b r)) =
      move (onKey ρ) (extend a (symbol b r)) ∧
    earlier a (move (onKey ρ) (symbol b r)) =
      (earlier a (symbol b r)).map (onKey ρ) := by
  have hb := restrict h (names b r) (by
    intro x hx
    rw [splitTuple a b le r]
    exact List.mem_append_right _ hx)
  obtain ⟨sa,na⟩ := atCut ρ a r h
  obtain ⟨sb,nb⟩ := atCut ρ b r hb
  rw [← sb,staged a b le,staged a b le,sa]
  rw [splitTuple a b le,splitTuple a b le,List.map_append,nb] at na
  exact ⟨rfl,List.append_cancel_right na⟩

-- A sign-preserving map on the used singleton can still
-- move an old point across a cut if level tags are erased.
def oneStop : RawBody := [.exit 0 0 []]
def pushUp (_ : Key) : Key := [[1]]
theorem crossing :
    preserves pushUp (free (symbol 2 oneStop).code) ∧
    (extend 1 (move pushUp (symbol 2 oneStop))).arity = 1 ∧
    (move pushUp (extend 1 (symbol 2 oneStop))).arity = 0 := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  change preserves pushUp [[[0]]]
  simp [preserves]

#print axioms abstraction
#print axioms allMatrices
#print axioms substitution
#print axioms relocated
#print axioms transportedGuards
#print axioms liftCalls
#print axioms naturalCompile
#print axioms admittedImage
#print axioms lowMap
#print axioms lowReflect
#print axioms lowImage
#print axioms highMap
#print axioms highReflect
#print axioms highImage
#print axioms underImage
#print axioms sectionMap
#print axioms bridge
#print axioms callOk
#print axioms changeCut
#print axioms separateFails
#print axioms crossing
end BM4Transport
