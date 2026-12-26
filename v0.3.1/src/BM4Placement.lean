import BM4Last

/- Finite joint placements for open bodies. Only the relative
order of the two tuples matters, including all overlaps. -/
namespace BM4Placement
open BM4Section BM4Transport BM4Last BM4Names

abbrev MapN := Nat → Nat
abbrev Plan := MapN × MapN

def takeFirst (u : MapN) : MapN
  | 0 => 0
  | i+1 => u i + 1

def skipFirst (u : MapN) : MapN := fun i => u i + 1

def left (p : Plan) : Plan := (takeFirst p.1,skipFirst p.2)
def right (p : Plan) : Plan := (skipFirst p.1,takeFirst p.2)
def both (p : Plan) : Plan := (takeFirst p.1,takeFirst p.2)

-- When both sides are nonempty the least class occurs on
-- the left, the right, or both. Empty sides require no queries.
def plans : Nat → Nat → List Plan
  | 0,_ => [(id,id)]
  | _+1,0 => [(id,id)]
  | a+1,b+1 => (plans a (b+1)).map left ++
      (plans (a+1) b).map right ++ (plans a b).map both
termination_by a b => a+b

theorem takeInc {a : Nat} {u : MapN} (h : inc a u) :
    inc (a+1) (takeFirst u) := by
  intro i j ij hj
  cases i <;> cases j <;> simp only [takeFirst] <;> first | omega |
    exact Nat.succ_lt_succ (h _ _ (by omega) (by omega))

theorem skipInc {a : Nat} {u : MapN} (h : inc a u) :
    inc a (skipFirst u) := fun i j l k => Nat.succ_lt_succ (h i j l k)

theorem legalPlans (a b : Nat) (p : Plan) (hp : p ∈ plans a b) :
    inc a p.1 ∧ inc b p.2 := by
  match a,b with
  | 0,b | _+1,0 =>
    rw [plans,List.mem_singleton] at hp
    subst p
    exact ⟨fun _ _ h _ => h,fun _ _ h _ => h⟩
  | a+1,b+1 =>
    rw [plans] at hp
    simp only [List.mem_append,List.mem_map] at hp
    rcases hp with ((⟨q,h,rfl⟩|⟨q,h,rfl⟩)|⟨q,h,rfl⟩)
    · obtain ⟨l,r⟩ := legalPlans a (b+1) q h
      exact ⟨takeInc l,skipInc r⟩
    · obtain ⟨l,r⟩ := legalPlans (a+1) b q h
      exact ⟨skipInc l,takeInc r⟩
    · obtain ⟨l,r⟩ := legalPlans a b q h
      exact ⟨takeInc l,takeInc r⟩
termination_by a+b

def agrees (a : Nat) (u f p : MapN) := ∀ i < a, u i = f (p i)

def shiftDown (m : Nat) (u : MapN) : MapN := fun i => u i - (m+1)
def tail (u : MapN) : MapN := fun i => u (i+1)

theorem upper {a m : Nat} {u : MapN} (h : inc (a+1) u) (l : m < u 0) :
    ∀ i < a+1, m < u i := by
  intro i hi
  by_cases z : i = 0
  · simpa [z] using l
  exact Nat.lt_trans l (h 0 i (by omega) hi)

theorem tailInc {a : Nat} {u : MapN} (h : inc (a+1) u) : inc a (tail u) :=
  fun i j ij hj => h (i+1) (j+1) (by omega) (by omega)
theorem tailAbove {a m : Nat} {u : MapN} (h : inc (a+1) u) (l : m = u 0) :
    ∀ i < a, m < tail u i := by
  intro i hi
  rw [l]
  exact h 0 (i+1) (by omega) (by omega)

theorem lowerInc {a m : Nat} {u : MapN} (h : inc a u) (l : ∀ i < a, m < u i) :
    inc a (shiftDown m u) := by
  intro i j ij hj
  have := h i j ij hj
  have := l i (by omega)
  unfold shiftDown
  omega

def expand (m : Nat) (f : MapN) : MapN
  | 0 => m
  | i+1 => m+1+f i

theorem expandStrict (m : Nat) {f : MapN} (h : carries compare compare f) :
    carries compare compare (expand m f) := by
  have k (i j : Nat) (ij : i < j) : expand m f i < expand m f j := by
    cases i <;> cases j <;> simp only [expand] <;> try omega
    rename_i i j
    have := Nat.compare_eq_lt.mp ((h i j).trans (Nat.compare_eq_lt.mpr (by omega)))
    omega
  intro i j
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · rw [Nat.compare_eq_lt.mpr l,Nat.compare_eq_lt.mpr (k i j l)]
  · simp
  · rw [Nat.compare_eq_gt.mpr l,Nat.compare_eq_gt.mpr (k j i l)]

theorem unshift {m a : Nat} {u f p : MapN} (l : ∀ i < a, m < u i)
    (e : agrees a (shiftDown m u) f p) : agrees a u (expand m f) (skipFirst p) := by
  intro i hi
  have := l i hi
  have E := e i hi
  simp only [shiftDown] at E
  simp only [skipFirst,expand]
  omega

theorem uncons {m a : Nat} {u f p : MapN} (h : inc (a+1) u) (l : m = u 0)
    (e : agrees a (shiftDown m (tail u)) f p) :
    agrees (a+1) u (expand m f) (takeFirst p) := by
  intro i hi
  cases i with
  | zero => exact l.symm
  | succ i => exact unshift (tailAbove h l) e i (by omega)

theorem factor (a b : Nat) (u v : MapN) (hu : inc a u) (hv : inc b v) :
    ∃ p ∈ plans a b, ∃ f : MapN, carries compare compare f ∧
      agrees a u f p.1 ∧ agrees b v f p.2 := by
  match a,b with
  | 0,b =>
    exact ⟨(id,id),by rw [plans];simp,completeMap b v,completeStrict b v hv,
      fun i hi => by omega,fun i hi => by simp [completeMap,hi]⟩
  | a+1,0 =>
    exact ⟨(id,id),by rw [plans];simp,completeMap (a+1) u,completeStrict _ u hu,
      fun i hi => by simp [completeMap,hi],fun i hi => by omega⟩
  | a+1,b+1 =>
    rcases Nat.lt_trichotomy (u 0) (v 0) with l|l|l
    · obtain ⟨p,hp,f,hf,x,y⟩ := factor a (b+1) _ _
        (lowerInc (tailInc hu) (tailAbove hu rfl)) (lowerInc hv (upper hv l))
      refine ⟨left p,?_,expand (u 0) f,expandStrict _ hf,uncons hu rfl x,
        unshift (upper hv l) y⟩
      rw [plans]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))
    · obtain ⟨p,hp,f,hf,x,y⟩ := factor a b _ _
        (lowerInc (tailInc hu) (tailAbove hu rfl)) (lowerInc (tailInc hv) (tailAbove hv l))
      refine ⟨both p,?_,expand (u 0) f,expandStrict _ hf,uncons hu rfl x,uncons hv l y⟩
      rw [plans]
      exact List.mem_append_right _ (List.mem_map_of_mem hp)
    · obtain ⟨p,hp,f,hf,x,y⟩ := factor (a+1) b _ _
        (lowerInc hu (upper hu l)) (lowerInc (tailInc hv) (tailAbove hv rfl))
      refine ⟨right p,?_,expand (v 0) f,expandStrict _ hf,
        unshift (upper hu l) x,uncons hv rfl y⟩
      rw [plans]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp))
termination_by a+b

def mat (u v : MapN) : Matrix := fun k l =>
  compare (Sum.elim u v k) (Sum.elim u v l)

def small (s : Symbol) := ∀ i ∈ args s.code, i < s.arity

theorem readFactor {s t : Symbol} (hs : small s) (ht : small t)
    {u v f p q : MapN} (h : carries compare compare f)
    (l : agrees s.arity u f p) (r : agrees t.arity v f q) :
    reads s t (mat u v) = reads s t (mat p q) := by
  apply onLists
  intro i hi j hj
  simp only [mat,Sum.elim_inl,Sum.elim_inr,l i (hs i hi),r j (ht j hj),h _ _]

variable {A X : Type} {n m : Nat}

def bound (a : Nat) (x : Tree A n (X ⊕ Nat)) :=
  covers (fun _ => True) n (Sum.elim (fun _ => True) (· < a)) x

theorem substitute {a : Nat} {x : Tree A n (X ⊕ Nat)} (hx : bound a x)
    {u f p : MapN} (e : agrees a u f p) :
    act id n (place u) x = act id n (place f) (act id n (place p) x) := by
  rw [compose]
  apply actCongr id _ _ _ _ _ hx
  intro z hz
  cases z with
  | inl => rfl
  | inr i => exact congrArg Sum.inr (e i hz)

def bodySign (P : Rules) (e : Env A) (c : Cmp X) (x : Tree A n (X ⊕ Nat))
    (y : Tree A m (X ⊕ Nat)) (u v : MapN) :=
  cmp P e n m (ext c) (act id n (place u) x) (act id m (place v) y)

theorem bodyFactor (P : Rules) (e : Env A) (c : Cmp X)
    {a b : Nat} {x : Tree A n (X ⊕ Nat)} {y : Tree A m (X ⊕ Nat)}
    (hx : bound a x) (hy : bound b y)
    {u v f p q : MapN} (h : carries compare compare f)
    (l : agrees a u f p) (r : agrees b v f q) :
    bodySign P e c x y u v = bodySign P e c x y p q := by
  unfold bodySign
  rw [substitute hx l,substitute hy r]
  exact BM4Section.comparison P (identical e) n m (placement c f h) _ _

-- Bound checks ignore the variables bound by inner brackets.
def under : (n : Nat) → {Y : Type} → (Y → Bool) → Tree A n Y → Bool
  | 0,_,p,x => p x
  | _+1,_,p,.inl x => p x
  | k+1,_,p,.inr h => h.labels.all p &&
    h.kids.all (fun z => under k (Sum.elim p (fun _ => true)) z.2)

theorem underIff (n : Nat) (p : X → Bool) (x : Tree A n X) :
    under n p x = true ↔ covers (fun _ => True) n (fun z => p z = true) x := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl => rfl
    | inr h =>
      have k : (fun z => Sum.elim p (fun _ : Nat => true) z = true) =
          skip (fun z => p z = true) := by
        funext z; cases z <;> simp [skip]
      simp only [under,covers,Bool.and_eq_true,List.all_eq_true,ih,k]
      simp

def inScope (a : Nat) (x : Tree A n (X ⊕ Nat)) :=
  under n (Sum.elim (fun _ => true) (fun i => decide (i < a))) x

theorem scopeIff (a : Nat) (x : Tree A n (X ⊕ Nat)) :
    inScope a x = true ↔ bound a x := by
  have E : (fun z => Sum.elim (fun _ : X => true) (fun i => decide (i < a)) z = true) =
      Sum.elim (fun _ : X => True) (· < a) := by
    funext z; cases z <;> simp
  rw [inScope,underIff,bound,E]

def slots (s : Symbol) := (args s.code).all (fun i => decide (i < s.arity))
theorem slotsIff (s : Symbol) : slots s = true ↔ small s := by
  simp [slots,small]

def test (P : Rules) (e : Env A) (c : Cmp X) (x : Tree A n (X ⊕ Nat))
    (y : Tree A m (X ⊕ Nat)) (s t : Symbol) :=
  slots s && slots t && inScope s.arity x && inScope t.arity y &&
    (plans s.arity t.arity).all (fun z =>
      bodySign P e c x y z.1 z.2 == reads s t (mat z.1 z.2))

def correct (P : Rules) (e : Env A) (c : Cmp X) (x : Tree A n (X ⊕ Nat))
    (y : Tree A m (X ⊕ Nat)) (s t : Symbol) :=
  ∀ u v, inc s.arity u → inc t.arity v →
    bodySign P e c x y u v = reads s t (mat u v)

theorem testIff (P : Rules) (e : Env A) (c : Cmp X) (x : Tree A n (X ⊕ Nat))
    (y : Tree A m (X ⊕ Nat)) (s t : Symbol) :
    test P e c x y s t = true ↔ small s ∧ small t ∧ bound s.arity x ∧
      bound t.arity y ∧ correct P e c x y s t := by
  simp only [test,Bool.and_eq_true,slotsIff,scopeIff,List.all_eq_true,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨hs,ht,hx,hy,h⟩
    refine ⟨hs,ht,hx,hy,?_⟩
    intro u v hu hv
    obtain ⟨p,hp,f,hf,l,r⟩ := factor _ _ u v hu hv
    rw [bodyFactor P e c hx hy hf l r,readFactor hs ht hf l r,h p hp]
  · rintro ⟨hs,ht,hx,hy,h⟩
    refine ⟨hs,ht,hx,hy,fun z hz => ?_⟩
    exact h z.1 z.2 (legalPlans _ _ z hz).1 (legalPlans _ _ z hz).2

-- Form the very pair of views used by the last-colour rules.
def rectangle (P : Rules) (e : Env A) (c : Cmp X) (x : Head A n X) (y : Head A m X) :=
  cross e c n m (cmp P e n m (ext c)) x y

def pairOf (P : Rules) (e : Env A) (c : Cmp X) (x y : Head A n X) : Pair :=
  ⟨view e x (rectangle P e c x x),view e y (rectangle P e c y y),
    rectangle P e c x y,rectangle P e c y x⟩

def row (x y : Head A n X) (a : Bool) := if a then y else x

theorem gridLookup (f : B → C → D) (xs : List B) (ys : List C)
    (i j : Nat) (d : D) (hi : i < xs.length) (hj : j < ys.length) :
    lookup (grid f xs ys) i j d = f xs[i] ys[j] := by
  simp [grid,lookup,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]

theorem actualEntry (P : Rules) (e : Env A) (c : Cmp X) (x y : Head A n X)
    (a b : Bool) (i j : Nat) (hi : i < (row x y a).kids.length)
    (hj : j < (row x y b).kids.length) :
    lookup (rect (pairOf P e c x y) a b).bodies i j (fun _ _ => .eq) =
    bodySign P e c (row x y a).kids[i].2 (row x y b).kids[j].2 := by
  have E : rect (pairOf P e c x y) a b =
      rectangle P e c (row x y a) (row x y b) := by cases a <;> cases b <;> rfl
  rw [E]
  simp only [rectangle,cross]
  rw [gridLookup _ _ _ _ _ _ hi hj]
  rfl

-- All four rectangles, including a symbol compared with itself.
def batch (P : Rules) (e : Env A) (c : Cmp X) (x y : Head A n X) (name : Ref → Symbol) :=
  [false,true].all fun a => [false,true].all fun b =>
    let l := (row x y a).kids
    let r := (row x y b).kids
    l.zipIdx.all fun i => r.zipIdx.all fun j =>
      test P e c i.1.2 j.1.2 (name (a,.inr i.2)) (name (b,.inr j.2))

theorem checked (P : Rules) (e : Env A) (c : Cmp X) (x y : Head A n X) (name : Ref → Symbol)
    (ok : batch P e c x y name = true) (a b : Bool) (i j : Nat)
    (hi : i < (row x y a).kids.length) (hj : j < (row x y b).kids.length) :
    correct P e c (row x y a).kids[i].2 (row x y b).kids[j].2
      (name (a,.inr i)) (name (b,.inr j)) := by
  simp only [batch,List.all_eq_true] at ok
  have mem {B : Type} (l : List B) (k : Nat) (h : k < l.length) : (l[k],k) ∈ l.zipIdx := by
    exact List.mem_iff_getElem?.mpr ⟨k,by simp [List.getElem?_eq_getElem h]⟩
  have z := ok a (by cases a <;> simp) b (by cases b <;> simp)
    _ (mem _ i hi) _ (mem _ j hj)
  exact ((testIff _ _ _ _ _ _ _).mp z).2.2.2.2

-- The inherited inputs are still parameters. No component
-- comparison hypothesis belongs to this structure.
structure Inherited (r : Nat) (w : Pair) where
  old : Ref → Key
  name : Ref → Symbol
  cut : Nat → Nat
  label : Ref → Prop
  gen : Ref → Prop
  ord : ∀ i j, label i → label j → (family r w).ord i j = compare (old i) (old j)
  earlier : ∀ a i, gen (a,.inl i) → block r w (a,.inl i) < r
  size : ∀ i, gen i → arity w i = (name i).arity
  stored : ∀ a i b j, gen (a,.inl i) → gen (b,.inl j) →
    block r w (a,.inl i) = block r w (b,.inl j) →
    ∀ xs ys, fits (name (a,.inl i)) xs → fits (name (b,.inl j)) ys →
    let M := diagramOf compare xs ys
    lookup (rect w a b).earlier i j (fun _ => .eq) M =
      reads (name (a,.inl i)) (name (b,.inl j)) M
  present : ∀ a i, gen (a,.inr i) → i < (side w a).arities.length

def supply {P : Rules} {e : Env A} {c : Cmp X} {x y : Head A n X} {r : Nat}
    (h : Inherited r (pairOf P e c x y)) (ok : batch P e c x y h.name = true) :
    Inputs r (pairOf P e c x y) where
  old := h.old
  name := h.name
  cut := h.cut
  label := h.label
  gen := h.gen
  ord := h.ord
  earlier := h.earlier
  size := h.size
  stored := h.stored
  body := by
    intro a i b j hi hj
    have len (s : Bool) : (side (pairOf P e c x y) s).arities.length =
        (row x y s).kids.length := by cases s <;> simp [side,pairOf,view,row]
    have l := h.present a i hi
    have k := h.present b j hj
    rw [len] at l k
    rw [actualEntry P e c x y a b i j l k]
    exact checked P e c x y h.name ok a b i j l k

theorem certifiedForest (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x y : Head A n X) (b : Nat) (xs ys : List Spot)
    (h : Inherited r (pairOf (rules r book) e c x y))
    (ok : batch (rules r book) e c x y h.name = true)
    (l : Together (Denotes (meaning (supply h ok)) b)
      (BM4Last.expand book (pairOf (rules r book) e c x y) false) xs)
    (k : Together (Denotes (meaning (supply h ok)) b)
      (BM4Last.expand book (pairOf (rules r book) e c x y) true) ys) :
    cmp (rules r book) e (n+1) (n+1) c (.inr x) (.inr y) = List.compareLex treeOrder xs ys := by
  rw [cmp]
  exact fromInputs (supply h ok) book b xs ys l k


-- Direct compatibility for every list of ordinal exits. The
-- layout can have other tags for larger heads. Each reference
-- points into the ordinal list of its own side.
def wire (i : Nat) : Wire := .inl (.inr i)
def entry (a : Bool) (i : Nat) : Entry Ref Ref := .inl (a,.inr i)

def leaf (A : Type) (tag : Nat) (xs : List X) : Tree A 1 X :=
  .inr ⟨tag,[],xs,[]⟩

def rowList (s : Bool) (n : Nat) := (List.range n).map (entry s)

theorem ordinalLayout (book : Book) (w : Pair) (s : Bool) (n : Nat)
    (h : book (side w s).tag = (List.range n).map wire) :
    BM4Last.expand book w s = rowList s n := by
  rw [BM4Last.expand,h,List.map_map]
  rfl

theorem rowOrder (r : Nat) (w : Pair) (xs ys : List X) (c : Cmp X)
    (h : w.lr.ords = grid c xs ys) :
    signList (family r w) (rowList false xs.length) (rowList true ys.length) =
      List.compareLex c xs ys := by
  have E (i j : Nat) (hi : i < xs.length) (hj : j < ys.length) :
      order (family r w) (entry false i) (entry true j) = c xs[i] ys[j] := by
    change (compare r r).then (lookup w.lr.ords i j .eq) = _
    rw [h,gridLookup _ _ _ _ _ _ hi hj]
    simp
  have aux (l t : List Nat) (hl : ∀ i ∈ l, i < xs.length)
      (ht : ∀ j ∈ t, j < ys.length) :
      signList (family r w) (l.map (entry false)) (t.map (entry true)) =
      List.compareLex c (l.attach.map (fun i => xs[i.val]'(hl _ i.property)))
        (t.attach.map (fun j => ys[j.val]'(ht _ j.property))) := by
    unfold signList
    induction l generalizing t with
    | nil => cases t <;> rfl
    | cons i l ih =>
      cases t with
      | nil => rfl
      | cons j t =>
        simp only [List.map_cons,List.attach_cons,List.map_map,List.compareLex_cons_cons]
        rw [E i j (hl i (by simp)) (ht j (by simp))]
        exact congrArg (Ordering.then _) (ih t (fun z hz => hl z (by simp [hz]))
          (fun z hz => ht z (by simp [hz])))
  have all (l : List X) : ∀ i ∈ List.range l.length, i < l.length :=
    fun _ => List.mem_range.mp
  have back (l : List X) :
      (List.range l.length).attach.map (fun i => l[i.val]'(all l _ i.property)) = l := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  exact (aux _ _ (all xs) (all ys)).trans (by rw [back,back])

def layout (book : Book) (tag : Nat) (xs : List X) :=
  book tag = (List.range xs.length).map wire

theorem leafOrder (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (s t : Nat) (xs ys : List X) (l : layout book s xs) (k : layout book t ys) :
    cmp (rules r book) e 1 1 c (leaf A s xs) (leaf A t ys) =
      List.compareLex c xs ys := by
  let a : Head A 0 X := ⟨s,[],xs,[]⟩
  let b : Head A 0 X := ⟨t,[],ys,[]⟩
  let w := pairOf (rules r book) e c a b
  unfold leaf
  rw [cmp]
  change signList (family r w) (BM4Last.expand book w false) (BM4Last.expand book w true) = _
  rw [ordinalLayout book w false xs.length l,ordinalLayout book w true ys.length k]
  exact rowOrder r w xs ys c rfl

-- The old names can be arbitrary ordered parameters, and
-- either list may use a retained or bound point repeatedly.
def cell (old : X → Key) : X ⊕ Nat → Cell Nat
  | .inl x => .old 1 (old x)
  | .inr j => .slot 1 j

def code (r a : Nat) (old : X → Key) (xs : List (X ⊕ Nat)) : Symbol :=
  ⟨a,.node 0 0 r :: xs.map (cell old)⟩

theorem leafReads (r a b : Nat) (old : X → Key) (c : Cmp X)
    (faithful : carries c compare old) (xs ys : List (X ⊕ Nat)) (u v : MapN) :
    reads (code r a old xs) (code r b old ys) (mat u v) =
      List.compareLex (ext c) (xs.map (place u)) (ys.map (place v)) := by
  have E (i j : X ⊕ Nat) :
      sign (fun x y => mat u v (.inl x) (.inr y)) (cell old i) (cell old j) =
        ext c (place u i) (place v j) := by
    cases i <;> cases j <;> simp [cell,sign,dep,payload,mat,place,ext,sumCmp,faithful _ _]
  have F : List.compareLex (sign (fun x y => mat u v (.inl x) (.inr y)))
      (xs.map (cell old)) (ys.map (cell old)) =
      List.compareLex (ext c) (xs.map (place u)) (ys.map (place v)) := by
    induction xs generalizing ys with
    | nil => cases ys <;> rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [List.map_cons,List.compareLex_cons_cons,E,ih]
  simp only [reads,code,List.compareLex_cons_cons,F]
  simp [sign,dep,payload]

theorem leafCorrect (r a b : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (old : X → Key) (faithful : carries c compare old)
    (s t : Nat) (xs ys : List (X ⊕ Nat)) (l : layout book s xs) (k : layout book t ys) :
    correct (rules r book) e c (leaf A s xs) (leaf A t ys)
      (code r a old xs) (code r b old ys) := by
  intro u v _ _
  rw [leafReads _ _ _ old c faithful]
  exact leafOrder r book e (ext c) s t (xs.map (place u)) (ys.map (place v))
    (by simpa [layout] using l) (by simpa [layout] using k)

-- One rise with an arbitrary returned term. The first kid is
-- [z] in a unary bracket. The second is the return in a
-- nullary bracket. Its old labels pass under the new binder.
def riseWire : Wire :=
  .inr (.inr ⟨.inr 0,[.inr ⟨.inr 1,[]⟩]⟩)

structure Config where
  r : Nat
  book : Book
  jump : Nat
  single : Nat
  jumpEq : book jump = [riseWire]
  oneEq : book single = [wire 0]

def Config.rule (K : Config) := rules K.r K.book

def unitHead (K : Config) (A : Type) (n : Nat) (x : X) : Tree A (n+1) X :=
  .inr ⟨K.single,[],[x],[]⟩

def retained (A : Type) (n : Nat) (x : Tree A n X) : Tree A n (X ⊕ Nat) :=
  act id n Sum.inl x

def wrapper (K : Config) (n : Nat) (x : Tree A (n+1) X) : Head A (n+1) X :=
  ⟨K.jump,[],[],[(1,unitHead K A n (.inr 0)),(0,retained A (n+1) x)]⟩

def rise (K : Config) (n : Nat) (x : Tree A (n+1) X) : Tree A (n+2) X :=
  .inr (wrapper K n x)

theorem unitOrder (K : Config) (e : Env A) (c : Cmp X) (n m : Nat) (x y : X) :
    cmp K.rule e (n+1) (m+1) c (unitHead K A n x) (unitHead K A m y) = c x y := by
  let a : Head A n X := ⟨K.single,[],[x],[]⟩
  let b : Head A m X := ⟨K.single,[],[y],[]⟩
  let w : Pair := ⟨view e a (rectangle K.rule e c a a),
    view e b (rectangle K.rule e c b b),rectangle K.rule e c a b,rectangle K.rule e c b a⟩
  unfold unitHead
  rw [cmp]
  change signList (family K.r w) (BM4Last.expand K.book w false)
    (BM4Last.expand K.book w true) = _
  rw [ordinalLayout K.book w false 1 K.oneEq,ordinalLayout K.book w true 1 K.oneEq]
  exact (rowOrder K.r w [x] [y] c rfl).trans (by
    rw [List.compareLex_cons_cons]; cases c x y <;> rfl)

theorem retainComm (n : Nat) (g : X → Y) (x : Tree A n X) :
    act id n (up g) (retained A n x) = retained A n (act id n g x) := by
  unfold retained
  rw [compose,compose]
  rfl

theorem riseMap (K : Config) (n : Nat) (g : X → Y) (x : Tree A (n+1) X) :
    act id (n+2) g (rise K n x) = rise K n (act id (n+1) g x) := by
  have E := retainComm (n+1) g x
  unfold rise wrapper
  rw [BM4Section.act,Sum.map_inr]
  simp only [frame,List.map_nil,List.map_cons,Prod.map,id_eq,E]
  rfl

theorem held (n : Nat) (x : Tree A n X) (u : MapN) :
    act id n (place u) (retained A n x) = retained A n x := by
  unfold retained
  rw [compose]
  rfl

theorem heldSign (P : Rules) (e : Env A) (c : Cmp X) (x : Tree A n X) (y : Tree A m X)
    (u v : MapN) :
    bodySign P e c (retained A n x) (retained A m y) u v = cmp P e n m c x y := by
  unfold bodySign
  rw [held,held]
  exact BM4Section.comparison P (identical e) n m
    (show carries c (ext c) Sum.inl from fun _ _ => rfl) x y

theorem rankOne (M : Matrix) (ll : M (.inl 0) (.inl 0) = .eq)
    (rr : M (.inr 0) (.inr 0) = .eq)
    (rev : M (.inr 0) (.inl 0) = (M (.inl 0) (.inr 0)).swap) :
    compare (rank 1 1 M (.inl 0)) (rank 1 1 M (.inr 0)) = M (.inl 0) (.inr 0) := by
  have d : domain 1 1 = [.inl 0,.inr 0] := rfl
  unfold rank
  rw [d]
  simp only [List.countP_cons,List.countP_nil,ll,rr,rev]
  cases M (.inl 0) (.inr 0) <;> decide


def returnRef (a : Bool) : Low Ref Ref := ⟨(a,.inr 1),[]⟩
def raised (a : Bool) : Entry Ref Ref :=
  .inr (.inr ⟨(a,.inr 0),[.inr (returnRef a)]⟩)

def joint (P : Rules) (e : Env A) (c : Cmp X) (x : Head A n X) (y : Head A m X) : Pair :=
  ⟨view e x (rectangle P e c x x),view e y (rectangle P e c y y),
    rectangle P e c x y,rectangle P e c y x⟩

def pairRise (K : Config) (e : Env A) (c : Cmp X) (n m : Nat)
    (x : Tree A (n+1) X) (y : Tree A (m+1) X) :=
  joint K.rule e c (wrapper K n x) (wrapper K m y)

theorem returnsOrder (K : Config) (e : Env A) (c : Cmp X) (n m : Nat)
    (x : Tree A (n+1) X) (y : Tree A (m+1) X) (w : Pair) (a b : Bool)
    (h : rect w a b = rectangle K.rule e c (wrapper K n x) (wrapper K m y)) :
    lowCmp (family K.r w) (returnRef a) (returnRef b) =
    cmp K.rule e (n+1) (m+1) c x y := by
  let k := rank (arity w (a,.inr 1)) (arity w (b,.inr 1))
    (diagramOf (family K.r w).ord [] [])
  change (compare K.r K.r).then
    (lookup (rect w a b).bodies 1 1 (fun _ _ => .eq) (k ∘ Sum.inl) (k ∘ Sum.inr)) = _
  simp only [Std.compare_self,Ordering.eq_then,h]
  exact heldSign K.rule e c x y
    (k ∘ Sum.inl) (k ∘ Sum.inr)

def riseMat (K : Config) (w : Pair) :=
  diagramOf (highArgs (family K.r w)) [.inr (returnRef false)] [.inr (returnRef true)]

theorem outerRank (K : Config) (e : Env A) (c : Cmp X) (n m : Nat)
    (x : Tree A (n+1) X) (y : Tree A (m+1) X) :
    let w := pairRise K e c n m x y
    let k := rank 1 1 (riseMat K w)
    order (family K.r w) (raised false) (raised true) =
      compare (k (.inl 0)) (k (.inr 0)) := by
  let w := pairRise K e c n m x y
  let k := rank 1 1 (riseMat K w)
  change (compare K.r K.r).then (lookup w.lr.bodies 0 0
    (fun _ _ => .eq) (k ∘ Sum.inl) (k ∘ Sum.inr)) = _
  simp only [Std.compare_self,Ordering.eq_then]
  exact unitOrder K e (ext c) n m (.inr (k (.inl 0))) (.inr (k (.inr 0)))



def coherent (P : Rules) (e : Env A) (c : Cmp X) (x : Tree A n X) (y : Tree A m X) :=
  cmp P e n n c x x = .eq ∧ cmp P e m m c y y = .eq ∧
  cmp P e m n c y x = (cmp P e n m c x y).swap

theorem jumpOrder (K : Config) (e : Env A) (c : Cmp X) (n m : Nat)
    (x : Tree A (n+1) X) (y : Tree A (m+1) X) (h : coherent K.rule e c x y) :
    cmp K.rule e (n+2) (m+2) c (rise K n x) (rise K m y) =
      cmp K.rule e (n+1) (m+1) c x y := by
  let w := pairRise K e c n m x y
  have E (a : Bool) : BM4Last.expand K.book w a = [raised a] := by
    have H : (side w a).tag = K.jump := by cases a <;> rfl
    rw [BM4Last.expand,H,K.jumpEq]
    rfl
  unfold rise
  rw [cmp]
  change signList (family K.r w) (BM4Last.expand K.book w false)
    (BM4Last.expand K.book w true) = _
  rw [E,E,signList,List.compareLex_cons_cons]
  have z := outerRank K e c n m x y
  have ll : riseMat K w (.inl 0) (.inl 0) = .eq :=
    (returnsOrder K e c n n x x w false false rfl).trans h.1
  have rr : riseMat K w (.inr 0) (.inr 0) = .eq :=
    (returnsOrder K e c m m y y w true true rfl).trans h.2.1
  have lr : riseMat K w (.inl 0) (.inr 0) = cmp K.rule e (n+1) (m+1) c x y :=
    returnsOrder K e c n m x y w false true rfl
  have rev : riseMat K w (.inr 0) (.inl 0) = (riseMat K w (.inl 0) (.inr 0)).swap := by
    rw [lr]
    exact (returnsOrder K e c m n y x w true false rfl).trans h.2.2
  rw [show order (family K.r w) (raised false) (raised true) =
      cmp K.rule e (n+1) (m+1) c x y from z.trans ((rankOne _ ll rr rev).trans lr)]
  cases cmp K.rule e (n+1) (m+1) c x y <;> rfl

def nest (K : Config) (x : Tree A 1 X) : (i : Nat) → Tree A (i+1) X
  | 0 => x
  | i+1 => rise K i (nest K x i)



theorem leafJump (K : Config) (e : Env A) (c : Cmp X) (s : Nat) (xs : List X)
    (l : layout K.book s xs) (n : Nat) (x : Tree A (n+1) X) :
    cmp K.rule e 1 (n+2) c (leaf A s xs) (rise K n x) = .lt ∧
    cmp K.rule e (n+2) 1 c (rise K n x) (leaf A s xs) = .gt := by
  let a : Head A 0 X := ⟨s,[],xs,[]⟩
  let b := wrapper K n x
  let w := joint K.rule e c a b
  let z := joint K.rule e c b a
  have E : BM4Last.expand K.book w true = [raised true] := by
    change (K.book K.jump).map _ = _
    rw [K.jumpEq]; rfl
  have F : BM4Last.expand K.book z false = [raised false] := by
    change (K.book K.jump).map _ = _
    rw [K.jumpEq]; rfl
  unfold leaf rise
  rw [cmp,cmp]
  change signList (family K.r w) (BM4Last.expand K.book w false)
    (BM4Last.expand K.book w true) = .lt ∧
    signList (family K.r z) (BM4Last.expand K.book z false) (BM4Last.expand K.book z true) = .gt
  rw [ordinalLayout K.book w false xs.length l,ordinalLayout K.book z true xs.length l,E,F]
  unfold rowList
  cases List.range xs.length <;> constructor <;> rfl

def bump : Cell Nat → Cell Nat
  | .old d x => .old (d+2) x
  | .slot d x => .slot (d+2) x
  | .node d m i => .node (d+2) m i

def outer (r : Nat) (s : Symbol) : Symbol :=
  ⟨s.arity,.node 0 0 r :: .node 1 1 r :: s.code.map bump⟩

theorem bumpSign (f : Nat → Nat → Ordering) (x y : Cell Nat) :
    sign f (bump x) (bump y) = sign f x y := by
  have add (i j : Nat) : compare (i+2) (j+2) = compare i j := by
    rcases Nat.lt_trichotomy i j with l|rfl|l
    · rw [Nat.compare_eq_lt.mpr l,Nat.compare_eq_lt.mpr (by omega)]
    · simp
    · rw [Nat.compare_eq_gt.mpr l,Nat.compare_eq_gt.mpr (by omega)]
  cases x <;> cases y <;> simp [sign,bump,dep,payload,add]

theorem outerSign (r : Nat) (s t : Symbol) (M : Matrix) :
    reads (outer r s) (outer r t) M = reads s t M := by
  have aux (f : Nat → Nat → Ordering) (xs ys : List (Cell Nat)) :
      List.compareLex (sign f) (xs.map bump) (ys.map bump) =
      List.compareLex (sign f) xs ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> rfl
    | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [List.map_cons,List.compareLex_cons_cons,bumpSign,ih]
  simp only [reads,outer,List.compareLex_cons_cons,aux]
  simp [sign,dep,payload]

theorem lexRefl (c : Cmp X) (h : ∀ x, c x x = .eq) (xs : List X) :
    List.compareLex c xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.compareLex_cons_cons,h,ih];rfl

theorem lexSwap (c : Cmp X) (h : ∀ x y, c x y = (c y x).swap) (xs ys : List X) :
    List.compareLex c xs ys = (List.compareLex c ys xs).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [List.compareLex_cons_cons,List.compareLex_cons_cons,Ordering.swap_then,h x y,ih ys]

def totalSigns (c : Cmp X) := (∀ x, c x x = .eq) ∧ ∀ x y, c x y = (c y x).swap

def tower (K : Config) (A : Type) (s : Nat) (xs : List X) (i : Nat) :=
  nest K (leaf A s xs) i

theorem towerOrder (K : Config) (e : Env A) (c : Cmp X) (hc : totalSigns c)
    (s t : Nat) (xs ys : List X) (l : layout K.book s xs) (k : layout K.book t ys)
    (i j : Nat) :
    cmp K.rule e (i+1) (j+1) c (tower K A s xs i) (tower K A t ys j) =
      (compare i j).then (List.compareLex c xs ys) := by
  match i,j with
  | 0,0 => exact leafOrder _ _ e c _ _ _ _ l k
  | 0,j+1 => exact (leafJump K e c s xs l j (tower K A t ys j)).1
  | i+1,0 => exact (leafJump K e c t ys k i (tower K A s xs i)).2
  | i+1,j+1 =>
    have h : coherent K.rule e c (tower K A s xs i) (tower K A t ys j) := by
      unfold coherent
      rw [towerOrder K e c hc s s xs xs l l i i,towerOrder K e c hc t t ys ys k k j j,
        towerOrder K e c hc t s ys xs k l j i,towerOrder K e c hc s t xs ys l k i j]
      rw [lexRefl c hc.1,lexRefl c hc.1,lexSwap c hc.2 ys xs,
        Std.OrientedOrd.eq_swap (a:=j) (b:=i),Ordering.swap_then]
      simp
    exact (jumpOrder K e c i j _ _ h).trans (by
      have u := towerOrder K e c hc s t xs ys l k i j
      rw [u]
      have z : compare (i+1) (j+1) = compare i j := by
        rcases Nat.lt_trichotomy i j with a|rfl|a
        · rw [Nat.compare_eq_lt.mpr a,Nat.compare_eq_lt.mpr (by omega)]
        · simp
        · rw [Nat.compare_eq_gt.mpr a,Nat.compare_eq_gt.mpr (by omega)]
      rw [z])
termination_by max i j
decreasing_by all_goals omega

def flatTower (r : Nat) (s : Symbol) : Nat → Symbol
  | 0 => s
  | i+1 => outer r (flatTower r s i)

theorem towerMap (K : Config) (A : Type) (g : X → Y) (s : Nat) (xs : List X) (i : Nat) :
    act id (i+1) g (tower K A s xs i) = tower K A s (xs.map g) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact (riseMap K i g _).trans (congrArg (rise K i) ih)

theorem starts (r : Nat) (old : X → Key) (a : Nat) (xs : List (X ⊕ Nat)) (s : Symbol)
    (M : Matrix) :
    reads (code r a old xs) (outer r s) M = .lt ∧
    reads (outer r s) (code r a old xs) M = .gt := by
  cases xs with
  | nil => simp [reads,code,outer,List.compareLex_cons_cons,sign,dep,payload]; constructor <;> rfl
  | cons x xs =>
    cases x <;> simp [reads,code,cell,outer,List.compareLex_cons_cons,sign,dep,payload]

theorem towerReads (r a b : Nat) (old : X → Key) (xs ys : List (X ⊕ Nat))
    (M : Matrix) (i j : Nat) :
    reads (flatTower r (code r a old xs) i) (flatTower r (code r b old ys) j) M =
      (compare i j).then (reads (code r a old xs) (code r b old ys) M) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (starts r old _ xs _ M).1
  | succ i ih =>
    cases j with
    | zero => exact (starts r old _ ys _ M).2
    | succ j =>
      rw [flatTower,flatTower,outerSign,ih]
      rcases Nat.lt_trichotomy i j with a|rfl|a
      · rw [Nat.compare_eq_lt.mpr a,Nat.compare_eq_lt.mpr (by omega)]
      · simp
      · rw [Nat.compare_eq_gt.mpr a,Nat.compare_eq_gt.mpr (by omega)]
theorem extSigns (c : Cmp X) (old : X → Key) (f : carries c compare old) :
    totalSigns (ext c) := by
  constructor
  · intro x
    cases x with
    | inl i => exact (f i i).symm.trans Std.compare_self
    | inr i => exact Std.compare_self (a:=i)
  · intro x y
    cases x <;> cases y <;> try rfl
    · rename_i i j
      change c i j = (c j i).swap
      rw [← f,← f,Std.OrientedOrd.eq_swap (a:=old i) (b:=old j)]
    · rename_i i j
      exact Std.OrientedOrd.eq_swap (a:=i) (b:=j)

theorem towerCorrect (K : Config) (e : Env A) (c : Cmp X) (old : X → Key)
    (f : carries c compare old) (a b s t : Nat) (xs ys : List (X ⊕ Nat))
    (l : layout K.book s xs) (k : layout K.book t ys) (i j : Nat) :
    correct K.rule e c (tower K A s xs i) (tower K A t ys j)
      (flatTower K.r (code K.r a old xs) i) (flatTower K.r (code K.r b old ys) j) := by
  intro u v _ _
  unfold bodySign
  rw [towerMap,towerMap,towerOrder K e (ext c) (extSigns c old f) _ _ _ _
    (by simpa [layout] using l) (by simpa [layout] using k),
    towerReads,leafReads _ _ _ old c f]
namespace Sample
open BM4Last.Trial

def oldHead (j : Nat) : Head (Symbol ⊕ Empty) 1 (Point base 0) :=
  ⟨j+2,[.inl Trial.leaf,.inl rising],[point],
    [(0,.inr ⟨0,[],[],[]⟩),(1,.inr ⟨1,[],[.inr 0],[]⟩)]⟩

def names : Ref → Symbol
  | (_,.inr 0) => Trial.own
  | (_,.inr _) => Trial.higher
  | (_,.inl 0) => Trial.leaf
  | _ => Trial.rising

theorem oldBatch : batch Trial.P (BM4Section.prior Trial.base) (pointCmp Trial.base 0)
    (oldHead 0) (oldHead 1) names = true := by decide +kernel

theorem counts : (plans 3 3).length = 63 ∧ (plans 0 0).length = 1 := by decide +kernel

def towerBook : Book
  | 0 => [riseWire]
  | n+1 => (List.range n).map wire
def cfg : Config := ⟨1,towerBook,0,2,rfl,rfl⟩
def deep : Tree Unit 3 (Key ⊕ Nat) := tower cfg Unit 4 [.inr 2,.inr 1,.inr 0] 2

set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem deepAdmitted : admitted cfg.rule Example.emptyEnv 3 (ext compare) deep := by
  simp only [deep,tower,nest,rise,wrapper,retained,BM4Section.act,Sum.map_inr,Sum.map_inl,
    frame,Prod.map,id_eq,List.map_nil,List.map_cons,unitHead,BM4Placement.leaf,up,admitted,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,fullBlock,covers,
    Sum.elim_inr,Sum.elim_inl,skip,Nat.not_lt_zero,Nat.lt_one_iff,forall_eq, Ne,
    not_true_eq_false,not_false_eq_true,true_and]
  unfold candidate BM4Section.opening
  decide +kernel
def model (j k : Nat) :=
  flatTower 1 (code 1 3 (id : Key → Key) [.inr 2,.inr j,.inr k]) 2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem deepTest : test cfg.rule Example.emptyEnv compare deep deep
    (model 1 0) (model 1 0) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem wrongTest : test cfg.rule Example.emptyEnv compare deep deep
    (model 0 1) (model 0 1) = false := by decide +kernel

end Sample
#print axioms factor
#print axioms testIff
#print axioms certifiedForest
#print axioms towerOrder
#print axioms towerCorrect
#print axioms Sample.oldBatch
#print axioms Sample.deepAdmitted
#print axioms Sample.deepTest
#print axioms Sample.wrongTest
end BM4Placement
