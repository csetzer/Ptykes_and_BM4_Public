import BM4Branch

/- Count only initial rising applications of current bodies.
The path follows the operator, never an argument. -/
namespace BM4Lead
open BM4Section BM4Transport BM4Last BM4Names BM4Placement BM4Branch

variable {A X Y : Type} {n m i j : Nat} {book : Book}

abbrev Vals := List (Place ⊕ Low Place Place)
def high (k : Nat) (args : Vals) : Wire := .inr (.inr ⟨.inr k,args⟩)

inductive Stop : List Wire → Prop where
  | empty : Stop []
  | exit (x : Place) (t : List Wire) : Stop (.inl x :: t)
  | low (x : Low Place Place) (t : List Wire) : Stop (.inr (.inl x) :: t)

inductive Leads (book : Book) (A : Type) :
    {X : Type} → {n : Nat} → Tree A n X → Nat → Prop where
  | stop {X : Type} {n : Nat} (h : Head A n X) (s : Stop (book h.tag)) :
      Leads book A (X:=X) (n:=n+1) (.inr h) 0
  | next {X : Type} {n : Nat} (h : Head A n X) (k : Nat) (vs : Vals)
      (t : List Wire) (tag : book h.tag = high k vs :: t)
      (u : k < h.kids.length) {d : Nat}
      (body : Leads book A (n:=n) (X:=X ⊕ Nat) h.kids[k].2 d) :
      Leads book A (X:=X) (n:=n+1) (.inr h) (d+1)

theorem relabel {x : Tree A n X} (h : Leads book A (X:=X) (n:=n) x i) (f : X → Y) :
    Leads book A (X:=Y) (n:=n) (act id n f x) i := by
  induction h generalizing Y with
  | stop h s => exact .stop (headMap id _ f h) s
  | next h k vs t tag u body ih =>
    refine .next (headMap id _ f h) k vs t tag (by simpa [headMap,frame]) ?_
    simp only [headMap,frame,List.getElem_map,Prod.map]
    exact ih (up f)

def run (r : Nat) (w : Pair) (xs ys : List Wire) :=
  signList (family r w) (xs.map (liftEntry (Prod.mk false) (Prod.mk false)))
    (ys.map (liftEntry (Prod.mk true) (Prod.mk true)))

theorem unfoldHead (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Head A n X) (y : Head A m X) :
    cmp (rules r book) e (n+1) (m+1) c (.inr x) (.inr y) =
      run r (joint (rules r book) e c x y) (book x.tag) (book y.tag) := by
  rw [cmp]
  rfl

theorem stopFirst (r : Nat) (w : Pair) (xs ys : List Wire) (k : Nat) (vs : Vals)
    (s : Stop xs) :
    run r w xs (high k vs :: ys) = .lt ∧ run r w (high k vs :: ys) xs = .gt := by
  cases s <;> constructor <;> rfl

theorem step (r : Nat) (book : Book) (e : Env A) (c : Cmp X)
    (x : Head A n X) (y : Head A m X) (a b : Nat) (u v : Vals)
    (xs ys : List Wire) (ha : a < x.kids.length) (hb : b < y.kids.length) :
    let w := joint (rules r book) e c x y
    ∃ p q, run r w (high a u :: xs) (high b v :: ys) =
      (bodySign (rules r book) e c x.kids[a].2 y.kids[b].2 p q).then
        (run r w xs ys) := by
  let w := joint (rules r book) e c x y
  let M := diagramOf (highArgs (family r w))
    (u.map (raiseArgs (Prod.mk false) (Prod.mk false)))
    (v.map (raiseArgs (Prod.mk true) (Prod.mk true)))
  let f := rank (arity w (false,.inr a)) (arity w (true,.inr b)) M
  refine ⟨f ∘ Sum.inl,f ∘ Sum.inr,?_⟩
  simp only [run,signList,List.map_cons,List.compareLex_cons_cons]
  apply congrArg (fun o : Ordering => o.then _)
  change (compare r r).then
    (lookup (rectangle (rules r book) e c x y).bodies a b (fun _ _ => .eq)
      (f ∘ Sum.inl) (f ∘ Sum.inr)) = _
  rw [Std.compare_self,Ordering.eq_then]
  simp only [rectangle,cross]
  rw [gridLookup _ _ _ _ _ _ ha hb]
  rfl

theorem separates (r : Nat) (e : Env A) (c : Cmp X)
    {x : Tree A n X} {y : Tree A m X}
    (l : Leads book A (X:=X) (n:=n) x i) (k : Leads book A (X:=X) (n:=m) y j)
    (lt : i < j) : cmp (rules r book) e n m c x y = .lt := by
  induction i generalizing X n m j with
  | zero =>
    cases l with
    | stop h s =>
      cases k with
      | stop => omega
      | next z b v ys tag hb body =>
        rw [unfoldHead,tag]
        exact (stopFirst r _ _ _ _ _ s).1
  | succ i ih =>
    cases l with
    | next h a u xs tag ha body =>
      cases k with
      | stop => omega
      | next z b v ys tag' hb body' =>
        obtain ⟨p,q,E⟩ := step r book e c h z a b u v xs ys ha hb
        rw [unfoldHead,tag,tag',E]
        have F := ih (ext c) (relabel body (place p)) (relabel body' (place q)) (by omega)
        unfold bodySign
        rw [F]
        rfl

theorem opens (r : Nat) (e : Env A) (c : Cmp X) (x : Tree A n (X ⊕ Nat))
    (h : Head A n X) (l : Leads book A (n:=n) (X:=X ⊕ Nat) x i)
    (k : Leads book A (n:=n+1) (X:=X) (.inr h) j) (lt : i < j) :
    opening (rules r book) e c n x h :=
  separates r e (ext c) l (relabel k Sum.inl) lt

theorem unitLeads (K : Config) (A : Type) (n : Nat) (x : X) :
    Leads K.book A (n:=n+1) (X:=X) (unitHead K A n x) 0 := by
  refine .stop ⟨K.single,[],[x],[]⟩ ?_
  change Stop (K.book K.single)
  rw [K.oneEq]
  exact .exit _ _

theorem jumpLeads (K : Config) (n : Nat) (x : Tree A (n+1) X) :
    Leads K.book A (n:=n+2) (X:=X) (rise K n x) 1 :=
  .next (wrapper K n x) 0 [.inr ⟨.inr 1,[]⟩] [] K.jumpEq (by simp [wrapper])
    (unitLeads K A n (.inr 0 : X ⊕ Nat))

theorem towerLeads (K : Config) (A : Type) (s : Nat) (xs : List X)
    (l : layout K.book s xs) (d : Nat) :
    Leads K.book A (n:=d+1) (X:=X) (tower K A s xs d) (min d 1) := by
  cases d with
  | zero =>
    refine .stop ⟨s,[],xs,[]⟩ ?_
    change Stop (K.book s)
    rw [l]
    cases List.range xs.length with
    | nil => exact .empty
    | cons => exact .exit _ _
  | succ d => rw [show min (d+1) 1 = 1 by omega]; exact jumpLeads K d (tower K A s xs d)

theorem fanLeads (K : Config) (A : Type) (d a s : Nat) (xs : List (Key ⊕ Nat))
    (us : List Key) (l : Valid K.book (fan K A d a s xs us)) (u : layout K.book s xs) :
    Leads K.book A (n:=d+2) (X:=Key) (fan K A d a s xs us).term (min d 1 + 1) := by
  let x := fan K A d a s xs us
  exact .next x.head 0 ((List.range x.sons.length).map fun i => .inr ⟨.inr (i+1),[]⟩)
    [] l.tag (by simp [Branch.head]) (towerLeads K A s xs u d)

theorem fanStrict (K : Config) (e : Env A) (d a s : Nat) (xs : List (Key ⊕ Nat))
    (us : List Key) (l : Valid K.book (fan K A d a s xs us)) (u : layout K.book s xs) :
    let x := fan K A d a s xs us
    ∀ z ∈ x.head.kids, opening K.rule e compare (d+1) z.2 x.head := by
  intro x z hz
  have H := fanLeads K A d a s xs us l u
  rcases List.mem_cons.mp hz with rfl | h
  · exact opens K.r e compare _ x.head (towerLeads K A s xs u d) H (Nat.lt_succ_self _)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    exact opens K.r e compare _ x.head
      (relabel (towerLeads K A K.single [v] K.oneEq d) Sum.inl) H (Nat.lt_succ_self _)


theorem unitAdmitted (K : Config) (e : Env A) (c : Cmp X) (n : Nat) (x : X) :
    admitted K.rule e (n+1) c (unitHead K A n x) := by
  refine ⟨by simp,?_,by simp⟩
  let h : Head A n X := ⟨K.single,[],[x],[]⟩
  let v := BM4Section.view e h (rectangle K.rule e c h h)
  apply (checks K.r K.book v).mpr
  rw [show v.tag = K.single from rfl,K.oneEq]
  constructor
  · rfl
  · rw [ordinalLayout K.book (selfPair v) false 1 K.oneEq]
    exact ⟨by
      intro i hi
      have z : i = entry false 0 := List.mem_singleton.mp hi
      subst i
      exact Nat.le_refl _,by simp [rowList]⟩

theorem jumpCandidate (K : Config) (e : Env A) (c : Cmp X) (n : Nat)
    (x : Tree A (n+1) X) (h : cmp K.rule e (n+1) (n+1) c x x = .eq) :
    candidate K.rule e c (n+1) (wrapper K n x) := by
  let b : Branch A X (n+1) :=
    ⟨K.jump,unitHead K A n (.inr 0),⟨1,[]⟩,[(x,[])]⟩
  have v : Valid K.book b := ⟨K.jumpEq,by simp [fits,b,Branch.keys],by simp [small,b,args]⟩
  have s : BM4Branch.signs K.rule e c b b := by simp [BM4Branch.signs,b,h]
  exact candidateOk K.r K.book e c b v s

theorem allCovered (n : Nat) (x : Tree A n X) :
    covers (fun _ => True) n (fun _ => True) x := by
  induction n generalizing X with
  | zero => trivial
  | succ n ih =>
    cases x with
    | inl => trivial
    | inr h =>
      have E : skip (fun _ : X => True) = fun _ => True := by
        funext p; cases p <;> rfl
      exact ⟨fun _ _ => trivial,fun _ _ => trivial,by rw [E]; exact fun z _ => ih z.2⟩

theorem retainedFull (n : Nat) (x : Tree A n X) :
    fullBlock n 0 (retained A n x) :=
  ⟨(covMap id n Sum.inl _ _ x).mpr (allCovered n x),by simp⟩

theorem jumpCovers (K : Config) (n : Nat) (x : Tree A (n+1) X)
    (R : A → Prop) (Q : X → Prop) :
    covers R (n+2) Q (rise K n x) ↔ covers R (n+1) Q x := by
  simp [rise,wrapper,covers,unitHead,retained,covMap,skip,Function.comp_def]


theorem jumpAdmitted (K : Config) (e : Env A) (c : Cmp X) (n : Nat)
    (x : Tree A (n+1) X) (ok : admitted K.rule e (n+1) c x)
    (same : cmp K.rule e (n+1) (n+1) c x x = .eq)
    (lt : cmp K.rule e (n+1) (n+2) c x (rise K n x) = .lt) :
    admitted K.rule e (n+2) c (rise K n x) := by
  refine ⟨?_,jumpCandidate K e c n x same,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · refine ⟨?_,unitAdmitted K e (ext c) n (.inr 0)⟩
      simp [fullBlock,covers,unitHead]
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨retainedFull _ x,(admission K.rule (identical e) _
        (show carries c (ext c) Sum.inl from fun _ _ => rfl) x).mpr ok⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact opens K.r e c _ (wrapper K n x)
        (unitLeads K A n (.inr 0 : X ⊕ Nat)) (jumpLeads K n x) (by decide)
    · obtain rfl := List.mem_singleton.mp h
      exact (comparison K.rule (identical e) (n+1) (n+2)
        (show carries c (ext c) Sum.inl from fun _ _ => rfl) x (rise K n x)).trans lt

theorem towerAdmitted (K : Config) (e : Env A) (c : Cmp X) (hc : totalSigns c)
    (s : Nat) (xs : List X) (l : layout K.book s xs)
    (dec : xs.Pairwise (fun i j => c i j ≠ .lt)) (d : Nat) :
    admitted K.rule e (d+1) c (tower K A s xs d) := by
  induction d with
  | zero => exact leafAdmitted K.r K.book e c s xs l dec
  | succ d ih =>
    apply jumpAdmitted K e c d (tower K A s xs d) ih
    · rw [towerOrder K e c hc s s xs xs l l,lexRefl c hc.1]
      simp
    · exact (towerOrder K e c hc s s xs xs l l d (d+1)).trans
        (by rw [Nat.compare_eq_lt.mpr (Nat.lt_succ_self d)]; rfl)

theorem towerCovers (K : Config) (A : Type) (s : Nat) (xs : List X)
    (d : Nat) (Q : X → Prop) :
    covers (fun _ => True) (d+1) Q (tower K A s xs d) ↔ ∀ x ∈ xs, Q x := by
  induction d with
  | zero => simp [tower,nest,leaf,covers]
  | succ d ih => exact (jumpCovers K d (tower K A s xs d) _ Q).trans ih

theorem deepFan (K : Config) (e : Env A) (d a s : Nat)
    (xs : List (Key ⊕ Nat)) (us : List Key)
    (l : Valid K.book (fan K A d a s xs us)) (u : layout K.book s xs)
    (decr : xs.Pairwise (fun i j => ext compare i j ≠ .lt))
    (scope : ∀ i, Sum.inr i ∈ xs ↔ i < us.length) :
    admitted K.rule e (d+2) compare (fan K A d a s xs us).term := by
  refine ⟨?_,candidateOk K.r K.book e compare _ l (fanSigns K e d a a s s xs xs us us),
    fanStrict K e d a s xs us l u⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · have hc := extSigns (compare (α:=Key)) id (fun _ _ => rfl)
    refine ⟨?_,towerAdmitted K e (ext compare) hc s xs u decr d⟩
    change fullBlock (d+1) (us.map _).length (tower K A s xs d)
    rw [List.length_map]
    simp only [fullBlock,towerCovers]
    constructor
    · intro p hp
      cases p with
      | inl => trivial
      | inr i => exact (scope i).mp hp
    · intro i hi bad
      exact bad (.inr i) ((scope i).mpr hi) rfl
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    have hc : totalSigns (compare (α:=Key)) :=
      ⟨fun _ => Std.compare_self,fun _ _ => Std.OrientedOrd.eq_swap⟩
    have ok := towerAdmitted K e compare hc K.single [i] K.oneEq (by simp) d
    exact ⟨retainedFull _ _,(admission K.rule (identical e) _
      (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl) _).mpr ok⟩

theorem greater (r : Nat) (e : Env A) (c : Cmp X)
    {x : Tree A n X} {y : Tree A m X}
    (l : Leads book A (X:=X) (n:=n) x i) (k : Leads book A (X:=X) (n:=m) y j)
    (gt : j < i) : cmp (rules r book) e n m c x y = .gt := by
  induction j generalizing X n m i with
  | zero =>
    cases k with
    | stop h s =>
      cases l with
      | stop => omega
      | next z b v ys tag hb body =>
        rw [unfoldHead,tag]
        exact (stopFirst r _ _ _ _ _ s).2
  | succ j ih =>
    cases k with
    | next z b v ys tag' hb body' =>
      cases l with
      | stop => omega
      | next h a u xs tag ha body =>
        obtain ⟨p,q,E⟩ := step r book e c h z a b u v xs ys ha hb
        rw [unfoldHead,tag,tag',E]
        have F := ih (ext c) (relabel body (place p)) (relabel body' (place q)) (by omega)
        unfold bodySign
        rw [F]
        rfl

theorem blocked (K : Config) (e : Env A) (c : Cmp X) (n : Nat)
    (x : Tree A (n+1) X) (l : Leads K.book A (X:=X) (n:=n+1) x i) (hi : 1 < i) :
    cmp K.rule e (n+1) (n+2) (ext c) (retained A (n+1) x)
      (act id (n+2) Sum.inl (rise K n x)) = .gt ∧
    ¬ admitted K.rule e (n+2) c (rise K n x) := by
  have E := greater K.r e (ext c) (relabel l Sum.inl) (relabel (jumpLeads K n x) Sum.inl) hi
  refine ⟨E,fun ok => ?_⟩
  have bad := ok.2.2 (0,retained A (n+1) x) (by simp [wrapper])
  exact (by decide : Ordering.gt ≠ .lt) (E.symm.trans bad)

namespace Iterated
open BM4Branch.Reverse

def exampleOf (A : Type) (r d : Nat) (us : List Key) :=
  fan (cfg r) A d (2*us.length+1) (2*us.length) (slotsOf us.length) us

theorem arityFlat (r : Nat) (x : Symbol) (d : Nat) : (flatTower r x d).arity = x.arity := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem slotsFlat (r : Nat) (x : Symbol) (d : Nat) :
    args (flatTower r x d).code = args x.code := by
  have F (xs : List (Cell Nat)) : args (xs.map bump) = args xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      unfold args at *
      cases a <;> simp only [List.map_cons,List.filterMap_cons,bump,arg,ih]
  induction d with
  | zero => rfl
  | succ d ih => exact (F (flatTower r x d).code).trans ih

theorem valid (A : Type) (r d : Nat) (us : List Key) (h : sorted us) :
    Valid (cfg r).book (exampleOf A r d us) := by
  have V := good A r us h
  constructor
  · simpa [exampleOf,fan,record,cfg] using V.tag
  · simpa [exampleOf,fan,record,Branch.keys,fits,arityFlat,flatTower,Function.comp_def]
      using V.sorted
  · simpa [small,exampleOf,fan,record,slotsFlat,arityFlat] using V.scopeOk

theorem accepted (e : Env A) (r d : Nat) (us : List Key) (h : sorted us) :
    admitted (cfg r).rule e (d+2) compare (exampleOf A r d us).term :=
  deepFan (cfg r) e d _ _ _ _ (valid A r d us h) (form _) (desc _) (by simp [slotsOf])

theorem order (e : Env A) (r d : Nat) (us vs : List Key) (h : sorted us) (k : sorted vs) :
    cmp (cfg r).rule e (d+2) (d+2) compare
      (exampleOf A r d us).term (exampleOf A r d vs).term =
      List.compareLex compare us.reverse vs.reverse := by
  have B := fanOrder (cfg r) e d _ _ _ _ _ _ _ _ (valid A r d us h) (valid A r d vs k)
    (form _) (form _)
  have D (ws : List Key) (j : Nat) :
      (exampleOf A r j ws).call.values = ws := by
    simp [exampleOf,fan,Branch.call,Branch.keys,Function.comp_def]
  have F (s t : Symbol) (M : Matrix) :
      reads (flatTower r s d) (flatTower r t d) M = reads s t M := by
    clear B
    induction d with
    | zero => rfl
    | succ d ih => exact (outerSign r _ _ M).trans ih
  refine B.trans (Eq.trans ?_ ((records e r us vs h k).symm.trans (reverseOrder e r us vs h k)))
  change BM4Rise.compareCalls (exampleOf A r d us).call (exampleOf A r d vs).call =
    BM4Rise.compareCalls (exampleOf A r 0 us).call (exampleOf A r 0 vs).call
  rw [BM4Rise.compareCalls,BM4Rise.compareCalls,D,D,D,D]
  exact F (code r us.length id (slotsOf us.length)) (code r vs.length id (slotsOf vs.length)) _


-- Even an admitted return with a locally legal wrapper
-- can fail its comparison against that wrapper.
theorem boundary (e : Env A) (r d : Nat) (us : List Key) (h : sorted us) (hd : 0 < d) :
    let K := cfg r
    let x := (exampleOf A r d us).term
    let w := wrapper K (d+1) x
    admitted K.rule e (d+2) compare x ∧
    candidate K.rule e compare (d+2) w ∧
    (∀ z ∈ w.kids, fullBlock (d+2) z.1 z.2 ∧ admitted K.rule e (d+2) (ext compare) z.2) ∧
    opening K.rule e compare (d+2) (unitHead K A (d+1) (.inr 0)) w ∧
    cmp K.rule e (d+2) (d+3) (ext compare) (retained A (d+2) x)
      (act id (d+3) Sum.inl (rise K (d+1) x)) = .gt ∧
    ¬ admitted K.rule e (d+3) compare (rise K (d+1) x) := by
  intro K x w
  have ok := accepted e r d us h
  have same := (order e r d us us h h).trans (lexRefl compare (fun _ => Std.compare_self) _)
  have path := fanLeads K A d _ _ _ _ (valid A r d us h) (form _)
  refine ⟨ok,jumpCandidate K e compare (d+1) x same,?_,
    opens K.r e compare _ w (unitLeads K A (d+1) (.inr 0 : Key ⊕ Nat))
      (jumpLeads K (d+1) x) (by decide),blocked K e compare (d+1) x path (by omega)⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|t
  · refine ⟨?_,unitAdmitted K e (ext compare) (d+1) (.inr 0)⟩
    simp [fullBlock,covers,unitHead]
  · obtain rfl := List.mem_singleton.mp t
    exact ⟨retainedFull _ x,(admission K.rule (identical e) _
      (show carries compare (ext (compare (α:=Key))) Sum.inl from fun _ _ => rfl) x).mpr ok⟩

end Iterated
#print axioms separates
#print axioms greater
#print axioms towerAdmitted
#print axioms deepFan
#print axioms Iterated.accepted
#print axioms Iterated.order
#print axioms Iterated.boundary
end BM4Lead

namespace BM4Lead
open BM4Section BM4Transport BM4Last BM4Names BM4Placement
open BM4CutWitness BM4Scan
namespace Flat

-- A common chain of rising first children in the normalized
-- word. Count the root as well, so offset zero is the root.
def chain (r a : Nat) : Nat → List (Cell Nat) → List (Cell Nat)
  | 0, xs => xs
  | d+1, xs => .node a a r :: chain r (a+1) d xs

def lex (f : Nat → Nat → Ordering) := List.compareLex (sign f)

theorem cancel (r a d : Nat) (xs ys : List (Cell Nat)) (f : Nat → Nat → Ordering) :
    lex f (chain r a d xs) (chain r a d ys) = lex f xs ys := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [lex,chain,List.compareLex_cons_cons,sign,dep,payload,Std.compare_self,
      Ordering.eq_then]
    exact ih (a+1)

-- Exits and displayed nodes of lower level or colour both
-- stop the initial chain. Depth can fall on a sibling.
def Ends (r a : Nat) : List (Cell Nat) → Prop
  | [] => True
  | x :: _ => sign (fun (_ _ : Nat) => Ordering.eq) x (.node a a r) = .lt

theorem longer (r a i j : Nat) (xs ys : List (Cell Nat)) (f : Nat → Nat → Ordering)
    (endY : Ends r (a+j) ys) (gt : j < i) :
    lex f (chain r a i xs) (chain r a j ys) = .gt := by
  induction j generalizing a i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        have rev : sign f (.node a a r) y = (sign (fun (_ _ : Nat) => Ordering.eq) y (.node a a r)).swap := by
          cases y <;> simp only [sign,dep,payload,Ordering.swap_then]
          all_goals rw [Std.OrientedOrd.eq_swap (a:=a)]
          all_goals try rfl
          rename_i d m t
          rw [Std.OrientedOrd.eq_swap (a:=a) (b:=m),Std.OrientedOrd.eq_swap (a:=r) (b:=t)]
        change sign (fun (_ _ : Nat) => Ordering.eq) y (.node a a r) = .lt at endY
        rw [lex,chain,chain,List.compareLex_cons_cons,rev,endY]
        rfl
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [lex,chain,List.compareLex_cons_cons,sign,dep,payload,Std.compare_self,
        Ordering.eq_then]
      exact ih (a+1) i (by rwa [show a+1+j = a+(j+1) by omega]) (by omega)

def shape (s : Symbol) (r d : Nat) (xs : List (Cell Nat)) :=
  s.code = chain r 0 (d+1) xs ∧ Ends r (d+1) xs

def slotCmp (i j : Nat) := compare ([[i]] : Key) [[j]]

theorem scan {w : Word} {strict : Bool} (good : accepted w strict = true)
    (u : Nat) (hu : u < w.length) (s : Symbol)
    (used : s ∈ support (level w) (colour w)
      (fun v => (BM4Rise.atCaller w u v).head) u (BM4Rise.children w u))
    (r i j : Nat) (xs ys : List (Cell Nat))
    (l : shape s r i xs) (k : shape (BM4Rise.atCaller w u u).head r j ys) :
    i < j ∨ (i = j ∧ lex slotCmp xs ys = .lt) := by
  have H := BM4Rise.allGuards good u hu s used
  rw [passes,beq_iff_eq] at H
  change lex slotCmp s.code (BM4Rise.atCaller w u u).head.code = .lt at H
  rw [l.1,k.1] at H
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact .inl lt
  · subst j
    rw [cancel] at H
    exact .inr ⟨rfl,H⟩
  · rw [longer _ _ _ _ _ _ _ (by simpa using k.2) (by omega)] at H
    contradiction


-- The residual comparison is needed only for a tie.
theorem transfer {w : Word} {strict : Bool} (good : accepted w strict = true)
    (u : Nat) (hu : u < w.length) (s : Symbol)
    (used : s ∈ support (level w) (colour w)
      (fun v => (BM4Rise.atCaller w u v).head) u (BM4Rise.children w u))
    (r i j : Nat) (xs ys : List (Cell Nat))
    (l : shape s r i xs) (k : shape (BM4Rise.atCaller w u u).head r j ys)
    {A X : Type} {n : Nat} {book : Book} (e : Env A) (c : Cmp X)
    (x : Tree A n (X ⊕ Nat)) (h : Head A n X)
    (left : Leads book A (n:=n) (X:=X ⊕ Nat) x i)
    (right : Leads book A (n:=n+1) (X:=X) (.inr h) j)
    (tie : i = j → cmp (rules r book) e n (n+1) (ext c) x
      (act id (n+1) Sum.inl (.inr h)) = lex slotCmp xs ys) :
    opening (rules r book) e c n x h := by
  rcases scan good u hu s used r i j xs ys l k with lt|⟨eq,sg⟩
  · exact opens r e c x h left right lt
  · exact (tie eq).trans sg

#print axioms scan
#print axioms transfer
end Flat
end BM4Lead
