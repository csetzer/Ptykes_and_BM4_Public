import BM4Open

namespace BM4Record
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Supply
open BM4CutWitness BM4Scan
abbrev Row := List (Entry Name Key)
abbrev Prior := Name ⊕ Key
variable {b r n : Nat} {p : Spot} {es : Row}

def keysArg : Key ⊕ Low Name Key → List Key
  | .inl k => [k]
  | .inr l => l.vals

def keys : Entry Name Key → List Key
  | .inl k => [k]
  | .inr (.inl l) => l.vals
  | .inr (.inr h) => h.vals.flatMap keysArg

def distinct {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | x::xs => if x ∈ xs then distinct xs else x :: distinct xs

@[simp] theorem memDistinct {X : Type} [DecidableEq X] {i : X} {xs : List X} :
    i ∈ distinct xs ↔ i ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [distinct]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem nd {X : Type} [DecidableEq X] (xs : List X) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih => rw [distinct]; split <;> simp_all

def current (r : Nat) (es : Row) :=
  distinct ((es.flatMap used).filter fun s => s.1 == r)

def labels (c : Cuts b r) (es : Row) :=
  distinct ((es.flatMap keys).filter fun k => (env c).block k == r)

def prior (c : Cuts b r) (es : Row) : List Prior :=
  (distinct ((es.flatMap used).filter (fun s => s.1 != r))).map Sum.inl ++
  (distinct ((es.flatMap keys).filter (fun k => (env c).block k != r))).map Sum.inr

theorem memCurrent {s : Name} :
    s ∈ current r es ↔ s ∈ es.flatMap used ∧ s.1 = r := by
  simp [current]

theorem memLabels {k : Key} (c : Cuts b r) :
    k ∈ labels c es ↔ k ∈ es.flatMap keys ∧ (env c).block k = r := by
  simp [labels]

def gen (c : Cuts b r) (es : Row) (s : Name) : Place :=
  if s.1 = r then .inr ((current r es).idxOf s)
  else .inl ((prior c es).idxOf (.inl s))

def pt (c : Cuts b r) (es : Row) (k : Key) : Place :=
  if (env c).block k = r then .inr ((labels c es).idxOf k)
  else .inl ((prior c es).idxOf (.inr k))

def wires (c : Cuts b r) (es : Row) :=
  es.map (liftEntry (gen c es) (pt c es))

def backG (c : Cuts b r) (es : Row) : Place → Name
  | .inr i => (current r es)[i]?.getD (0,⟨0,[]⟩)
  | .inl i => match (prior c es)[i]? with
    | some (.inl s) => s
    | _ => (0,⟨0,[]⟩)

def backP (c : Cuts b r) (es : Row) : Place → Key
  | .inr i => (labels c es)[i]?.getD []
  | .inl i => match (prior c es)[i]? with
    | some (.inr k) => k
    | _ => []

theorem atIndexOf {X : Type} [BEq X] [LawfulBEq X]
    {l : List X} {x : X} (h : x ∈ l) : l[l.idxOf x]? = some x := by
  have t := List.idxOf_lt_length_iff.mpr h
  rw [List.getElem?_eq_getElem t,List.getElem_idxOf t]

theorem backGen (c : Cuts b r) {s : Name} (h : s ∈ es.flatMap used) :
    backG c es (gen c es s) = s := by
  unfold gen
  split
  · rename_i e
    rw [backG,atIndexOf (memCurrent.mpr ⟨h,e⟩)]; rfl
  · rename_i e
    have H : Sum.inl s ∈ prior c es := by simp [prior,e]; exact List.mem_flatMap.mp h
    rw [backG,atIndexOf H]

theorem backPt (c : Cuts b r) {k : Key} (h : k ∈ es.flatMap keys) :
    backP c es (pt c es k) = k := by
  unfold pt
  split
  · rename_i e
    rw [backP,atIndexOf ((memLabels c).mpr ⟨h,e⟩)]; rfl
  · rename_i e
    have H : Sum.inr k ∈ prior c es := by simp [prior,e]; exact List.mem_flatMap.mp h
    rw [backP,atIndexOf H]

theorem roundTrip (c : Cuts b r) (es : Row) :
    (wires c es).map (liftEntry (backG c es) (backP c es)) = es := by
  let g := gen c es
  let f := pt c es
  let G := backG c es
  let F := backP c es
  have low (x : Low Name Key) (m : x.sym ∈ es.flatMap used)
      (k : ∀ i ∈ x.vals, i ∈ es.flatMap keys) :
      liftApp G F (liftApp g f x) = x := by
    have E : (x.vals.map f).map F = x.vals := by
      rw [List.map_map]
      exact List.map_congr_left (g:=id) (fun i h => backPt c (k i h)) |>.trans (List.map_id _)
    unfold liftApp
    simp only [E,show G (g x.sym) = x.sym from backGen c m]
  unfold wires
  rw [List.map_map]
  apply Eq.trans _ (List.map_id es)
  apply List.map_congr_left
  intro z hz
  have U (i) (h : i ∈ used z) : i ∈ es.flatMap used := List.mem_flatMap.mpr ⟨z,hz,h⟩
  have K (i) (h : i ∈ keys z) : i ∈ es.flatMap keys := List.mem_flatMap.mpr ⟨z,hz,h⟩
  rcases z with k|l|a
  · exact congrArg Sum.inl (backPt c (K k (by simp [keys])))
  · exact congrArg (fun x => Sum.inr (Sum.inl x)) (low l (U _ (by simp [used])) K)
  · have V : (a.vals.map (raiseArgs g f)).map (raiseArgs G F) = a.vals := by
      rw [List.map_map]
      apply Eq.trans _ (List.map_id _)
      apply List.map_congr_left
      intro q hq
      cases q with
      | inl i =>
        exact congrArg Sum.inl (backPt c (K _ (List.mem_flatMap.mpr ⟨_,hq,by simp [keysArg]⟩)))
      | inr l =>
        exact congrArg Sum.inr (low l
          (U _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hq,by simp [usedArg]⟩)))
          (fun i h => K _ (List.mem_flatMap.mpr ⟨_,hq,h⟩)))
    have T : G (g a.sym) = a.sym := backGen c (U _ (List.mem_cons_self ..))
    change Sum.inr (Sum.inr (raiseHigh G F (raiseHigh g f a))) = _
    simp only [raiseHigh,liftApp,V,T,id]

theorem mentions (c : Cuts b r) (es : Row) (i : Bool × Place) :
    i ∈ (wires c es).flatMap refs ↔
      (∃ s ∈ es.flatMap used, i = (true,gen c es s)) ∨
      (∃ k ∈ es.flatMap keys, i = (false,pt c es k)) := by
  have E (z : Entry Name Key) :
      i ∈ refs (liftEntry (gen c es) (pt c es) z) ↔
      (∃ s ∈ used z, i = (true,gen c es s)) ∨
      (∃ k ∈ keys z, i = (false,pt c es k)) := by
    rcases z with k|l|a
    · simp [liftEntry,refs,used,keys]
    · simp [liftEntry,refs,used,keys,refsLow,liftApp,eq_comm]
    · have V (q : Key ⊕ Low Name Key) :
          i ∈ refsArg (raiseArgs (gen c es) (pt c es) q) ↔
          (∃ s ∈ usedArg q, i = (true,gen c es s)) ∨
          (∃ k ∈ keysArg q, i = (false,pt c es k)) := by
        cases q <;> simp [raiseArgs,refsArg,refsLow,liftApp,usedArg,keysArg,eq_comm]
      change i ∈ (true,gen c es a.sym) ::
        (a.vals.map (raiseArgs (gen c es) (pt c es))).flatMap refsArg ↔ _
      rw [List.mem_cons,List.flatMap_map]
      simp only [List.mem_flatMap,V,used,keys,List.mem_cons]
      grind
  unfold wires
  rw [List.flatMap_map]
  simp only [List.mem_flatMap,E]
  grind

theorem usedExactly (c : Cuts b r) (es : Row) (j : Nat) :
    (true,Sum.inr j) ∈ (wires c es).flatMap refs ↔ j < (current r es).length := by
  rw [mentions]
  constructor
  · rintro (⟨s,h,e⟩|⟨_,_,e⟩)
    · unfold gen at e
      split at e
      · rename_i h'
        cases e
        exact List.idxOf_lt_length_iff.mpr (memCurrent.mpr ⟨h,h'⟩)
      · cases e
    · cases e
  · intro h
    obtain ⟨t,u⟩ := memCurrent.mp (List.getElem_mem h)
    left
    refine ⟨_,t,?_⟩
    have d : (current r es).Nodup := nd _
    simp [gen,u,d.idxOf_getElem j h]

-- A row of instructions is carried by the numerical tag only.
structure Tags where
  number : List Wire → Nat
  book : Book
  read : ∀ l, book (number l) = l

abbrev Kid (n : Nat) := Nat × Tree Prior n (Key ⊕ Nat)

def head (T : Tags) (c : Cuts b r) (es : Row) (zs : List (Kid n)) : Head Prior n Key :=
  ⟨T.number (wires c es),prior c es,labels c es,zs⟩

def rowTree (T : Tags) (c : Cuts b r) (es : Row) (zs : List (Kid n)) :=
  BM4Open.Ground Prior n (head T c es zs)

def edge (p : Spot) (v : Nat) (u : Tree Prior n Key) : Kid n :=
  ⟨(names (lvl p) (BM4Names.body p.w v)).length,
    BM4Bind.body (lvl p) (BM4Names.body p.w v) u⟩

def Match (p : Spot) (c : Cuts (lvl p) r)
    (R : (q : Spot) → Cuts (lvl q) r → Tree Prior n Key → Prop)
    (z : Kid n) (s : Name) :=
  ∃ (v : Nat) (hv : v < p.w.length) (l : lvl p ≤ level p.w v)
    (u : Tree Prior n Key), p.v < v ∧ caller p.w v = some p.v ∧
      s.2 = nu p.w p.v v ∧ z = edge p v u ∧
      R (point p.good hv) (raiseCut c _ l) u

def Real (T : Tags) (r : Nat) :
    (n : Nat) → (p : Spot) → Cuts (lvl p) r → Tree Prior n Key → Prop
  | 0, _, _, _ => False
  | n+1, p, c, t =>
    col p = r ∧ ∃ (es : Row) (zs : List (Kid n)),
      Built c p es ∧ Together (Match p c (Real T r n)) zs (current r es) ∧
      t = rowTree T c es zs

theorem construct (T : Tags) (r n : Nat) (p : Spot) (c : Cuts (lvl p) r)
    (C : col p = r) (B : ∀ i, i < p.w.length → colour p.w i ≤ r)
    (h : p.w.length - p.v ≤ n) :
    ∃ t, Real T r n p c t := by
  induction n generalizing p with
  | zero => have := p.inside; omega
  | succ n ih =>
    obtain ⟨es,E⟩ := build c p rfl C B
    have H (s : Name) (m : s ∈ current r es) :
        ∃ z, Match p c (Real T r n) z s ∧ True := by
      obtain ⟨k,i⟩ := memCurrent.mp m
      obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp k
      obtain ⟨_,v,L,V,F,U,Q,N⟩ := each (E.2.1 a ha) hs i
      have l : lvl p ≤ level p.w v := by unfold lvl; omega
      obtain ⟨u,M⟩ := ih (point p.good V) (raiseCut c _ l) F B (by simp [point]; omega)
      exact ⟨edge p v u,⟨v,V,l,u,L,Q,N,rfl,M⟩,trivial⟩
    obtain ⟨zs,Z,_⟩ := gather H
    exact ⟨rowTree T c es zs, C,es,zs,E,Z,rfl⟩

theorem childCount {X Y : Type} {R : X → Y → Prop} {xs ys} (H : Together R xs ys) :
    xs.length = ys.length := by
  induction H with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem complete (T : Tags) (p : Spot) (c : Cuts (lvl p) r)
    (t : Tree Prior (n+1) Key) (H : Real T r (n+1) p c t) :
    ∃ (es : Row) (h : Head Prior n Key), Built c p es ∧
      t = BM4Open.Ground Prior n h ∧
      (T.book h.tag).map (liftEntry (backG c es) (backP c es)) = es ∧
      ∀ j, (true,Sum.inr j) ∈ (T.book h.tag).flatMap refs ↔ j < h.kids.length := by
  obtain ⟨_,es,zs,E,Z,rfl⟩ := H
  refine ⟨es,head T c es zs,E,rfl,?_,?_⟩
  · simp only [head,T.read,roundTrip]
  · simp only [head,T.read,childCount Z,usedExactly,implies_true]

namespace Coding

def pair (x y : Nat) := (x+y)*(x+y)+x

theorem smaller {x y u v : Nat} (h : x+y < u+v) : pair x y < pair u v := by
  have E := Nat.mul_le_mul h h
  change (x+y+1)*(x+y+1) ≤ _ at E
  rw [Nat.add_mul _ 1, Nat.one_mul, Nat.mul_add _ _ 1, Nat.mul_one] at E
  unfold pair
  omega

theorem bounds (x y : Nat) : x ≤ pair x y ∧ y ≤ pair x y := by
  by_cases h : 1 ≤ x+y
  · have F := Nat.mul_le_mul_left (x+y) h
    rw [Nat.mul_one] at F
    unfold pair
    omega
  · omega

def root (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if (n+1)*(n+1) ≤ k then n+1 else root k n

theorem square (x y n : Nat) (h : x+y ≤ n) : root (pair x y) n = x+y := by
  induction n with
  | zero => rw [root]; omega
  | succ n ih =>
    rw [root]
    split
    · rename_i l
      have E : ¬ x+y < n+1 := by
        intro a
        have F := smaller (u:=0) (v:=n+1) (by simpa using a : x+y < 0+(n+1))
        simp [pair] at F
        unfold pair at l
        omega
      omega
    · rename_i l
      apply ih
      by_cases e : x+y = n+1
      · unfold pair at l; rw [e] at l; omega
      · omega

def unpair (k : Nat) : Nat × Nat :=
  let q := root k k
  (k-q*q,q-(k-q*q))

@[simp] theorem unpairPair (x y : Nat) : unpair (pair x y) = (x,y) := by
  have E : x+y ≤ pair x y := by
    by_cases h : 1 ≤ x+y
    · have F := Nat.mul_le_mul_left (x+y) h
      rw [Nat.mul_one] at F
      unfold pair
      omega
    · omega
  unfold unpair
  rw [square x y _ E]
  simp [pair]

structure Code (X : Type) where
  write : X → Nat
  read : Nat → X
  ok : ∀ x, read (write x) = x

variable {X Y : Type}
def sum (c : Code X) (d : Code Y) : Code (X ⊕ Y) where
  write := Sum.elim (fun x => 2*c.write x) (fun y => 2*d.write y+1)
  read := fun n => if n%2 = 0 then .inl (c.read (n/2)) else .inr (d.read (n/2))
  ok := by
    intro x
    cases x with
    | inl x => simp [c.ok]
    | inr y => simp [
        show (2*d.write y+1)/2 = d.write y by omega,d.ok]

def row (c : Code X) : List X → Nat
  | [] => 0
  | x::xs => pair (c.write x) (row c xs)+1

def parse (c : Code X) : Nat → Nat → List X
  | 0,_ | _+1,0 => []
  | n+1,k+1 => c.read (unpair k).1 :: parse c n (unpair k).2

theorem recover (c : Code X) (xs : List X) (n : Nat) (h : row c xs ≤ n) :
    parse c n (row c xs) = xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    rw [row] at h ⊢
    cases n with
    | zero => omega
    | succ n =>
      have F := (bounds (c.write x) (row c xs)).2
      simp only [parse,unpairPair,c.ok,ih n (by omega)]

def list (c : Code X) : Code (List X) :=
  ⟨row c,fun k => parse c k k,fun xs => recover c xs _ (Nat.le_refl _)⟩

def app (c : Code X) (d : Code Y) : Code (App X Y) where
  write := fun a => pair (c.write a.sym) ((list d).write a.vals)
  read := fun n => ⟨c.read (unpair n).1,(list d).read (unpair n).2⟩
  ok := by intro a; simp [c.ok,(list d).ok]

def natCode : Code Nat := ⟨id,id,fun _ => rfl⟩
def slot := sum natCode natCode
def low := app slot slot
def code : Code (List Wire) := list (sum slot (sum low (app slot (sum slot low))))
def tags : Tags := ⟨code.write,code.read,code.ok⟩
end Coding

theorem freeSymbol (a : Nat) (R : RawBody) (k : Key) :
    k ∈ free (symbol a R).code ↔ k ∈ names 0 R ∧ lev k < a := by
  simp only [free,symbol,abstractBody,List.mem_filterMap,List.mem_map,memNames]
  constructor
  · rintro ⟨_,⟨_,⟨z,h,rfl⟩,rfl⟩,e⟩
    cases z with
    | node => contradiction
    | exit d i y =>
      rw [classify] at e
      split at e
      · rename_i h'
        cases e
        exact ⟨⟨d,i,y,h,Nat.zero_le _,rfl⟩,h'⟩
      · contradiction
  · rintro ⟨⟨d,i,y,h,_,rfl⟩,l⟩
    change i < a at l
    exact ⟨_,⟨_,⟨_,h,rfl⟩,rfl⟩,by simp [classify,l,BM4Names.change,old]⟩

theorem pointLaw (a : Nat) (R : RawBody) (u : Tree Prior n Key)
    (H : BM4Bind.Exact R u) (Q : Key → Prop) :
    BM4Bind.allOf (skip Q) (BM4Bind.body a R u) ↔
      ∀ k ∈ free (symbol a R).code, Q k := by
  have E := (covMap id n (BM4Bind.cut a R) (fun _ => True) (skip Q) u).trans
    (H (skip Q ∘ BM4Bind.cut a R))
  refine E.trans ?_
  simp only [Function.comp_apply,freeSymbol]
  constructor
  · intro l k m
    have e := l k m.1
    rw [BM4Bind.cut,ite_eq_left m.2] at e
    exact e
  · intro l k m
    unfold BM4Bind.cut
    split
    · exact l k ⟨m,by assumption⟩
    · trivial

namespace Trial
def w : Word := [(0,0,0),(1,1,1),(2,0,0)]
def pos (j : Nat) (h : j < 3) : Spot :=
  ⟨w,j,true,by decide,h⟩
def parent := pos 1 (by decide)
def child := pos 2 (by decide)
def one : Row := [.inl [[0],[0]]]
def setting (i : Nat) (h : i ≤ 1) : Cuts (lvl parent) 1 where
  cut j := if j = 0 then i else 1
  top := rfl
  mono := by intros; split <;> split <;> omega

theorem source (i : Nat) (h : i ≤ 1) : Built (setting i h) parent one := by
  refine ⟨⟨?_,by simp [one]⟩,?_,[child],.cons ?_ .nil,?_⟩
  · simp only [one,List.forall_mem_singleton]
    exact blockBound _ _ _
  · simp [one,guards]
  · exact ⟨Nat.zero_lt_succ _,rfl,Nat.zero_lt_succ _⟩
  · rfl

def record (c : Cuts (lvl parent) 1) := rowTree Coding.tags c one ([] : List (Kid 0))

theorem made (i : Nat) (h : i ≤ 1) :
    Real Coding.tags 1 1 parent (setting i h) (record (setting i h)) :=
  ⟨rfl,one,[],source i h,.nil,rfl⟩

theorem boundary :
    BM4Open.exactTest parent (record (setting 0 (by decide))) = true ∧
    BM4Open.exactTest parent (record (setting 1 (by decide))) = false ∧
    names 0 (BM4Open.rawAt parent) = [[[0],[0]]] ∧
    prior (setting 1 (by decide)) one = [.inr [[0],[0]]] := by
  decide +kernel

end Trial

namespace Trial
open BM4Support BM4Support.Prune
theorem generated : Below w (diagonal 2) := by
  have a := Below.first (diagonal 2) 1 (by decide)
  have b := Below.next 1 (by decide) a
  have c := Below.next 0 (by decide) b
  have d := Below.next 1 (by decide) c
  have e := Below.next 1 (by decide) d
  have f := Below.next 0 (by decide) e
  have g := Below.next 1 (by decide) f
  exact Below.next 0 (by decide) g
end Trial

-- A floor separates the current free points from the
-- parameters of earlier systems. Filter for support only.
def floor {b r : Nat} (c : Cuts b r) := if r = 0 then 0 else c.cut (r-1)

theorem floorLe (c : Cuts b r) : floor c ≤ b := by
  unfold floor
  split
  · omega
  · exact Nat.le_trans (c.mono _ _ (Nat.sub_le r 1) (Nat.le_refl _)) (Nat.le_of_eq c.top)

theorem stableFloor (c : Cuts b r) (d : Nat) (h : b ≤ d) :
    floor (raiseCut c d h) = floor c := by
  by_cases z : r = 0
  · simp [floor,z]
  · simp [floor,raiseCut,z,show r-1 ≠ r by omega]

theorem active (c : Cuts b r) (k : Key) :
    (env c).block k = r ↔ floor c ≤ lev k := by
  cases r with
  | zero => simp [env,locate,floor]
  | succ r =>
    change locate c.cut (lev k) (r+1) = r+1 ↔ c.cut r ≤ lev k
    rw [locate]
    have := blockBound c.cut (lev k) r
    split <;> omega

def keep (d : Nat) : Raw → Bool
  | .exit _ i _ => decide (d ≤ i)
  | .node .. => true

def slice (d : Nat) (R : RawBody) := R.filter (keep d)

theorem memSlice (d a : Nat) (R : RawBody) (k : Key) :
    k ∈ names a (slice d R) ↔ k ∈ names a R ∧ d ≤ lev k := by
  rw [memNames,memNames]
  constructor
  · rintro ⟨i,j,y,h,l,rfl⟩
    obtain ⟨m,e⟩ := List.mem_filter.mp h
    exact ⟨⟨i,j,y,m,l,rfl⟩,of_decide_eq_true e⟩
  · rintro ⟨⟨i,j,y,h,l,rfl⟩,e⟩
    exact ⟨i,j,y,List.mem_filter.mpr ⟨h,decide_eq_true e⟩,l,rfl⟩

theorem sameNames {d a : Nat} (h : d ≤ a) (R : RawBody) :
    names a (slice d R) = names a R := by
  apply sortedAs
  · exact places_nd _
  · exact sorted _
  · intro k
    rw [← places_mem]
    change k ∈ names a (slice d R) ↔ k ∈ names a R
    rw [memSlice]
    exact ⟨And.left,fun m => ⟨m,Nat.le_trans h ((BM4Bind.member ..).mp m).2⟩⟩

theorem sameBody {d a : Nat} (h : d ≤ a) (R : RawBody) (x : Tree Prior n Key) :
    BM4Bind.body a (slice d R) x = BM4Bind.body a R x := by
  have E : BM4Bind.cut a (slice d R) = BM4Bind.cut a R := by
    funext k; simp only [BM4Bind.cut,sameNames h]
  unfold BM4Bind.body; rw [E]

def Accurate (d : Nat) (p : Spot) (x : Tree Prior n Key) :=
  BM4Bind.Exact (slice d (BM4Open.rawAt p)) x

theorem localOpening (P : Rules) (e : Env Prior) (p q : Spot) (c : Cuts (lvl p) r)
    {x : Tree Prior n Key} {y : Tree Prior (n+1) Key}
    (l : Accurate (floor c) q x) (g : Accurate (floor c) p y) :
    cmp P e n (n+1) BM4Bind.ord (BM4Bind.body (lvl p) (BM4Open.rawAt q) x)
      (act id (n+1) Sum.inl y) = cmp P e n (n+1) compare x y := by
  have E : BM4Open.ClosedAt (lvl p) (slice (floor c) (BM4Open.rawAt p)) := by
    unfold BM4Open.ClosedAt
    rw [sameNames (floorLe c)]
    exact BM4Open.callerClosed p
  rw [← sameBody (floorLe c)]
  exact BM4Open.original P e E l g

theorem raisedBlock (P : Rules) (e : Env Prior) (p q : Spot) (c : Cuts (lvl p) r)
    {x : Tree Prior n Key} (h : Accurate (floor c) q x) :
    BM4Section.fullBlock n (names (lvl p) (BM4Open.rawAt q)).length
      (BM4Bind.body (lvl p) (BM4Open.rawAt q) x) ∧
    (admitted P e n BM4Bind.ord (BM4Bind.body (lvl p) (BM4Open.rawAt q) x) ↔
      admitted P e n compare x) := by
  rw [← sameBody (floorLe c),← sameNames (floorLe c)]
  exact ⟨BM4Bind.full _ h,BM4Bind.legal P e _ h⟩

namespace Trial
theorem repaired (i : Nat) (h : i ≤ 1) :
    Accurate (floor (setting i h)) parent (record (setting i h)) := by
  intro Q
  have E : i = 0 ∨ i = 1 := by omega
  rcases E with rfl|rfl
  · have F : names 0 (slice (floor (setting 0 h)) (BM4Open.rawAt parent)) =
        names 0 (BM4Open.rawAt parent) := sameNames (Nat.le_refl _) _
    rw [F]
    exact (BM4Open.matchesIff _ _).mp boundary.1 Q
  · have E : names 0 (slice (floor (setting 1 h)) (BM4Open.rawAt parent)) = [] := by
      change names 0 (slice 1 (BM4Open.rawAt parent)) = []; decide +kernel
    rw [E]
    change ((∀ _ ∈ prior (setting 1 h) one, True) ∧ (∀ i ∈ ([] : List Key), Q i) ∧
      ∀ z ∈ ([] : List (Kid 0)), BM4Bind.allOf (skip Q) z.2) ↔ _
    simp

end Trial

theorem memberOfPair {X Y : Type} {R : X → Y → Prop} {xs ys} (H : Together R xs ys)
    {x : X} (h : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction H with
  | nil => contradiction
  | @cons a b xs ys m _ ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨b,by simp,m⟩
    obtain ⟨y,k,v⟩ := ih u
    exact ⟨y,List.mem_cons_of_mem _ k,v⟩

def localKeys (c : Cuts b r) (es : Row) :=
  labels c es ++ (current r es).flatMap (fun s =>
    (free s.2.code).filter (fun k => floor c ≤ lev k))

def Balance (r : Nat) :=
  ∀ (p : Spot) (c : Cuts (lvl p) r) (es : Row), col p = r → Built c p es →
    ∀ k, k ∈ localKeys c es ↔ k ∈ names 0 (BM4Open.rawAt p) ∧ floor c ≤ lev k

theorem passed (c : Cuts b r) (R : RawBody) (u : Tree Prior n Key)
    (H : BM4Bind.Exact (slice (floor c) R) u) (Q : Key → Prop) :
    BM4Bind.allOf (skip Q) (BM4Bind.body b R u) ↔
      ∀ k ∈ (free (symbol b R).code).filter (fun k => floor c ≤ lev k), Q k := by
  rw [← sameBody (floorLe c),pointLaw _ _ _ H]
  simp only [List.mem_filter,freeSymbol,memSlice,decide_eq_true_eq]
  grind

theorem eachPair {X Y : Type} {R : X → Y → Prop} {xs ys} (H : Together R xs ys)
    {y : Y} (h : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction H with
  | nil => contradiction
  | @cons a b xs ys m _ ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨a,by simp,m⟩
    obtain ⟨x,k,v⟩ := ih u
    exact ⟨x,List.mem_cons_of_mem _ k,v⟩

theorem balanced {T : Tags} (B : Balance r)
    (n : Nat) (p : Spot) (c : Cuts (lvl p) r) (t : Tree Prior n Key)
    (H : Real T r n p c t) : Accurate (floor c) p t := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨C,es,zs,E,Z,rfl⟩ := H
    intro Q
    have S (k : Key) : k ∈ names 0 (slice (floor c) (BM4Open.rawAt p)) ↔
        k ∈ localKeys c es := (memSlice ..).trans (B p c es C E k).symm
    have G {z s} (m : Match p c (Real T r n) z s) :
        BM4Bind.allOf (skip Q) z.2 ↔
          ∀ k ∈ (free s.2.code).filter (fun k => floor c ≤ lev k), Q k := by
      obtain ⟨v,hv,l,u,_,_,N,R,U⟩ := m
      have K := ih _ _ _ U
      rw [stableFloor c (lvl (point p.good hv)) l] at K
      rw [R,N]
      exact passed c _ _ K Q
    change ((∀ _ ∈ prior c es, True) ∧ (∀ k ∈ labels c es, Q k) ∧
        ∀ z ∈ zs, BM4Bind.allOf (skip Q) z.2) ↔ _
    simp only [S,localKeys,List.mem_append,List.mem_flatMap]
    constructor
    · rintro ⟨_,l,k⟩ i (h|⟨s,h,j⟩)
      · exact l i h
      · obtain ⟨z,hz,m⟩ := eachPair Z h
        exact (G m).mp (k z hz) i j
    · intro L
      refine ⟨fun _ _ => trivial,fun i h => L i (.inl h),?_⟩
      intro z hz
      obtain ⟨s,h,m⟩ := memberOfPair Z hz
      exact (G m).mpr (fun i j => L i (.inr ⟨s,h,j⟩))

namespace Trial
theorem acceptedBoth (i : Nat) (h : i ≤ 1) :
    admitted (rules 1 Coding.tags.book) (BM4Section.prior (env (setting i h)))
      1 compare (record (setting i h)) := by
  let c := setting i h
  let t := head Coding.tags c one ([] : List (Kid 0))
  let e := BM4Section.prior (env c)
  let v := BM4Section.view e t (cross e compare 0 0
    (cmp (rules 1 Coding.tags.book) e 0 0 (ext compare)) t t)
  refine ⟨by simp [head],?_,
    by simp [head]⟩
  apply (checks 1 Coding.tags.book v).mpr
  have E : Coding.tags.book v.tag = wires c one := Coding.tags.read _
  have F : BM4Last.expand Coding.tags.book (selfPair v) false =
      (wires c one).map (liftEntry (Prod.mk false) (Prod.mk false)) := by
    unfold BM4Last.expand
    rw [show (side (selfPair v) false).tag = v.tag from rfl,E]
  rw [E,F]
  have z : i = 0 ∨ i = 1 := by omega
  rcases z with rfl|rfl
  · refine ⟨rfl,?_,?_⟩
    · simp only [one,wires,List.map_cons,List.map_nil,List.forall_mem_singleton]
      exact Nat.le_refl _
    · simp [one,wires]
  · refine ⟨?_,?_,?_⟩
    · change shape 1 ⟨0,[(1,0)],[],⟨[],[],[]⟩⟩ [.inl (.inl 0)] = true
      decide +kernel
    · simp only [one,wires,List.map_cons,List.map_nil,List.forall_mem_singleton]
      change 1 / 2 ≤ 1
      decide
    · simp [one,wires]
end Trial

theorem labelsExactly (c : Cuts b r) (es : Row) (j : Nat) :
    (false,Sum.inr j) ∈ (wires c es).flatMap refs ↔ j < (labels c es).length := by
  rw [mentions]
  constructor
  · rintro (⟨_,_,e⟩|⟨k,h,e⟩)
    · cases e
    · unfold pt at e
      split at e
      · rename_i h'
        cases e
        exact List.idxOf_lt_length_iff.mpr ((memLabels c).mpr ⟨h,h'⟩)
      · cases e
  · intro h
    obtain ⟨t,u⟩ := (memLabels c).mp (List.getElem_mem h)
    right
    refine ⟨_,t,?_⟩
    have d : (labels c es).Nodup := nd _
    simp [pt,u,d.idxOf_getElem j h]

theorem priorND (c : Cuts b r) (es : Row) : (prior c es).Nodup := by
  rw [prior,List.nodup_append]
  refine ⟨List.Pairwise.map Sum.inl ?_ (nd _),List.Pairwise.map Sum.inr ?_ (nd _),?_⟩
  · intro a b h e; cases e; exact h rfl
  · intro a b h e; cases e; exact h rfl
  · intro x hx y hy k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    contradiction

theorem priorExactly (c : Cuts b r) (es : Row) (j : Nat) :
    (∃ g, (g,Sum.inl j) ∈ (wires c es).flatMap refs) ↔ j < (prior c es).length := by
  constructor
  · rintro ⟨g,m⟩
    rcases (mentions ..).mp m with ⟨s,h,e⟩|⟨k,h,e⟩
    · unfold gen at e
      split at e
      · cases e
      · rename_i f
        cases e
        apply List.idxOf_lt_length_iff.mpr
        simp [prior,f]; exact List.mem_flatMap.mp h
    · unfold pt at e
      split at e
      · cases e
      · rename_i f
        cases e
        apply List.idxOf_lt_length_iff.mpr
        simp [prior,f]; exact List.mem_flatMap.mp h
  · intro h
    have E := (priorND c es).idxOf_getElem j h
    have H := List.getElem_mem h
    generalize (prior c es)[j] = x at H E
    rw [prior,List.mem_append] at H
    rcases H with m|m
    · obtain ⟨s,l,rfl⟩ := List.mem_map.mp m
      obtain ⟨t,f⟩ := List.mem_filter.mp (memDistinct.mp l)
      refine ⟨true,(mentions ..).mpr (.inl ⟨s,t,?_⟩)⟩
      simp only [bne_iff_ne] at f
      simp [gen,f,E]
    · obtain ⟨k,l,rfl⟩ := List.mem_map.mp m
      obtain ⟨t,f⟩ := List.mem_filter.mp (memDistinct.mp l)
      refine ⟨false,(mentions ..).mpr (.inr ⟨k,t,?_⟩)⟩
      simp only [bne_iff_ne] at f
      simp [pt,f,E]

-- The remaining hypotheses are on unabstracted nodes and
-- direct edges. No comparison at a new placement is needed.
structure Laws (T : Tags) (r : Nat) (e : Env Prior) : Prop where
  balance : Balance r
  check : ∀ {n p c} {h : Head Prior n Key},
    Real T r (n+1) p c (BM4Open.Ground Prior n h) →
    candidate (rules r T.book) e compare n h
  sign : ∀ {n p c t} {q u} {l : lvl p ≤ lvl q},
    Real T r (n+1) p c t →
    Real T r n q (raiseCut c _ l) u →
    q.w = p.w → caller p.w q.v = some p.v →
    cmp (rules r T.book) e n (n+1) compare u t =
      compare (BM4Open.nativeSign q) (BM4Open.nativeSign p)

theorem admission {T : Tags} {e : Env Prior} (L : Laws T r e)
    (n : Nat) (p : Spot) (c : Cuts (lvl p) r) (t : Tree Prior n Key)
    (H : Real T r n p c t) :
    admitted (rules r T.book) e n compare t := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    have root := balanced L.balance _ _ _ _ H
    have H' := H
    obtain ⟨_,es,zs,E,Z,rfl⟩ := H'
    let P := rules r T.book
    have part (z) (hz : z ∈ zs) :
        fullBlock n z.1 z.2 ∧ admitted P e n BM4Bind.ord z.2 ∧
        BM4Section.opening P e compare n z.2 (head T c es zs) := by
      obtain ⟨s,m,v,hv,l,u,_,Q,N,R,U⟩ := memberOfPair Z hz
      have K := balanced L.balance _ _ _ _ U
      rw [stableFloor c (lvl (point p.good hv)) l] at K
      have G := raisedBlock P e p (point p.good hv) c K
      obtain ⟨k,i⟩ := memCurrent.mp m
      have O := localOpening P e p (point p.good hv) c K root
      have F := L.sign H U rfl Q
      rw [R]
      exact ⟨G.1,G.2.mpr (ih _ _ _ U),O.trans (F.trans (BM4Open.named E k i v hv N))⟩
    exact ⟨fun z hz => ⟨(part z hz).1,(part z hz).2.1⟩,L.check H,
      fun z hz => (part z hz).2.2⟩


#print axioms construct
#print axioms complete
#print axioms labelsExactly
#print axioms priorExactly
#print axioms Coding.tags
#print axioms Trial.generated
#print axioms Trial.boundary
#print axioms Trial.acceptedBoth
#print axioms Trial.repaired
#print axioms balanced
#print axioms admission
end BM4Record
