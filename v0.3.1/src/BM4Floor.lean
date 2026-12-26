import BM4Expand

namespace BM4Floor
open BM4Section BM4Transport BM4Placement BM4Bind BM4Rise BM4Names
open BM4Scan BM4CutWitness BM4Last BM4Supply BM4Record BM4Balance
variable {n m d a b : Nat} {R S : RawBody} {L : List Key}
variable {x : Tree Prior n Key} {y : Tree Prior m Key}

theorem floorNames (d : Nat) (R : RawBody) :
    names 0 (slice d R) = names d R := by
  apply sortedAs
  · exact places_nd _
  · exact sorted _
  · intro k
    rw [← places_mem]
    change k ∈ names 0 (slice d R) ↔ k ∈ names d R
    rw [memSlice,BM4Bind.member d]

theorem floorBody (d : Nat) (R : RawBody) (h : Exact (slice d R) x) :
    BM4Bind.body 0 (slice d R) x = BM4Bind.body d R x := by
  unfold BM4Bind.body
  apply actCongr id _ _ _ _ _ ((h (· ∈ names 0 (slice d R))).mpr (fun _ z => z))
  intro i hi
  have l := ((memSlice ..).mp hi).2
  simp [cut,floorNames,Nat.not_lt.mpr l]

theorem activeExit (da : d ≤ a) (u : MapN) {k : Key} (t : k ∈ names 0 R)
    (l : d ≤ lev k) :
    place (merged L a (slice d R) u) (cut d R k) =
    compress L (place u (cut a R k)) := by
  have H := (memSlice d 0 R k).mpr ⟨t,l⟩
  have E := lookupMerged L a u H
  rw [floorNames] at E
  have U : cut a (slice d R) k = cut a R k := by simp only [cut,sameNames da]
  rw [U] at E
  rw [cut,ite_eq_right (Nat.not_lt.mpr l)]
  exact congrArg Sum.inr E

theorem frozen {k j : Key} (h : lev k < d) (l : d ≤ lev j) (_da : d ≤ a)
    (u : MapN) : ord (.inl k) (place u (cut a R j)) = .lt := by
  unfold cut
  split
  · exact BM4Expand.earlierKey (Nat.lt_of_lt_of_le h l)
  · rfl

theorem pair (da : d ≤ a) (db : d ≤ b) (u v : MapN)
    (H : contains L R) (G : contains L S)
    {k j : Key} (t : k ∈ names 0 R) (z : j ∈ names 0 S) :
    ord (place u (cut a R k)) (place v (cut b S j)) =
    ord (place (merged L a (slice d R) u) (cut d R k))
      (place (merged L b (slice d S) v) (cut d S j)) := by
  by_cases K : d ≤ lev k
  · by_cases J : d ≤ lev j
    · rw [activeExit da u t K,activeExit db v z J]
      exact (BM4Bind.packSign L _ (within a u H t) _ (within b v G z)).symm
    · have h := Nat.lt_of_not_ge J
      rw [activeExit da u t K,show cut b S j = .inl j by simp [cut,Nat.lt_of_lt_of_le h db],
        show cut d S j = .inl j by simp [cut,h]]
      unfold cut
      split
      · exact show compare k j = .gt by
          rw [Std.OrientedOrd.eq_swap,BM4Expand.earlierKey (Nat.lt_of_lt_of_le h K)]; rfl
      · rfl
  · have h := Nat.lt_of_not_ge K
    rw [show cut a R k = .inl k by simp [cut,Nat.lt_of_lt_of_le h da],
        show cut d R k = .inl k by simp [cut,h]]
    by_cases J : d ≤ lev j
    · rw [activeExit db v z J]
      exact frozen h J db v
    · have g := Nat.lt_of_not_ge J
      rw [show cut b S j = .inl j by simp [cut,Nat.lt_of_lt_of_le g db],
          show cut d S j = .inl j by simp [cut,g]]
      rfl

theorem readAtFloor (da : d ≤ a) (db : d ≤ b) (u v : MapN)
    (H : contains L R) (G : contains L S) :
    reads (symbol a R) (symbol b S) (mat u v) =
    reads (symbol d R) (symbol d S)
      (mat (merged L a (slice d R) u) (merged L b (slice d S) v)) := by
  simp only [reads,symbol,abstractBody,List.map_map]
  apply mapped (encode a R) (encode b S) (encode d R) (encode d S)
    (sign (fun p q => compare (u p) (v q)))
    (sign (fun p q => compare (merged L a (slice d R) u p) (merged L b (slice d S) v q)))
  intro i hi j hj
  cases i with
  | node =>
    cases j with
    | node => rfl
    | exit e l j => by_cases z : l < b <;> by_cases w : l < d <;> simp [encode,classify,z,w] <;> rfl
  | exit e k i =>
    cases j with
    | node => by_cases z : k < a <;> by_cases w : k < d <;> simp [encode,classify,z,w] <;> rfl
    | exit f l j =>
      have t : [k]::i ∈ names 0 R := (memNames ..).mpr ⟨e,k,i,hi,Nat.zero_le _,rfl⟩
      have z : [l]::j ∈ names 0 S := (memNames ..).mpr ⟨f,l,j,hj,Nat.zero_le _,rfl⟩
      rw [oneCell,oneCell,pair da db u v H G t z]

theorem sub (d : Nat) (H : contains L R) : contains L (slice d R) :=
  fun i m => H i ((memSlice ..).mp m).1

def check (P : Rules) (e : Env Prior) (d : Nat) (R S : RawBody)
    (x : Tree Prior n Key) (y : Tree Prior m Key) :=
  BM4Placement.test P e compare (BM4Bind.body d R x) (BM4Bind.body d S y)
    (symbol d R) (symbol d S)

theorem oneFloor (P : Rules) (e : Env Prior)
    (h : Exact (slice d R) x) (g : Exact (slice d S) y) :
    check P e d R S x y = true ↔ ∀ a b, d ≤ a → d ≤ b →
    correct P e compare (BM4Bind.body a R x) (BM4Bind.body b S y) (symbol a R) (symbol b S) := by
  rw [check,BM4Placement.testIff]
  constructor
  · intro E a b da db u v U V
    let L := names 0 R ++ names 0 S
    have H : contains L R := fun _ z => List.mem_append_left _ z
    have G : contains L S := fun _ z => List.mem_append_right _ z
    have W := sameSign P e a b u v (sub d H) (sub d G) h g
    rw [sameBody da,sameBody db,floorBody d R h,floorBody d S g] at W
    rw [W,readAtFloor da db u v H G]
    have I := mergedInc (sub d H) a (u:=u) (by rw [sameNames da]; exact U)
    have J := mergedInc (sub d G) b (u:=v) (by rw [sameNames db]; exact V)
    rw [floorNames] at I J
    exact E.2.2.2.2 _ _ I J
  · intro E
    have A := (BM4Bind.full 0 h).1
    have B := (BM4Bind.full 0 g).1
    rw [floorNames,floorBody d R h] at A
    rw [floorNames,floorBody d S g] at B
    exact ⟨fun i z => (BM4Names.full _ i).mp z,fun i z => (BM4Names.full _ i).mp z,
      A,B,E d d (Nat.le_refl _) (Nat.le_refl _)⟩

theorem original (P : Rules) (e : Env Prior)
    (h : Exact (slice d R) x) (g : Exact (slice d S) y)
    (ok : check P e d R S x y = true) :
    cmp P e n m compare x y = direct (R.map (classify 0)) (S.map (classify 0)) := by
  let L := names 0 R ++ names 0 S ++ [[[d]]]
  have H : contains L R := fun _ z => List.mem_append_left _ (List.mem_append_left _ z)
  have G : contains L S := fun _ z => List.mem_append_left _ (List.mem_append_right _ z)
  have D : d ≤ ceiling L := by simp [ceiling,L,lev]; omega
  have E := (oneFloor P e h g).mp ok _ _ D D id id
    (fun _ _ z _ => z) (fun _ _ z _ => z)
  unfold bodySign at E
  rw [← sameBody D R,← sameBody D S,heldAll (sub d H) h,heldAll (sub d G) g,
    BM4Section.comparison P (identical e) n m
    (show carries compare (ext compare) (Sum.inl : Key → Pt) from fun _ _ => rfl) x y] at E
  rw [E,← commonCut (ceiling L)]
  apply onLists
  intro i hi
  have z : i < (names (ceiling L) R).length := (BM4Names.full _ i).mp hi
  rw [unbound H] at z
  exact absurd z (Nat.not_lt_zero i)

variable {T : Tags} {r : Nat} {p q : Spot}

def testAt (T : Tags) (c : Cuts b r) (p q : Spot)
    (x : Tree Prior n Key) (y : Tree Prior m Key) :=
  check (rules r T.book) (priorEnv c) (floor c) (BM4Open.rawAt p) (BM4Open.rawAt q) x y

theorem signs {c : Cuts b r} (h : Accurate (floor c) p x) (g : Accurate (floor c) q y)
    (ok : testAt T c p q x y = true) :
    cmp (rules r T.book) (priorEnv c) n m compare x y =
      compare (BM4Open.nativeSign p) (BM4Open.nativeSign q) :=
  (original _ _ h g ok).trans
    (BM4Names.packSign _ _ (readGood _ _ _ _) (readGood _ _ _ _))

-- One test, applied only to pairs from a single head.
structure Tests (T : Tags) (r : Nat) : Prop where
  siblings : ∀ {i a c es} {zs : List (Kid i)}, Built c a es →
    Together (Match a c (Real T r i)) zs (current r es) →
    ∀ {p q x y} {l : lvl a ≤ lvl p} {k : lvl a ≤ lvl q},
    Real T r i p (raiseCut c _ l) x → Real T r i q (raiseCut c _ k) y →
    p.w = a.w → q.w = a.w → caller a.w p.v = some a.v → caller a.w q.v = some a.v →
    testAt T c p q x y = true
  callerEdge : ∀ {i a c t p x} {l : lvl a ≤ lvl p},
    Real T r (i+1) a c t → Real T r i p (raiseCut c _ l) x →
    p.w = a.w → caller a.w p.v = some a.v → testAt T c p a x t = true

theorem raised {c : Cuts b r} {l : b ≤ lvl p}
    (h : Real T r n p (raiseCut c _ l) x) : Accurate (floor c) p x := by
  have K := exactSupport h
  rw [stableFloor c (lvl p) l] at K
  exact K

theorem bodies (A : Tests T r) : BM4Expand.BodyLaw T r := by
  intro i a c es zs B Z j k hj hk u v f g U V
  have M := atIndex Z j
  have N := atIndex Z k
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem u] at M
  rw [List.getElem?_eq_getElem hk,List.getElem?_eq_getElem v] at N
  cases M with | some s =>
    cases N with | some t =>
      obtain ⟨p,hp,l,x,_,P,J,F,X⟩ := s
      obtain ⟨q,hq,o,y,_,Q,K,G,Y⟩ := t
      have E := A.siblings B Z X Y rfl rfl P Q
      have D := (oneFloor _ _ (raised X) (raised Y)).mp E _ _ (floorLe c) (floorLe c)
      rw [J] at U
      rw [K] at V
      rw [J,K,F,G]
      exact D f g U V

theorem admit (A : Tests T r) {c : Cuts (lvl p) r} (h : Real T r n p c x) :
    admitted (rules r T.book) (priorEnv c) n compare x := by
  apply BM4Expand.admission (bodies A) _ h
  intro i a d t q u l H G w edge
  exact signs (raised G) (exactSupport H) (A.callerEdge H G w edge)

#print axioms oneFloor
#print axioms original
#print axioms bodies
#print axioms admit

namespace Example
open BM4Record.Trial
def c := setting 1 (by decide)
def t := record c
def trial (i : Nat) := check (rules 1 Coding.tags.book) (priorEnv c) i
  (BM4Open.rawAt parent) (BM4Open.rawAt parent) t t

theorem boundary : trial 1 = true ∧ trial 0 = false := by
  simp only [trial,check,BM4Placement.test,bodySign,BM4Bind.body,
    t,record,rowTree,BM4Open.Ground,head,BM4Section.act,Sum.map_inr,BM4Section.frame,cmp,rules,compareHeads,
    BM4Last.expand,side,BM4Section.view,Bool.false_eq_true,↓reduceIte,Coding.tags.read]
  decide +kernel
end Example
end BM4Floor
