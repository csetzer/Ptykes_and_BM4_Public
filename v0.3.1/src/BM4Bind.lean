import BM4Supply
import BM4Placement

namespace BM4Bind
open BM4Section BM4Transport BM4Last BM4Names BM4Rise BM4Placement
variable {A X Y : Type} {n m : Nat}

def allOf (Q : X → Prop) (t : Tree A n X) :=
  covers (fun _ => True) n Q t

theorem restrictTree {Q : X → Prop} {t : Tree A n X} (h : allOf Q t) :
    ∃ z : Tree A n (Subtype Q), act id n Subtype.val z = t := by
  apply (rawImage (id : A → A) n (@Subtype.val X Q) t).mpr
  have E : imageOf (@Subtype.val X Q) = Q := by
    funext x
    exact propext ⟨by rintro ⟨y,rfl⟩; exact y.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have F : imageOf (id : A → A) = fun _ => True := by
    funext x; simp [imageOf]
  rw [E,F]
  exact h

theorem localCmp (P : Rules) (e : Env A) (c : Cmp X) (d : Cmp Y)
    (f : X → Y) {Q : X → Prop} {x : Tree A n X} {y : Tree A m X}
    (l : allOf Q x) (r : allOf Q y)
    (h : ∀ i, Q i → ∀ j, Q j → d (f i) (f j) = c i j) :
    cmp P e n m d (act id n f x) (act id m f y) = cmp P e n m c x y := by
  obtain ⟨u,rfl⟩ := restrictTree l
  obtain ⟨v,rfl⟩ := restrictTree r
  let k : Cmp (Subtype Q) := fun i j => c i.val j.val
  rw [compose,compose]
  exact (BM4Section.comparison P (identical e) n m
    (show carries k d (f ∘ Subtype.val) from fun i j => h _ i.property _ j.property) u v).trans
    (BM4Section.comparison P (identical e) n m
      (show carries k c Subtype.val from fun _ _ => rfl) u v).symm

abbrev Pt := Key ⊕ Nat
def ord : Cmp Pt := ext compare
def cut (b : Nat) (r : RawBody) (x : Key) : Pt :=
  if BM4Supply.lev x < b then .inl x else .inr ((names b r).idxOf x)

def Exact (r : RawBody) (x : Tree A n Key) :=
  ∀ Q, allOf Q x ↔ ∀ k ∈ names 0 r, Q k

def body (b : Nat) (r : RawBody) (x : Tree A n Key) :=
  act id n (cut b r) x

theorem member (b : Nat) (r : RawBody) (x : Key) :
    x ∈ names b r ↔ x ∈ names 0 r ∧ b ≤ BM4Supply.lev x := by
  rw [memNames,memNames]
  constructor
  · rintro ⟨d,k,y,h,l,rfl⟩
    exact ⟨⟨d,k,y,h,Nat.zero_le _,rfl⟩,l⟩
  · rintro ⟨⟨d,k,y,h,_,rfl⟩,l⟩
    exact ⟨d,k,y,h,l,rfl⟩


variable {r s : RawBody} {x : Tree A n Key} {y : Tree A m Key}

theorem ranked (b : Nat) (i j : Key) (hi : i ∈ names b r) (hj : j ∈ names b r) :
    compare ((names b r).idxOf i) ((names b r).idxOf j) = compare i j :=
  rankSign (args (r.map (classify b))) i j ((places_mem _ _).mp hi) ((places_mem _ _).mp hj)

theorem separated {i j : Key} (hi : i ∈ names 0 r) (hj : j ∈ names 0 s)
    (h : BM4Supply.lev i < BM4Supply.lev j) : compare i j = .lt := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (memNames _ _ _).mp hi
  obtain ⟨_,_,_,_,_,rfl⟩ := (memNames _ _ _).mp hj
  exact below _ _ _ _ h

theorem faithful (b : Nat) (i : Key) (hi : i ∈ names 0 r)
    (j : Key) (hj : j ∈ names 0 r) : ord (cut b r i) (cut b r j) = compare i j := by
  unfold cut
  split <;> split
  · rfl
  · exact (separated hi hj (by omega)).symm
  · rw [Std.OrientedOrd.eq_swap (a:=i) (b:=j),separated hj hi (by omega)]; rfl
  · exact ranked b i j ((member ..).mpr ⟨hi,by omega⟩) ((member ..).mpr ⟨hj,by omega⟩)

theorem legal (P : Rules) (e : Env A) (b : Nat) (h : Exact r x) :
    admitted P e n ord (body b r x) ↔ admitted P e n compare x := by
  obtain ⟨u,rfl⟩ := restrictTree ((h (· ∈ names 0 r)).mpr (fun _ z => z))
  let k : Cmp {i // i ∈ names 0 r} := fun i j => compare i.val j.val
  unfold body
  rw [compose]
  exact (admission P (identical e) n
    (show carries k ord (cut b r ∘ Subtype.val) from
      fun i j => faithful b _ i.property _ j.property) u).trans
    (admission P (identical e) n (show carries k compare Subtype.val from fun _ _ => rfl) u).symm

theorem full (b : Nat) (h : Exact r x) :
    fullBlock n (names b r).length (body b r x) := by
  have E (Q : Pt → Prop) : allOf Q (body b r x) ↔ ∀ i ∈ names 0 r, Q (cut b r i) :=
    (covMap id n (cut b r) (fun _ => True) Q x).trans (h _)
  constructor
  · apply (E _).mpr
    intro i hi
    unfold cut
    split
    · trivial
    · exact List.idxOf_lt_length_iff.mpr ((member ..).mpr ⟨hi,by omega⟩)
  · intro j hj z
    have H := (member b r _).mp (List.getElem_mem hj)
    have G := (E _).mp z _ H.1
    rw [cut,ite_eq_right (Nat.not_lt.mpr H.2)] at G
    exact G ((places_nd (args (r.map (classify b)))).idxOf_getElem j hj)

def shift (xs : List Key) : Pt → Pt
  | .inl k => if k ∈ xs then .inr (xs.idxOf k) else .inl k
  | .inr j => .inr (j + xs.length)

theorem stage (a b : Nat) (l : a ≤ b) (h : Exact r x) :
    act id n (shift (earlier a (symbol b r))) (body b r x) = body a r x := by
  unfold body
  rw [compose]
  apply actCongr id _ _ _ _ _ ((h (· ∈ names 0 r)).mpr (fun _ z => z))
  intro i hi
  have M : i ∈ earlier a (symbol b r) ↔ a ≤ BM4Supply.lev i ∧ BM4Supply.lev i < b := by
    obtain ⟨d,k,y,w,_,rfl⟩ := (memNames ..).mp hi
    rw [memEarlier]
    constructor
    · rintro ⟨_,j,_,_,p,q,z⟩
      simp at z
      exact z.1 ▸ And.intro p q
    · exact fun z => ⟨d,k,y,w,z.1,z.2,rfl⟩
  simp only [Function.comp_apply,cut,splitTuple a b l r,List.idxOf_append,M]
  split <;> simp only [shift,M] <;> grind


def pack (L : List Key) : Pt → Nat
  | .inl k => (places L).idxOf k
  | .inr j => j + (places L).length

def inScope (L : List Key) : Pt → Prop := Sum.elim (· ∈ L) (fun _ => True)

theorem packSign (L : List Key) (i : Pt) (hi : inScope L i)
    (j : Pt) (hj : inScope L j) :
    ord (.inr (pack L i)) (.inr (pack L j)) = ord i j := by
  cases i with
  | inl k =>
    have h := List.idxOf_lt_length_iff.mpr ((places_mem k L).mpr hi)
    cases j with
    | inl l => exact rankSign L k l hi hj
    | inr j => exact Nat.compare_eq_lt.mpr (Nat.lt_of_lt_of_le h (Nat.le_add_left _ _))
  | inr i =>
    cases j with
    | inl l =>
      have h := List.idxOf_lt_length_iff.mpr ((places_mem l L).mpr hj)
      exact Nat.compare_eq_gt.mpr (Nat.lt_of_lt_of_le h (Nat.le_add_left _ _))
    | inr j =>
      change compare (i + (places L).length) (j + (places L).length) = compare i j
      simp [Nat.compare_eq_ite_lt]

def merged (L : List Key) (a : Nat) (r : RawBody) (u : MapN) (i : Nat) :=
  pack L (place u (cut a r ((names 0 r)[i]?.getD [])))

theorem lookupMerged (L : List Key) (a : Nat) (u : MapN) {k : Key} (h : k ∈ names 0 r) :
    merged L a r u ((names 0 r).idxOf k) = pack L (place u (cut a r k)) := by
  have t := List.idxOf_lt_length_iff.mpr h
  simp [merged,List.getElem?_eq_getElem t,List.getElem_idxOf t]

def contains (L : List Key) (r : RawBody) := ∀ i ∈ names 0 r, i ∈ L
variable {L : List Key}

theorem within (a : Nat) (u : MapN) (H : contains L r)
    {i : Key} (h : i ∈ names 0 r) : inScope L (place u (cut a r i)) := by
  unfold cut
  split
  · exact H _ h
  · trivial

theorem mergedInc (H : contains L r) (a : Nat) {u : MapN} (U : inc (names a r).length u) :
    inc (names 0 r).length (merged L a r u) := by
  intro i j ij hj
  have hi : i < (names 0 r).length := by omega
  have l := List.getElem_mem hi
  have k := List.getElem_mem hj
  have p := packSign L _ (within a u H l) _ (within a u H k)
  simp only [merged,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
  apply Nat.compare_eq_lt.mp
  apply p.trans
  have f := faithful a _ l _ k
  have z : compare (names 0 r)[i] (names 0 r)[j] = .lt :=
    increasing (args (r.map (classify 0))) i j hi hj ij
  rw [z] at f
  unfold cut at f ⊢
  split <;> split <;> simp_all only [ite_true,ite_false]
  · exact f
  · rfl
  · contradiction
  · exact Nat.compare_eq_lt.mpr (U _ _ (Nat.compare_eq_lt.mp f)
      (List.idxOf_lt_length_iff.mpr ((member ..).mpr ⟨k,by omega⟩)))



def compress (L : List Key) (p : Pt) : Pt := .inr (pack L p)

theorem fits (a : Nat) (u : MapN) (H : contains L r) (h : Exact r x) :
    allOf (inScope L) (act id n (place u) (body a r x)) := by
  unfold allOf body
  rw [compose,covMap]
  exact (h _).mpr (fun _ z => within a u H z)

theorem collapse (a : Nat) (u : MapN) (L : List Key) (h : Exact r x) :
    act id n (compress L) (act id n (place u) (body a r x)) =
      act id n (place (merged L a r u)) (body 0 r x) := by
  unfold body
  rw [compose,compose,compose]
  apply actCongr id _ _ _ _ _ ((h (· ∈ names 0 r)).mpr (fun _ z => z))
  intro i hi
  simp only [Function.comp_apply,cut,Nat.not_lt_zero,ite_false,place,Sum.map_inr]
  exact congrArg Sum.inr (lookupMerged L a u hi).symm

theorem sameSign (P : Rules) (e : Env A) (a b : Nat) (u v : MapN)
    (H : contains L r) (G : contains L s) (h : Exact r x) (g : Exact s y) :
    bodySign P e compare (body a r x) (body b s y) u v =
    bodySign P e compare (body 0 r x) (body 0 s y) (merged L a r u) (merged L b s v) := by
  have E := localCmp P e ord ord (compress L) (fits a u H h) (fits b v G g) (packSign L)
  rw [collapse _ _ _ h,collapse _ _ _ g] at E
  exact E.symm


def encode (a : Nat) (r : RawBody) (z : Raw) :=
  BM4Names.change (names a r).idxOf (classify a z)

theorem oneCell (a b : Nat) (u v : MapN) (d k e l : Nat) (i j : Key) :
    sign (fun p q => compare (u p) (v q)) (encode a r (.exit d k i))
      (encode b s (.exit e l j)) =
    (compare d e).then (ord (place u (cut a r ([k]::i))) (place v (cut b s ([l]::j)))) := by
  by_cases h : k < a <;> by_cases g : l < b <;>
    simp [encode,classify,h,g,cut,BM4Supply.lev,BM4Names.change,sign,dep,payload,
      ord,ext,sumCmp,place]

theorem cellSign (a b : Nat) (u v : MapN) (H : contains L r) (G : contains L s)
    (i : Raw) (hi : i ∈ r) (j : Raw) (hj : j ∈ s) :
    sign (fun p q => compare (u p) (v q)) (encode a r i) (encode b s j) =
    sign (fun p q => compare (merged L a r u p) (merged L b s v q))
      (encode 0 r i) (encode 0 s j) := by
  cases i with
  | node =>
    cases j with
    | node => rfl
    | exit e l j => by_cases z : l < b <;> simp [encode,classify,z] <;> rfl
  | exit d k i =>
    cases j with
    | node => by_cases z : k < a <;> simp [encode,classify,z] <;> rfl
    | exit e l j =>
      have t : [k]::i ∈ names 0 r := (memNames ..).mpr ⟨d,k,i,hi,Nat.zero_le _,rfl⟩
      have z : [l]::j ∈ names 0 s := (memNames ..).mpr ⟨e,l,j,hj,Nat.zero_le _,rfl⟩
      rw [oneCell,oneCell]
      simp only [cut,Nat.not_lt_zero,ite_false,place,Sum.map_inr,
        lookupMerged L a u t,lookupMerged L b v z]
      exact congrArg (compare d e).then (packSign L _ (within a u H t) _ (within b v G z)).symm

theorem mapped {B : Type} (f g : Raw → B) (p q : Raw → B) (c d : Cmp B)
    (h : ∀ i ∈ r, ∀ j ∈ s, c (f i) (g j) = d (p i) (q j)) :
    List.compareLex c (r.map f) (s.map g) = List.compareLex d (r.map p) (s.map q) := by
  induction r generalizing s with
  | nil => cases s <;> rfl
  | cons i r ih =>
    cases s with
    | nil => rfl
    | cons j s =>
      simp only [List.map_cons,List.compareLex_cons_cons]
      rw [h i (by simp) j (by simp),ih (s:=s)
        (fun _ x _ y => h _ (List.mem_cons_of_mem _ x) _ (List.mem_cons_of_mem _ y))]

theorem sameRead (a b : Nat) (u v : MapN) (H : contains L r) (G : contains L s) :
    reads (symbol a r) (symbol b s) (mat u v) =
    reads (symbol 0 r) (symbol 0 s) (mat (merged L a r u) (merged L b s v)) := by
  simp only [reads,symbol,abstractBody,List.map_map]
  exact mapped (encode a r) (encode b s) (encode 0 r) (encode 0 s)
    (sign (fun p q => compare (u p) (v q)))
    (sign (fun p q => compare (merged L a r u p) (merged L b s v q)))
    (cellSign a b u v H G)


theorem transfer (P : Rules) (e : Env A) (h : Exact r x) (g : Exact s y)
    (base : correct P e compare (body 0 r x) (body 0 s y) (symbol 0 r) (symbol 0 s))
    (a b : Nat) :
    correct P e compare (body a r x) (body b s y) (symbol a r) (symbol b s) := by
  intro u v U V
  let L := names 0 r ++ names 0 s
  have H : contains L r := fun _ z => List.mem_append_left _ z
  have G : contains L s := fun _ z => List.mem_append_right _ z
  rw [sameSign P e a b u v H G h g,sameRead a b u v H G]
  exact base _ _ (mergedInc H a U) (mergedInc G b V)

theorem oneTest (P : Rules) (e : Env A) (h : Exact r x) (g : Exact s y) :
    test P e compare (body 0 r x) (body 0 s y) (symbol 0 r) (symbol 0 s) = true ↔
      ∀ a b, correct P e compare (body a r x) (body b s y) (symbol a r) (symbol b s) := by
  rw [BM4Placement.testIff]
  constructor
  · exact fun H => transfer P e h g H.2.2.2.2
  · exact fun H => ⟨fun i z => (BM4Names.full _ i).mp z,fun i z => (BM4Names.full _ i).mp z,
      (full 0 h).1,(full 0 g).1,H 0 0⟩

#print axioms legal
#print axioms full
#print axioms stage
#print axioms oneTest


def ceiling (L : List Key) := (L.map BM4Supply.lev).sum + 1

theorem beyond (H : contains L r) {i : Key} (hi : i ∈ names 0 r) :
    BM4Supply.lev i < ceiling L := by
  apply Nat.lt_succ_of_le
  have z := H i hi
  clear H
  induction L with
  | nil => contradiction
  | cons j L ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp z with rfl|t
    · omega
    · exact Nat.le_trans (ih t) (Nat.le_add_left _ _)

theorem heldAll (H : contains L r) (h : Exact r x) :
    act id n (place id) (body (ceiling L) r x) =
      act id n (Sum.inl : Key → Pt) x := by
  unfold body
  rw [compose]
  apply actCongr id _ _ _ _ _ ((h (· ∈ names 0 r)).mpr (fun _ z => z))
  intro i hi
  simp [cut,beyond H hi,place]

theorem unbound (H : contains L r) : names (ceiling L) r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨z,k⟩ := (member ..).mp hi
  exact Nat.not_lt.mpr k (beyond H z)

theorem native (P : Rules) (e : Env A) (h : Exact r x) (g : Exact s y)
    (ok : test P e compare (body 0 r x) (body 0 s y) (symbol 0 r) (symbol 0 s) = true) :
    cmp P e n m compare x y = direct (r.map (classify 0)) (s.map (classify 0)) := by
  let L := names 0 r ++ names 0 s
  have H : contains L r := fun _ z => List.mem_append_left _ z
  have G : contains L s := fun _ z => List.mem_append_right _ z
  have E := (oneTest P e h g).mp ok (ceiling L) (ceiling L) id id
    (fun _ _ z _ => z) (fun _ _ z _ => z)
  unfold bodySign at E
  rw [heldAll H h,heldAll G g,BM4Section.comparison P (identical e) n m
    (show carries compare (ext compare) (Sum.inl : Key → Pt) from fun _ _ => rfl) x y] at E
  rw [E,← commonCut (ceiling L)]
  apply onLists
  intro i hi
  have z : i < (names (ceiling L) r).length := (BM4Names.full _ i).mp hi
  rw [unbound H] at z
  exact absurd z (Nat.not_lt_zero i)

#print axioms native
end BM4Bind
