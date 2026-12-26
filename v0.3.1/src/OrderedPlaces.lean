import StructuredPlaces
import NormalizedCross

/- Structured point occurrences, including repetitions.
   Their canonical indices are in point order, whereas
   StructuredPlaces uses first occurrence for names. -/
namespace OrderedPlaces
open StructuredPlaces
variable {I J X Y : Type}

structure Order (X : Type) where
  sign : X → X → Ordering
  eq : ∀ a b, sign a b = .eq ↔ a = b
  rev : ∀ a b, sign b a = (sign a b).swap
  trans : ∀ a b c, sign a b = .lt → sign b c = .lt → sign a c = .lt

def Order.le (o : Order X) (a b : X) := decide (o.sign a b ≠ .gt)

theorem Order.self (o : Order X) (a : X) : o.sign a a = .eq :=
  (o.eq a a).mpr rfl

theorem Order.total (o : Order X) (a b : X) : (o.le a b || o.le b a) = true := by
  unfold le
  rw [o.rev a b]
  cases o.sign a b <;> rfl

theorem Order.chain (o : Order X) (a b c : X) :
    o.le a b → o.le b c → o.le a c := by
  simp only [le,decide_eq_true_eq]
  intro h k
  cases e : o.sign a b with
  | gt => contradiction
  | eq => exact ((o.eq _ _).mp e).symm ▸ k
  | lt =>
    cases f : o.sign b c with
    | gt => contradiction
    | eq => exact (o.eq _ _).mp f ▸ h
    | lt => rw [o.trans a b c e f]; decide

structure Shape (I : Type) where
  size : Nat
  slot : I → Fin size
  onto : ∀ k, ∃ i, slot i = k

structure Record (I : Type) (o : Order X) where
  shape : Shape I
  point : Fin shape.size → X
  inc : NormalizedCross.increasing o.sign point

variable {o : Order X} {p : Order Y}

def read (z : Record I o) : I → X := z.point ∘ z.shape.slot

theorem support (z : Record I o) (a : X) :
    (∃ j, z.point j = a) ↔ ∃ i, read z i = a := by
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,h⟩ := z.shape.onto j
    exact ⟨i,congrArg z.point h⟩
  · rintro ⟨i,rfl⟩
    exact ⟨z.shape.slot i,rfl⟩

theorem pointInj (z : Record I o) : Function.Injective z.point := by
  intro i j h
  have e := NormalizedCross.internal o.sign z.point o.self o.rev z.inc i j
  rw [h,o.self] at e
  exact Fin.ext (Nat.compare_eq_eq.mp e)

theorem pointOrder (z : Record I o) :
    (List.ofFn z.point).Pairwise (fun a b => o.sign a b = .lt) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact z.inc _ _ h

theorem pointDistinct (z : Record I o) : (List.ofFn z.point).Nodup := by
  apply List.Pairwise.imp _ (pointOrder z)
  intro a b h e
  rw [e,o.self] at h
  contradiction

-- Avoid the choice dependency of List.perm_ext_iff_of_nodup.
private theorem sameList {l k : List X}
    (a : l.Pairwise (fun i j => o.sign i j = .lt))
    (b : k.Pairwise (fun i j => o.sign i j = .lt))
    (h : ∀ i, i ∈ l ↔ i ∈ k) : l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons j k => exact False.elim (List.not_mem_nil ((h j).mpr List.mem_cons_self))
  | cons i l ih =>
    cases k with
    | nil => exact False.elim (List.not_mem_nil ((h i).mp List.mem_cons_self))
    | cons j k =>
      obtain ⟨al,at'⟩ := List.pairwise_cons.mp a
      obtain ⟨bl,bt⟩ := List.pairwise_cons.mp b
      have e : i = j := by
        rcases List.mem_cons.mp ((h i).mp List.mem_cons_self) with e|u
        · exact e
        rcases List.mem_cons.mp ((h j).mpr List.mem_cons_self) with e|v
        · exact e.symm
        have f := bl i u
        rw [o.rev i j,al j v] at f
        contradiction
      subst j
      refine congrArg (List.cons i) (ih at' bt ?_)
      intro x
      constructor
      · intro m
        rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ m)) with e|t
        · have q := al x m
          rw [e,o.self] at q
          contradiction
        · exact t
      · intro m
        rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ m)) with e|t
        · have q := bl x m
          rw [e,o.self] at q
          contradiction
        · exact t

theorem unique (z w : Record I o) (h : read z = read w) : z = w := by
  have u := sameList (pointOrder z) (pointOrder w)
    (fun a => by rw [List.mem_ofFn,List.mem_ofFn,support,support,h])
  have inj := pointInj z
  obtain ⟨⟨n,s,c⟩,v,i⟩ := z
  obtain ⟨⟨m,t,d⟩,w,j⟩ := w
  change List.ofFn v = List.ofFn w at u
  have k : n = m := by simpa using congrArg List.length u
  subst m
  have vw : v = w := by
    funext a
    have e := congrArg (fun l : List X => l[a.val]?) u
    simpa [List.getElem?_ofFn,a.isLt] using e
  subst w
  have st : s = t := funext fun a => inj (congrFun h a)
  subst t
  rfl

section
variable [DecidableEq X]

def sorted (o : Order X) (l : Listing I) (x : I → X) :=
  (names l x).mergeSort o.le

theorem sortedMem (l : Listing I) (x : I → X) (a : X) :
    a ∈ sorted o l x ↔ ∃ i, x i = a := by
  rw [sorted,(List.mergeSort_perm _ _).mem_iff,names,
    BM4Table.distinctMem,List.mem_map]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,l.covers i,h⟩⟩

theorem sortedDistinct (l : Listing I) (x : I → X) : (sorted o l x).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (BM4Table.distinctNodup _)

theorem sortedInc (l : Listing I) (x : I → X) :
    NormalizedCross.increasing o.sign (sorted o l x).get := by
  intro i j h
  have a := List.pairwise_iff_getElem.mp
    (List.pairwise_mergeSort o.chain o.total (names l x)) i.val j.val i.isLt j.isLt h
  have b := List.pairwise_iff_getElem.mp
    (sortedDistinct (o:=o) l x) i.val j.val i.isLt j.isLt h
  change o.le ((sorted o l x).get i) ((sorted o l x).get j) = true at a
  unfold Order.le at a
  have ne := of_decide_eq_true a
  cases e : o.sign ((sorted o l x).get i) ((sorted o l x).get j) with
  | lt => rfl
  | eq => exact False.elim (b ((o.eq _ _).mp e))
  | gt => contradiction

def slot (o : Order X) (l : Listing I) (x : I → X) (i : I) : Fin (sorted o l x).length :=
  ⟨_,List.idxOf_lt_length_of_mem ((sortedMem l x (x i)).mpr ⟨i,rfl⟩)⟩

theorem atSlot (l : Listing I) (x : I → X) (i : I) :
    (sorted o l x).get (slot o l x i) = x i :=
  List.getElem_idxOf (slot o l x i).isLt

theorem slotOnto (o : Order X) (l : Listing I) (x : I → X)
    (j : Fin (sorted o l x).length) : ∃ i, slot o l x i = j := by
  obtain ⟨i,h⟩ := (sortedMem (o:=o) l x _).mp (List.get_mem _ j)
  exact ⟨i,Fin.ext (((sortedDistinct (o:=o) l x).getElem_inj
    (hi := (slot o l x i).isLt) (hj := j.isLt)).mp ((atSlot l x i).trans h))⟩

def normalize (o : Order X) (l : Listing I) (x : I → X) : Record I o :=
  ⟨⟨_,slot o l x,slotOnto o l x⟩,(sorted o l x).get,sortedInc l x⟩

theorem read_normalize (o : Order X) (l : Listing I) (x : I → X) :
    read (normalize o l x) = x := funext (atSlot l x)

theorem normalize_read (l : Listing I) (z : Record I o) : normalize o l (read z) = z :=
  unique _ _ (read_normalize o l _)
end

def move (f : X → Y) (hf : ∀ a b, p.sign (f a) (f b) = o.sign a b)
    (z : Record I o) : Record I p :=
  ⟨z.shape, f ∘ z.point, fun i j h => (hf _ _).trans (z.inc i j h)⟩

theorem natural [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (hf : ∀ a b, p.sign (f a) (f b) = o.sign a b) (l : Listing I) (x : I → X) :
    normalize p l (f ∘ x) = move f hf (normalize o l x) := by
  apply unique
  rw [read_normalize]
  change f ∘ x = f ∘ read (normalize o l x)
  rw [read_normalize]

abbrev Matrix (I : Type) := I → I → Ordering

def internal (a : Shape I) : Matrix I :=
  fun i j => compare (a.slot i).val (a.slot j).val

theorem internalSign (z : Record I o) :
    internal z.shape = fun i j => o.sign (read z i) (read z j) :=
  funext fun _ => funext fun _ =>
    NormalizedCross.internal o.sign z.point o.self o.rev z.inc _ _

def full (a : Shape I) (b : Shape J) (r : NormalizedCross.Cross a.size b.size) :
    Matrix (I ⊕ J) :=
  let g := Sum.map a.slot b.slot
  fun i j => NormalizedCross.expand r (g i) (g j)

def rectangle (z : Record I o) (w : Record J o) :=
  fun i j => o.sign (z.point i) (w.point j)

theorem jointSign (z : Record I o) (w : Record J o) :
    full z.shape w.shape (rectangle z w) =
      let x := Sum.elim (read z) (read w)
      fun i j => o.sign (x i) (x j) := by
  have e := NormalizedCross.reconstruct o.sign z.point w.point o.self o.rev z.inc w.inc
  change NormalizedCross.expand (rectangle z w) = _ at e
  unfold full
  rw [e]
  funext i j
  cases i <;> cases j <;> rfl

#print axioms natural
#print axioms jointSign
#print axioms read_normalize
#print axioms normalize_read
end OrderedPlaces
