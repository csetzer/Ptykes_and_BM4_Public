import BM4TableNames

/- Version 3 supplies an enumeration of the positions,
   including dependent rows. A second operation identifies
   equal positive names. Keep the original positions as
   the domain of the map to the resulting support. -/
namespace StructuredPlaces
open BM4Table
variable {I J X Y : Type}

structure Listing (I : Type) where
  order : List I
  covers : ∀ i, i ∈ order

def numbered (n : Nat) (d : Fin n → I) (e : I → Fin n)
    (de : ∀ i, d (e i) = i) : Listing I where
  order := (List.finRange n).map d
  covers i := List.mem_map.mpr ⟨e i, List.mem_finRange _, de i⟩

def rows (l : Listing I) {B : I → Type} (r : ∀ i, Listing (B i)) :
    Listing (Σ i, B i) where
  order := l.order.flatMap fun i => (r i).order.map (Sigma.mk i)
  covers
    | ⟨i,j⟩ => List.mem_flatMap.mpr
        ⟨i, l.covers i, List.mem_map.mpr ⟨j, (r i).covers j, rfl⟩⟩

/-- The equality pattern is stored in the symbol.
    The tuple of distinct names belongs to its application. -/
structure Shape (l : Listing I) where
  size : Nat
  slot : I → Fin size
  first : distinct (l.order.map slot) = List.finRange size

structure Record (l : Listing I) (X : Type) where
  shape : Shape l
  name : Fin shape.size → X
  inj : Function.Injective name

variable {l : Listing I} {m : Listing J}

def read (z : Record l X) : I → X := z.name ∘ z.shape.slot

theorem coversSlot (s : Shape l) (j : Fin s.size) : ∃ i, s.slot i = j := by
  have h := List.mem_finRange j
  rw [← s.first,distinctMem,List.mem_map] at h
  obtain ⟨i,_,e⟩ := h
  exact ⟨i,e⟩

private theorem mapRange (a : List X) :
    (List.finRange a.length).map a.get = a := by
  apply List.ext_getElem
  · simp
  · intro i h k
    rw [List.getElem_map,List.getElem_finRange]
    rfl

private theorem injectGet {a : List X} (h : a.Nodup) : Function.Injective a.get :=
  fun {i j} e => Fin.ext ((h.getElem_inj (hi:=i.isLt) (hj:=j.isLt)).mp e)

variable [DecidableEq X]

def names (l : Listing I) (x : I → X) := distinct (l.order.map x)

def rank (l : Listing I) (x : I → X) (i : I) : Fin (names l x).length :=
  ⟨(names l x).idxOf (x i),List.idxOf_lt_length_of_mem
    (distinctMem.mpr (List.mem_map.mpr ⟨i,l.covers i,rfl⟩))⟩

theorem nameRank (l : Listing I) (x : I → X) (i : I) :
    (names l x).get (rank l x i) = x i :=
  List.getElem_idxOf (rank l x i).isLt

theorem firstUse (l : Listing I) (x : I → X) :
    distinct (l.order.map (rank l x)) = List.finRange (names l x).length := by
  have h : Function.Injective (names l x).get := injectGet (distinctNodup _)
  apply (List.map_inj_right (f:=(names l x).get) (fun _ _ e => h e)).mp
  rw [mapRange, ← distinctMap _ h, List.map_map]
  exact congrArg distinct (List.map_congr_left fun i _ => nameRank l x i)

def normalize (l : Listing I) (x : I → X) : Record l X :=
  ⟨⟨_,rank l x,firstUse l x⟩, (names l x).get, injectGet (distinctNodup _)⟩

theorem read_normalize (l : Listing I) (x : I → X) :
    read (normalize l x) = x := funext (nameRank l x)

theorem nameList (z : Record l X) :
    names l (read z) = (List.finRange z.shape.size).map z.name := by
  rw [names,read,← List.map_map,distinctMap _ z.inj,z.shape.first]

theorem unique (z w : Record l X) (h : read z = read w) : z = w := by
  have t := (nameList z).symm.trans ((congrArg (names l) h).trans (nameList w))
  obtain ⟨⟨n,s,b⟩,u,a⟩ := z
  obtain ⟨⟨k,r,c⟩,v,d⟩ := w
  change (List.finRange n).map u = (List.finRange k).map v at t
  have e : n = k := by simpa using congrArg List.length t
  subst k
  have uv : u = v := funext fun i => List.map_inj_left.mp t i (List.mem_finRange i)
  subst v
  have sr : s = r := funext fun i => a (congrFun h i)
  subst r
  rfl

theorem normalize_read (z : Record l X) : normalize l (read z) = z :=
  unique _ _ (read_normalize l _)

def move (f : X → Y) (inj : Function.Injective f) (z : Record l X) : Record l Y :=
  ⟨z.shape, f ∘ z.name, fun {_ _} h => z.inj (inj h)⟩

theorem natural [DecidableEq Y] (f : X → Y) (inj : Function.Injective f)
    (l : Listing I) (x : I → X) :
    normalize l (f ∘ x) = move f inj (normalize l x) := by
  apply unique
  rw [read_normalize]
  change f ∘ x = f ∘ read (normalize l x)
  rw [read_normalize]

omit [DecidableEq X] in
theorem kernel (z : Record l X) (i j : I) :
    z.shape.slot i = z.shape.slot j ↔ read z i = read z j :=
  ⟨congrArg z.name,fun h => z.inj h⟩

omit [DecidableEq X] in
theorem exactSupport (z : Record l X) (a : X) :
    (∃ j, z.name j = a) ↔ ∃ i, read z i = a := by
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,h⟩ := coversSlot z.shape j
    exact ⟨i,congrArg z.name h⟩
  · rintro ⟨i,rfl⟩
    exact ⟨z.shape.slot i,rfl⟩

omit [DecidableEq X] in
theorem allSlots (z : Record l X) (guard : X → Prop) :
    (∀ i, guard (read z i)) ↔ ∀ j, guard (z.name j) := by
  constructor
  · intro p j
    obtain ⟨i,rfl⟩ := coversSlot z.shape j
    exact p i
  · exact fun p i => p (z.shape.slot i)

-- The entries may themselves be tables, including all
-- self and cross comparisons for later applications.
def pull {T : Type} (s : Shape l) (t : Shape m)
    (a : Fin s.size → Fin t.size → T) : I → J → T :=
  fun i j => a (s.slot i) (t.slot j)

def joint {T : Type} (R : X → X → T) (z : Record l X) (w : Record m X) :=
  fun i j => R (z.name i) (w.name j)

theorem transport {T B : Type} (R : X → X → T)
    (F : (I → J → T) → B) (l : Listing I) (m : Listing J) (x : I → X) (y : J → X) :
    F (pull (normalize l x).shape (normalize m y).shape
      (joint R (normalize l x) (normalize m y))) =
    F (fun i j => R (x i) (y j)) := by
  change F (fun i j => R (read (normalize l x) i) (read (normalize m y) j)) = _
  rw [read_normalize,read_normalize]

#print axioms numbered
#print axioms rows
#print axioms read_normalize
#print axioms normalize_read
#print axioms natural
#print axioms exactSupport
#print axioms allSlots
#print axioms transport
end StructuredPlaces
