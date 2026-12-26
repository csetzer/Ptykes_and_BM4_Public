import BM4TableResult

/- Number both axes by the same list of distinct names.
   Store the answers as finite rows before lookup. A name
   outside the fragment is assigned a dummy equality, so
   no order law is claimed for the totalised comparison.
   Reindexing acts simultaneously on the row and column. -/
namespace BM4Table

variable {X Y : Type} [DecidableEq X]

abbrev Axis (v : List X) := Fin (distinct v).length
abbrev Cells (n : Nat) (D : Type) := {l : List D // l.length = n}
abbrev Matrix (n : Nat) := Cells n (Cells n Ordering)

private def tabulate {n : Nat} {D : Type} (f : Fin n → D) : Cells n D :=
  ⟨List.ofFn f,List.length_ofFn⟩

private def readCell {n : Nat} {D : Type} (l : Cells n D) (i : Fin n) : D :=
  l.val[i.val]'(l.property.symm ▸ i.isLt)

private theorem tabulateEq {n : Nat} {D : Type} (f : Fin n → D) (i : Fin n) :
    readCell (tabulate f) i = f i := by
  simp only [readCell,tabulate,List.getElem_ofFn]

def matrix (v : List X) (f : X → X → Ordering) : Matrix (distinct v).length :=
  tabulate fun i => tabulate fun j => f (distinct v)[i] (distinct v)[j]

def cell {n : Nat} (m : Matrix n) (i j : Fin n) : Ordering :=
  readCell (readCell m i) j

theorem cellEq (v : List X) (f : X → X → Ordering) (i j : Axis v) :
    cell (matrix v f) i j = f (distinct v)[i] (distinct v)[j] := by
  rw [cell,matrix,tabulateEq,tabulateEq]

def lookup (v : List X) (m : Matrix (distinct v).length) (a b : X) : Ordering :=
  if h : a ∈ distinct v then
    if k : b ∈ distinct v then cell m (place v a h) (place v b k) else .eq
  else .eq

def indexed (v : List X) (f : X → X → Ordering) : X → X → Ordering :=
  lookup v (matrix v f)

variable {v w : List X} {f : X → X → Ordering} {a b : X}

theorem indexedOn (h : a ∈ v) (k : b ∈ v) : indexed v f a b = f a b := by
  rw [indexed,lookup,dite_eq_left (distinctMem.mpr h),dite_eq_left (distinctMem.mpr k),
    cellEq,nameAt,nameAt]

theorem indexedEq (v : List X) (f : X → X → Ordering) (a b : X) :
    indexed v f a b = if a ∈ v ∧ b ∈ v then f a b else .eq := by
  by_cases h : a ∈ v
  · by_cases k : b ∈ v
    · rw [indexedOn h k,ite_eq_left ⟨h,k⟩]
    · rw [indexed,lookup,dite_eq_left (distinctMem.mpr h),
        dite_eq_right (fun m => k (distinctMem.mp m)),ite_eq_right (fun m => k m.2)]
  · rw [indexed,lookup,dite_eq_right (fun m => h (distinctMem.mp m)),
      ite_eq_right (fun m => h m.1)]

-- Neither the order of the names nor their multiplicities
-- affect the totalised table read at a pair of names.
theorem indexedReorder (e : ∀ x, x ∈ v ↔ x ∈ w) (f : X → X → Ordering) :
    indexed v f = indexed w f := by
  funext x y
  simp only [indexedEq,e]

theorem indexedPerm (e : v.Perm w) (f : X → X → Ordering) :
    indexed v f = indexed w f :=
  indexedReorder (fun _ => e.mem_iff) f

theorem indexedExtend (e : ∀ x ∈ v, x ∈ w) (h : a ∈ v) (k : b ∈ v) :
    indexed w f a b = indexed v f a b :=
  (indexedOn (e _ h) (e _ k)).trans (indexedOn h k).symm

theorem indexedUnion (h : a ∈ v) (k : b ∈ w) : indexed (v ++ w) f a b = f a b :=
  indexedOn (List.mem_append_left _ h) (List.mem_append_right _ k)

variable [DecidableEq Y] {u : List Y} {g : Y → Y → Ordering}

-- Reindex into any larger fragment, allowing a change
-- of names at the same time. No law is imposed off v.
theorem indexedRename (e : X → Y) (sub : ∀ x ∈ v, e x ∈ u)
    (agree : ∀ x ∈ v, ∀ y ∈ v, g (e x) (e y) = f x y)
    (h : a ∈ v) (k : b ∈ v) : indexed u g (e a) (e b) = indexed v f a b := by
  rw [indexedOn (sub _ h) (sub _ k),indexedOn h k,agree _ h _ k]

-- For an injective renaming of precisely the given
-- fragment, the dummy answers agree as well.
theorem indexedMap (e : X → Y) (inj : Function.Injective e)
    (agree : ∀ x ∈ v, ∀ y ∈ v, g (e x) (e y) = f x y) (a b : X) :
    indexed (v.map e) g (e a) (e b) = indexed v f a b := by
  have mem (x : X) : e x ∈ v.map e ↔ x ∈ v := by
    constructor
    · intro m
      obtain ⟨y,h,k⟩ := List.mem_map.mp m
      exact inj k ▸ h
    · exact List.mem_map_of_mem
  simp only [indexedEq,mem]
  split
  · rename_i h
    exact agree _ h.1 _ h.2
  · rfl

-- Transport an actual finite position. Both coordinates
-- are sent by the same map, including for a joint list.
theorem axisMem (i : Axis v) : (distinct v)[i] ∈ v :=
  distinctMem.mp (List.getElem_mem _)

def reindex (e : X → Y) (sub : ∀ x ∈ v, e x ∈ u) (i : Axis v) : Axis u :=
  place u (e (distinct v)[i]) (distinctMem.mpr (sub _ (axisMem i)))

theorem reindexAt (e : X → Y) (sub : ∀ x ∈ v, e x ∈ u) (i : Axis v) :
    (distinct u)[reindex e sub i] = e (distinct v)[i] :=
  nameAt _

theorem reindexInj (e : X → Y) (inj : Function.Injective e)
    (sub : ∀ x ∈ v, e x ∈ u) : Function.Injective (reindex e sub) := by
  intro i j eq
  have h := congrArg (fun k : Axis u => (distinct u)[k]) eq
  rw [reindexAt,reindexAt] at h
  exact Fin.ext ((distinctNodup v).getElem_inj.mp (inj h))

theorem matrixReindex (e : X → Y) (sub : ∀ x ∈ v, e x ∈ u)
    (agree : ∀ x ∈ v, ∀ y ∈ v, g (e x) (e y) = f x y) (i j : Axis v) :
    cell (matrix u g) (reindex e sub i) (reindex e sub j) = cell (matrix v f) i j := by
  rw [cellEq,cellEq,reindexAt,reindexAt]
  exact agree _ (axisMem i) _ (axisMem j)

-- Changing only the enumeration gives inverse index
-- maps. A pure injective change preserves the numbers.
theorem reindexBack (sub : ∀ x ∈ v, x ∈ w) (back : ∀ x ∈ w, x ∈ v)
    (i : Axis v) : reindex id back (reindex id sub i) = i := by
  apply Fin.ext
  apply (distinctNodup v).getElem_inj.mp
  exact (reindexAt id back _).trans (reindexAt id sub i)

theorem reindexMap (e : X → Y) (inj : Function.Injective e) (i : Axis v) :
    (reindex e (u := v.map e) (fun _ h => List.mem_map_of_mem h) i).val = i.val := by
  unfold reindex place
  exact (placeMap e inj v _).trans ((distinctNodup v).idxOf_getElem _ i.isLt)

#print axioms indexedOn
#print axioms indexedPerm
#print axioms indexedUnion
#print axioms indexedMap
#print axioms reindexInj
#print axioms matrixReindex
#print axioms reindexBack
#print axioms reindexMap
end BM4Table
