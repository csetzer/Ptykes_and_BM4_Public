import AppliedJoint

/- The common finite support is numbered by first
   occurrence separately in each coordinate. In the
   point coordinate the pulled-back order is retained
   as a table, not inferred from the numbering. -/
namespace BM4Applied
open BM4Table
variable {i : Nat} {F G H K : Shape i}

def Place.thenPlace (p : Place F H) (r : Place H K) : Place F K where
  pos j := r.pos j ∘ p.pos j
  inj j := (r.inj j).comp (p.inj j)
  unary j a := (p.unary j a).trans (r.unary j _)
  binary j a b := (p.binary j a b).trans (r.binary j _ _)

abbrev Book (H : Shape i) := ∀ j, List (Fin (H.count j))
variable (L : Book H)

def fetch (j : Fin (i+1)) (a : Axis (L j)) := (distinct (L j))[a]

theorem fetchInj (j) : Function.Injective (fetch L j) := by
  intro a b e
  apply Fin.ext
  exact ((distinctNodup (L j)).getElem_inj (hi:=a.isLt) (hj:=b.isLt)).mp e

def slice : Shape i where
  count j := (distinct (L j)).length
  data := ⟨fun j a => H.data.symbol j (fetch L j a),
    fun j a b => H.data.pair j (fetch L j a) (fetch L j b)⟩

def back : Place (slice L) H :=
  ⟨fetch L, fetchInj L,fun _ _ => rfl,fun _ _ _ => rfl⟩

def factor (p : Place F H) (m : ∀ j a, p.pos j a ∈ L j) : Place F (slice L) where
  pos j a := place (L j) _ (distinctMem.mpr (m j a))
  inj j := by
    intro a b e
    have k := congrArg (fetch L j) e
    simp only [fetch,nameAt] at k
    exact p.inj j k
  unary j a := by
    change _ = H.data.symbol j (fetch L j _)
    simp only [fetch,nameAt,p.unary]
  binary j a b := by
    change _ = H.data.pair j (fetch L j _) (fetch L j _)
    simp only [fetch,nameAt,p.binary]

variable (p : Place F H) (q : Place G H)
def both : Book H := fun j => List.ofFn (p.pos j) ++ List.ofFn (q.pos j)

def union : Joint F G where
  target := slice (both p q)
  left := factor _ p (fun j a => List.mem_append_left _ (List.mem_ofFn.mpr ⟨a,rfl⟩))
  right := factor _ q (fun j a => List.mem_append_right _ (List.mem_ofFn.mpr ⟨a,rfl⟩))
  cover := by
    intro j u
    have m : fetch (both p q) j u ∈ both p q j := distinctMem.mp (List.getElem_mem u.isLt)
    rcases List.mem_append.mp m with h | h
    · obtain ⟨a,e⟩ := List.mem_ofFn.mp h
      left
      refine ⟨a,fetchInj (both p q) j ?_⟩
      simpa only [factor,fetch,nameAt] using e
    · obtain ⟨a,e⟩ := List.mem_ofFn.mp h
      right
      refine ⟨a,fetchInj (both p q) j ?_⟩
      simpa only [factor,fetch,nameAt] using e

theorem coincidence (j a b) :
    (union p q).left.pos j a = (union p q).right.pos j b ↔ p.pos j a = q.pos j b := by
  refine ((fetchInj (both p q) j).eq_iff).symm.trans ?_
  simp only [union,factor,fetch,nameAt]

#print axioms union
#print axioms coincidence
end BM4Applied
