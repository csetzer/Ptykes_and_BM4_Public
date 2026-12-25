import BM4Relabel
import BM4ConstructiveList

/- Last-row restriction for the guarded words argument.
   Work at a fixed padded height. The first coordinate of
   each column collects all rows except the last. A step
   below records only the shape needed from an expansion.
   The last row of each shifted copy agrees with that of
   the original block because its shift is zero. Changes
   to lower rows are unrestricted here. This module does
   not reconstruct the BM4 parent search. -/
namespace BM4Palette
open BM4Relabel
variable {A : Type} {t : Nat} {u v w : Word A Nat}

def Bounded (t : Nat) (w : Word A Nat) := ∀ p ∈ w, p.2 ≤ t

-- The value outside the bounded domain makes clip total.
def clip (t : Nat) (w : Word A Nat) : Word A (Fin (t+1)) :=
  change (fun i => ⟨min i t,Nat.lt_succ_of_le (Nat.min_le_right i t)⟩) w

theorem restore (h : Bounded t u) : change Fin.val (clip t u) = u := by
  unfold clip
  rw [composition]
  unfold change
  conv => rhs; rw [← List.map_id u]
  apply List.map_congr_left
  intro p m
  exact Prod.ext rfl (Nat.min_eq_left (h p m))

theorem clipChange (l : Word A (Fin (t+1))) :
    clip t (change Fin.val l) = l := by
  unfold clip
  rw [composition]
  unfold change
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro p _
  exact Prod.ext rfl (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ p.2.isLt)))

theorem injective (hu : Bounded t u) (hv : Bounded t v) :
    clip t u = clip t v → u = v := by
  intro e
  rw [← restore hu,← restore hv,e]

theorem compareClip (r : A → A → Prop) (hu : Bounded t u) (hv : Bounded t v) :
    Less r (· < ·) (clip t u) (clip t v) ↔ Less r (· < ·) u v := by
  have E : Emb (@Fin.val (t+1)) (· < ·) (· < ·) :=
    ⟨fun _ _ e => Fin.ext e,fun {_ _} => Iff.rfl⟩
  have K := compareChange Fin.val (r:=r) (a:=clip t u) (b:=clip t v) E
  rw [restore hu,restore hv] at K
  exact K.symm

def top (w : Word A Nat) : List Nat := w.map Prod.snd

inductive Step : Word A Nat → Word A Nat → Prop where
  | delete (w : Word A Nat) (z : A × Nat) : Step (w ++ [z]) w
  | copy (g b : Word A Nat) (z : A × Nat) (parts : List (Word A Nat))
      (same : ∀ p ∈ parts, top p = top b) :
      Step (g ++ b ++ [z]) (g ++ parts.flatten)

-- Each copy number and each position within the block
-- can use its own lower-row update, including a shift
-- depending on the ancestry mask.
def copies (b : Word A Nat) (k : Nat) (lower : Nat → Nat → A → A) :=
  (List.range (k+1)).map fun s => b.mapIdx fun j p => (lower s j p.1,p.2)

theorem Step.copiesAt (g b : Word A Nat) (z : A × Nat) (k : Nat)
    (lower : Nat → Nat → A → A) :
    Step (g ++ b ++ [z]) (g ++ (copies b k lower).flatten) := by
  apply Step.copy
  intro p m
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  refine List.ext_getElem ?_ (fun _ _ _ => ?_) <;>
    simp only [top,List.length_map,List.length_mapIdx,
      List.getElem_map,BM4ConstructiveList.atIndex]

inductive History : Word A Nat → Word A Nat → Prop where
  | refl (u : Word A Nat) : History u u
  | next {u v w : Word A Nat} : History u v → Step v w → History u w

theorem Step.colours (s : Step u v) {i} (h : i ∈ top v) : i ∈ top u := by
  cases s with
  | delete u z =>
    rw [top,List.map_append]
    exact List.mem_append_left _ h
  | copy g b z parts same =>
    simp only [top,List.map_append,List.mem_append] at h ⊢
    left
    rcases h with l | r
    · exact .inl l
    obtain ⟨p,m,e⟩ := List.mem_map.mp r
    obtain ⟨a,k,j⟩ := List.mem_flatten.mp m
    exact .inr (show i ∈ top b from same a k ▸ List.mem_map.mpr ⟨p,j,e⟩)

theorem History.colours (s : History u v) {i} (h : i ∈ top v) : i ∈ top u := by
  induction s with
  | refl => exact h
  | next _ step ih => exact ih (step.colours h)

theorem History.bounded (s : History u v) (hu : Bounded t u) : Bounded t v := by
  intro p m
  have C := s.colours (i:=p.2) (List.mem_map.mpr ⟨p,m,rfl⟩)
  obtain ⟨q,k,e⟩ := List.mem_map.mp C
  exact e ▸ hu q k

-- The lower rows of a diagonal may use any coding.
def diagonal (a : Nat → A) (t : Nat) : Word A Nat :=
  (List.range (t+1)).map fun i => (a i,i)

theorem diagonalBound (a : Nat → A) (t : Nat) : Bounded t (diagonal a t) := by
  intro p m
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  exact Nat.le_of_lt_succ (List.mem_range.mp h)

theorem fromDiagonal {a : Nat → A} (s : History (diagonal a t) w) : Bounded t w :=
  s.bounded (diagonalBound a t)

#print axioms restore
#print axioms clipChange
#print axioms injective
#print axioms compareClip
#print axioms Step.copiesAt
#print axioms fromDiagonal

end BM4Palette
