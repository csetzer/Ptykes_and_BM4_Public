import BM4UnionOrder

/- No height parameters in the formation test.
   Every admitted class comes from a finite stage, and
   increasing the height used for comparison or coding
   leaves the same class. -/
namespace BM4Union
open BM4MarkerOpening BM4MarkerTransport BM4Marker BM4Relabel BM4WordInput

variable {A I E : Type} (d : Nat) (r : A → A → Prop) (p : E → E → Prop)
variable (U : Word A I → Prop) (c : I → I → Prop)

def enter (n : Nat) (x : Stage d r p U c n) : Admitted d r p U c :=
  ⟨put d n x.val,⟨n,x.val,rfl,x.property⟩⟩

theorem enterEmb (n : Nat) :
    Emb (enter d r p U c n) (prior d r p U c n) (priorAll d r p U c) :=
  ⟨fun _ _ e => Subtype.ext (putInj d n (congrArg Subtype.val e)),
    fun {_ _} => (putEmb d r p n).cmp⟩

theorem cover (x : Admitted d r p U c) :
    ∃ n a, enter d r p U c n a = x := by
  obtain ⟨n,a,e,h⟩ := x.property
  exact ⟨n,⟨a,h⟩,Subtype.ext e⟩

theorem sameImage (n : Nat) (x : Term U r c d) :
    enter d r c U c (n+2) (fromClosed d r U c n x) =
    enter d r c U c 2 (fromClosed d r U c 0 x) := by
  apply Subtype.ext
  change put d _ (includeRaw d n x.val) = put d _ (includeRaw d 0 x.val)
  have h := putUp d (includeRaw d 0 x.val) (Nat.add_le_add_right (Nat.zero_le n) 2)
  rwa [upInclude d x.val (Nat.zero_le n)] at h

-- The height-free equation determines a unique field,
-- even among predicates not known to define orders.
theorem uniqueField (B : Space d A E → Prop)
    (H : ∀ x, B x ↔ valid U r c d p (less d r p) (head d x) ∧
      allUsed d (head d x) B ∧ allUsed d (head d x) (fun a => less d r p a x)) :
    B = live d r p U c := by
  funext x
  apply propext
  suffices ∀ n y, depth d y < n → (B y ↔ live d r p U c y) from
    this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro y h
    rw [H y,opening d r p U c y]
    refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    exact forall_congr' fun a => imp_congr_right fun m =>
      ih a (Nat.lt_of_lt_of_le (heightDrop d (a:=a) (x:=y) m) (Nat.le_of_lt_succ h))

theorem equivalent (xs : List I) (all : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (C : WO c) :
    WO (priorAll d r c U c) ↔ WO (order U r c) := by
  constructor
  · intro W
    have S := BM4MarkerHeight.pullWO (enterEmb d r c U c 2) W
    exact BM4MarkerHeight.pullWO (wordEmb d r U c 0) S
  · exact fun W => wellOrder d r c U c xs all R T C W.2.2

theorem palette (t : Nat) {B : Word A (Fin (t+1)) → Prop}
    (R : Tr r) (T : Tri r) :
    WO (priorAll d r (fun x y : Fin (t+1) => x < y) B (· < ·)) ↔ WO (order B r (· < ·)) :=
  equivalent d r B (· < ·) (List.finRange _) List.mem_finRange R T
    ⟨fun {_ _ _} => Fin.lt_trans,finTri _,finWF _⟩

#print axioms sameImage
#print axioms uniqueField
#print axioms equivalent
end BM4Union
