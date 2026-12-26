import BM4BracketResult

/- Joint placements of finite fragments at all lower types.
   A body may be placed in many ambient fragments. Only
   joint placements with no unused names index its pair table. -/
namespace BM4Applied
open BM4Table

structure Shape (i : Nat) where
  count : Fin (i+1) → Nat
  data : Fragment (i+1) count

variable {i : Nat}
def zero (i : Nat) : Shape i := ⟨fun _ => 0, Fragment.empty fun _ => rfl⟩

structure Place (F H : Shape i) where
  pos : ∀ j, Fin (F.count j) → Fin (H.count j)
  inj : ∀ j, Function.Injective (pos j)
  unary : ∀ j a, F.data.symbol j a = H.data.symbol j (pos j a)
  binary : ∀ j a b, F.data.pair j a b = H.data.pair j (pos j a) (pos j b)

structure Joint (F G : Shape i) where
  target : Shape i
  left : Place F target
  right : Place G target
  cover : ∀ j u, (∃ a, left.pos j a = u) ∨ (∃ b, right.pos j b = u)

def vacant (H : Shape i) : Place (zero i) H :=
  ⟨fun _ a => Fin.elim0 a,fun _ a => Fin.elim0 a,
   fun _ a => Fin.elim0 a,fun _ a => Fin.elim0 a⟩

theorem uniquePlace {H : Shape i} (p : Place (zero i) H) : p = vacant H := by
  rcases p with ⟨p,h,k,l⟩
  have e : p = (vacant H).pos := by funext j a; exact Fin.elim0 a
  subst p
  rfl

def unitJoint (i : Nat) : Joint (zero i) (zero i) :=
  ⟨zero i,vacant _,vacant _,fun _ a => Fin.elim0 a⟩

theorem uniqueJoint (q : Joint (zero i) (zero i)) : q = unitJoint i := by
  have e : q.target = zero i := by
    have h (j) : q.target.count j = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro p
      rcases q.cover j ⟨0,p⟩ with ⟨a,_⟩ | ⟨a,_⟩ <;> exact Fin.elim0 a
    have m : q.target.count = fun _ => 0 := funext h
    generalize q.target = F at m ⊢
    rcases F with ⟨c,t⟩
    change c = _ at m
    subst c
    rw [Fragment.unique (fun _ => rfl) t (zero i).data]
    rfl
  rcases q with ⟨H,p,r,c⟩
  change H = _ at e
  subst H
  cases uniquePlace p
  cases uniquePlace r
  rfl

#print axioms uniqueJoint
end BM4Applied
