import BM4Kinds

/- A numerical label for the complete recursive arity.
   We use the pairing from BM4Record.Coding. Different
   diagonals give disjoint intervals. Reserving zero for
   the empty list also distinguishes every list length.
   These numbers distinguish kinds, not names of a kind. -/
namespace BM4Applied
open BM4Kinds

def pairCode (x y : Nat) : Nat := (x+y)*(x+y)+x

private theorem pairLt {x y u v : Nat} (h : x+y < u+v) :
    pairCode x y < pairCode u v := by
  have b := Nat.mul_le_mul h h
  change (x+y+1)*(x+y+1) ≤ _ at b
  rw [Nat.add_mul _ 1, Nat.one_mul, Nat.mul_add _ _ 1, Nat.mul_one] at b
  unfold pairCode
  omega

theorem pairInj {x y u v : Nat} (h : pairCode x y = pairCode u v) :
    x = u ∧ y = v := by
  have a : x+y = u+v := by
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun l => Nat.ne_of_lt (pairLt l) h.symm)
      (Nat.le_of_not_gt fun l => Nat.ne_of_lt (pairLt l) h)
  unfold pairCode at h
  rw [a] at h
  have e := Nat.add_left_cancel h
  rw [e] at a
  exact ⟨e,Nat.add_left_cancel a⟩

mutual
  def kindCode : Kind → Nat
    | .mk n ks => pairCode n (slotsCode ks)
  def slotsCode : List Kind → Nat
    | [] => 0
    | k::ks => pairCode (kindCode k) (slotsCode ks) + 1
end

theorem kindInj : Function.Injective kindCode := by
  intro k
  induction k using Kind.rec
      (motive_2 := fun xs => ∀ {ys}, slotsCode xs = slotsCode ys → xs = ys)
  case mk n ks ih =>
    rintro ⟨m,ls⟩ h
    rw [kindCode,kindCode] at h
    obtain ⟨a,b⟩ := pairInj h
    rw [a,ih b]
  case nil ys h =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact Nat.noConfusion h
  case cons k ks ik is ys h =>
    cases ys with
    | nil => exact Nat.noConfusion h
    | cons a as' =>
      rw [slotsCode,slotsCode] at h
      obtain ⟨p,q⟩ := pairInj (Nat.succ.inj h)
      rw [ik p,is q]

#print axioms kindCode
#print axioms pairInj
#print axioms kindInj
end BM4Applied
