import WordKey

/- A table of ternary answers on a finite cover. The
   length is determined by the domain. Repetitions in
   the covering list do not affect the equality test. -/
namespace BM4Applied
open BM4Lower BM4Kinds

def digit : Ordering → Nat
  | .lt => 0
  | .eq => 1
  | .gt => 2

def tri : List Ordering → Nat
  | [] => 0
  | a :: l => digit a + 3 * tri l

theorem splitTri (a b : Ordering) (u v : Nat)
    (e : digit a + 3 * u = digit b + 3 * v) : a = b ∧ u = v := by
  cases a <;> cases b <;> simp only [digit] at e <;> constructor <;> first | rfl | omega

variable {X : Type}
def number (D : Probes.Cover X) (f : X → Ordering) := tri (D.all.map f)

theorem numberInj (D : Probes.Cover X) : Function.Injective (number D) := by
  intro f g e
  have h (l : List X) (eq : tri (l.map f) = tri (l.map g)) :
      ∀ x ∈ l, f x = g x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,tri,tri] at eq
      obtain ⟨u,v⟩ := splitTri _ _ _ _ eq
      intro x m
      rcases List.mem_cons.mp m with rfl|k
      · exact u
      · exact ih v x k
  funext x
  exact h D.all e x (D.mem x)

def bitSign (b : Bool) : Ordering := if b then .gt else .lt
def flags (D : Probes.Cover X) (f : X → Bool) := number D (bitSign ∘ f)
theorem flagsInj (D : Probes.Cover X) : Function.Injective (flags D) := by
  intro f g e
  funext x
  have q : bitSign (f x) = bitSign (g x) := congrFun (numberInj D e) x
  cases a : f x <;> cases b : g x <;> simp [a,b,bitSign] at q ⊢

def rectangle (n : Nat) (k l : Kind) : Probes.Cover (Both (Old n) k l) :=
  Probes.old n (Probes.sum (Probes.bottom k) (Probes.bottom l))
    (Probes.sum (Probes.high k) (Probes.high l)) (Sum.elim (profile k) (profile l))

#print axioms numberInj
#print axioms flagsInj
#print axioms rectangle
end BM4Applied
