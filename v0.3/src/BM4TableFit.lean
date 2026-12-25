import BM4TableBase
import BM4CheckTable

/- Read a word using only its letters and the joint
   comparison entries at the supplied names. The source
   word is a witness. No equality test is required on
   the ambient carrier of names. -/
namespace BM4Table
open BM4Relabel BM4JointTable BM4CheckTable

variable {A I X : Type} [DecidableEq A]

def fits (ci : I → I → Ordering) (s : X → X → Ordering)
    (u : Word A I) (w : Word A X) : Bool :=
  let p := slots u w
  decide (u.map Prod.fst = w.map Prod.fst) &&
    p.all (fun a => p.all (fun b => decide (s a.2 b.2 = ci a.1 b.1)))

omit [DecidableEq A] in
theorem occurs {u : Word A I} {w : Word A X} {z : I × X}
    (m : z ∈ slots u w) : ∃ a, (a,z.2) ∈ w := by
  obtain ⟨a,i⟩ := z
  obtain ⟨⟨x,b⟩,h,e⟩ := List.mem_map.mp (List.of_mem_zip m).2
  exact ⟨x, show (x,i) ∈ w from (show b = i from e) ▸ h⟩

def Accurate (l : X → X → Prop) (s : X → X → Ordering) (x y : X) :=
  (s x y = .lt ↔ l x y) ∧ (s x y = .eq ↔ x = y) ∧ (s x y = .gt ↔ l y x)

variable {c : I → I → Prop} {ci : I → I → Ordering}
    {l : X → X → Prop} {s : X → X → Ordering}

theorem signEq {a b : Ordering} (h : a = .lt ↔ b = .lt)
    (e : a = .eq ↔ b = .eq) : a = b := by
  cases a <;> cases b <;> simp_all

theorem test [DecidableEq I] (C : Correct c ci) (u : Word A I) (w : Word A X)
    (H : ∀ a x, (a,x) ∈ w → ∀ b y, (b,y) ∈ w → Accurate l s x y) :
    fits ci s u w = true ↔ ∃ f, MapOn c l f ∧ Ren f u w := by
  rw [← tableIff]
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,consistent]
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro hz
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro hq
  obtain ⟨a,m⟩ := occurs hz
  obtain ⟨b,k⟩ := occurs hq
  have t := H a _ m b _ k
  have p := C z.1 q.1
  constructor
  · intro h
    exact ⟨t.1.symm.trans (h ▸ p.1 : s z.2 q.2 = .lt ↔ c z.1 q.1),
      t.2.1.symm.trans (h ▸ p.2.1 : s z.2 q.2 = .eq ↔ z.1 = q.1)⟩
  · intro h
    exact signEq (t.1.trans (h.1.trans p.1.symm)) (t.2.1.trans (h.2.trans p.2.1.symm))

theorem imageTest [DecidableEq I] (C : Correct c ci) (U : Word A I → Prop)
    (w : Word A X)
    (H : ∀ a x, (a,x) ∈ w → ∀ b y, (b,y) ∈ w → Accurate l s x y) :
    (∃ u, U u ∧ fits ci s u w = true) ↔ image U c l w := by
  constructor
  · rintro ⟨u,p,q⟩
    exact ⟨⟨u,p⟩,(test C u w H).mp q⟩
  · rintro ⟨⟨u,p⟩,q⟩
    exact ⟨u,p,(test C u w H).mpr q⟩

#print axioms test
#print axioms imageTest
end BM4Table
