import AppliedProfile

namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

theorem downUp (k : Kind) : shift Nat.pred (raised k) = k := by
  induction k using Kind.rec
      (motive_2 := fun l => (l.map raised).map (shift Nat.pred) = l)
  case mk i l ih =>
    unfold raised
    rw [shift,shift]
    exact congrArg (Kind.mk i) ih
  case nil => rfl
  case cons k l h t => rw [List.map_cons,List.map_cons,h,t]

theorem compileInj : Function.Injective (Presentation.compile (n:=n) (X:=X)) := by
  intro D E h
  have k : D.kind = E.kind := by
    funext j
    have p : raised (D.kind j) = raised (E.kind j) := congrFun (congrArg Positive.kind h) j
    exact (downUp _).symm.trans ((congrArg (shift Nat.pred) p).trans (downUp _))
  rcases D with ⟨a,b,c,d⟩
  rcases E with ⟨e,f,g,l⟩
  change a = e at k
  subst e
  simp only [Presentation.compile,Positive.mk.injEq,true_and] at h
  obtain ⟨r,t,u⟩ := h
  have check : c = g := by
    funext j q
    have z := congrFun (congrFun (eq_of_heq t) j) (restore q)
    simpa only [translate,BM4Lower.restore,Function.comp_apply,Iso.forth] using z
  have pair : d = l := by
    funext j k q
    have z := congrFun (congrFun (congrFun (eq_of_heq u) j) k) (restore q)
    simpa only [translate,BM4Lower.restore,Function.comp_apply,Iso.forth] using z
  rw [r,check,pair]

theorem exactFit (D : Presentation n X) (E : Presentation n Y) (f : Y → X) :
    D.restrictTo f = E ↔ (∀ x, D.compile.unary (f x) = E.compile.unary x) ∧
      (∀ x y, D.compile.binary (f x) (f y) = E.compile.binary x y) :=
  compileInj.eq_iff.symm.trans (positiveFit D.compile E.compile f)

#print axioms compileInj
#print axioms exactFit
end BM4Applied
