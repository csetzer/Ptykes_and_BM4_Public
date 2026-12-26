import BM4Union
import BM4Ready

/- Accessibility in the union, not a limit inference
   from well-foundedness at each finite height.
   Only the final collapse allows general finite
   recursive bodies here. All binders are empty. -/
namespace BM4Union
open BM4MarkerOpening BM4MarkerTransport BM4Marker BM4Relabel BM4WordInput

variable {A I E : Type} (d : Nat) (r : A → A → Prop) (p : E → E → Prop)
variable (U : Word A I → Prop) (c : I → I → Prop)

def uses (a x : Space d A E) := occurs d (head d x) (.inr a)

theorem heightDrop {a x : Space d A E} (h : uses d a x) :
    depth d a < depth d x := by
  obtain ⟨b|b,_,e⟩ := (actOccurs d id (put d (depth d x)) (root d x) (.inr a)).mp h
  · cases e
  · exact (minimal d a).2 _ ⟨b,Sum.inr.inj e⟩

-- This intrinsic equation involves no height parameter.
theorem opening (x : Space d A E) :
    live d r p U c x ↔
      valid U r c d p (less d r p) (head d x) ∧
      allUsed d (head d x) (live d r p U c) ∧
      allUsed d (head d x) (fun a => less d r p a x) := by
  obtain ⟨i,z,_,rfl,_⟩ := joint d x x
  rw [liveIff,headEq]
  have F : Emb id p p := ⟨fun _ _ e => e,Iff.rfl⟩
  have V := validIff d id _ r U c F (putEmb d r p i) z
  refine and_congr V.symm (and_congr ?_ ?_)
  · symm
    refine (allUsedAct d z (put d i) (live d r p U c)).trans ?_
    exact forall_congr' (fun a => imp_congr_right (fun _ => liveIff d r p U c a))
  · symm
    refine (allUsedAct d z (put d i) (fun a => less d r p a (put d (i+1) z))).trans ?_
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro _
    have e : put d (i+1) (raise d i a) = put d i a := by
      have h := putUp d a (Nat.le_succ i)
      rwa [upSucc d a (Nat.le_refl i),upRefl] at h
    dsimp only
    rw [← e]
    exact (putEmb d r p (i+1)).cmp

abbrev Admitted := Subtype (live d r p U c)
def priorAll (a x : Admitted d r p U c) := less d r p a.val x.val
def child (a x : Admitted d r p U c) := uses d a.val x.val
def good (a : Space d A E) :=
  ∃ h : live d r p U c a, Acc (priorAll d r p U c) ⟨a,h⟩

theorem accessiblePart :
    WellFounded (fun a b : Subtype (good d r p U c) => less d r p a.val b.val) := by
  let t := priorAll d r p U c
  let f (a : Subtype (good d r p U c)) : {x // Acc t x} :=
    ⟨⟨a.val,Classical.choose a.property⟩,Classical.choose_spec a.property⟩
  exact Subrelation.wf (r:=InvImage (fun x y : {x // Acc t x} => t x.val y.val) f)
    (fun h => h) (InvImage.wf _ (BM4Ready.part t))

theorem wellOrder (xs : List I) (cover : ∀ i, i ∈ xs)
    (R : Tr r) (T : Tri r) (P : WO p) (W : WellFounded (order U r c)) :
    WO (priorAll d r p U c) := by
  have law := laws d r p R T P.1 P.2.1
  have tri (B : Space d A E → Prop) :
      Tri (fun x y : Subtype B => less d r p x.val y.val) :=
    fun x y => (law.2 x.val y.val).imp id (Or.imp Subtype.ext id)
  have G : WO (fun x y : Subtype (good d r p U c) => less d r p x.val y.val) :=
    ⟨fun h k => law.1 h k,tri _,accessiblePart d r p U c⟩
  have tr : Tr (priorAll d r p U c) := fun h k => law.1 h k
  refine ⟨tr,tri _,BM4Ready.close tr (fun x => depth d x.val) (child d r p U c) ?_ ?_⟩
  · intro a x h
    have o := (opening d r p U c x.val).mp x.property
    exact ⟨o.2.2 a.val h,heightDrop d h⟩
  · let Ready := {x : Admitted d r p U c //
        ∀ a, child d r p U c a x → Acc (priorAll d r p U c) a}
    let Heads := {z : Raw A d E (Space d A E) //
      valid U r c d p (less d r p) z ∧ allUsed d z (good d r p U c)}
    let f (x : Ready) : Heads := by
      have o := (opening d r p U c x.val.val).mp x.val.property
      exact ⟨head d x.val.val,o.1,fun a h =>
        ⟨o.2.1 a h,x.property ⟨a,o.2.1 a h⟩ h⟩⟩
    have wf := BM4Supported.supported (U:=U) (r:=r) (p:=p) (s:=less d r p) (c:=c)
      d (good d r p U c) xs cover R P G W
    exact Subrelation.wf
      (r:=InvImage (fun x y : Heads => lt r d p (less d r p) x.val y.val) f)
      (fun {x y} h => (headEmb d r p).cmp.mpr h) (InvImage.wf _ wf)

#print axioms opening
#print axioms heightDrop
#print axioms wellOrder
end BM4Union
