import BM4UnionStages
import BM4BoundedRows
import BM4SumMap

/- The bounded-row observation of Paper II, for the
   union over heights in the last empty-binder collapse.
   All d earlier stages remain literal. The target of a
   row code no longer depends on a chosen height function.
   The comparison proof has no well-ordering premise.
   Both well-ordering equivalences are external. -/
namespace BM4UnionRows
open BM4Union BM4BoundedRows BM4RowLex BM4Relabel BM4WordInput

variable (n d : Nat)
abbrev Part (t : Nat) :=
  Admitted d lower (fun x y : Fin (t+1) => x < y) (U n t) (· < ·)
abbrev Lt (t : Nat) := priorAll d lower (fun x y : Fin (t+1) => x < y) (U n t) (· < ·)
abbrev Sum := PSigma (Part n d)
abbrev Before := PSigma.Lex (· < ·) (Lt n d)

def into (b : Nat → Nat) (t : Nat) : Layer n d b t → Part n d t :=
  enter d lower _ (U n t) _ (b t+2)

theorem intoEmb (b : Nat → Nat) :
    Emb (BM4SumMap.send (into n d b)) (EarlierTerm n d b) (Before n d) :=
  BM4SumMap.embed (r:=Rel n d b) (s:=Lt n d) _ (fun t =>
    enterEmb d lower (fun x y : Fin (t+1) => x < y) (U n t) (· < ·) (b t+2))

def map (x : Row n) : Sum n d :=
  BM4SumMap.send (into n d (fun _ => 0)) (translate n d (fun _ => 0) x)

theorem independent (b : Nat → Nat) (x : Row n) :
    BM4SumMap.send (into n d b) (translate n d b x) = map n d x := by
  unfold map translate
  cases BM4Diagonal.write n d (word x) with
  | mk t a =>
    exact congrArg (fun z => PSigma.mk (β:=Part n d) t z)
      (sameImage d lower (U n t) (· < ·) (b t) a)

theorem embedding : Emb (map n d) earlier (Before n d) := by
  let b := fun _ : Nat => 0
  have f := BM4BoundedRows.embedding n d b
  have g := intoEmb n d b
  exact ⟨g.inj.comp f.1,fun {x y} => g.cmp.trans (f.2 x y)⟩

theorem cost (t : Nat) :
    WO (Lt n d t) ↔
      WellFounded (BM4RowSum.cutLt (BM4RowEmbedding.source (BM4Diagonal.native n)) t) :=
  (BM4Union.palette d lower t (B:=U n t) lowerTrans lowerTri).trans
    ((BM4MarkerHeight.palette d 0 t (B:=U n t) (r:=lower) lowerTrans lowerTri).symm.trans
      (BM4BoundedRows.cost n d (fun _ => 0) t))

theorem exactWF : WellFounded (Before n d) ↔ WellFounded (earlier (n:=n)) := by
  constructor
  · intro W
    exact Subrelation.wf (r:=InvImage (Before n d) (map n d))
      (fun {_ _} h => (embedding n d).cmp.mpr h) (InvImage.wf _ W)
  · intro W
    let b := fun _ : Nat => 0
    have H := (BM4BoundedRows.exactWF n d b).mpr W
    apply (BM4SumMap.wf (r:=Lt n d)).mpr
    intro t
    have F := (BM4SumMap.wf (r:=Rel n d b)).mp H t
    have K := BM4MarkerHeight.recoverWF (U:=U n t) (r:=lower)
      (c:=fun x y : Fin (t+1) => x < y) d 0 F
    exact (BM4Union.wellOrder d lower (fun x y : Fin (t+1) => x < y)
      (U n t) (· < ·) (List.finRange _) List.mem_finRange lowerTrans lowerTri
      ⟨fun {_ _ _} => Fin.lt_trans,finTri _,finWF _⟩ K).2.2

#print axioms independent
#print axioms embedding
#print axioms cost
#print axioms exactWF
end BM4UnionRows
