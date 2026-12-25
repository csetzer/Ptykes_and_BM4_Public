import BM4TowerOrder
import BM4TowerWalk
import BM4TowerRows

/- The marker interpretation of Paper II, into trees
   allowing arbitrary finite nullary bodies at *every*
   stage. The input history and the finite placement are
   witnesses to admission and do not enter comparison. -/
namespace BM4Tower
open BM4Relabel Node
variable {A I : Type}

def chain (A : Type) : Nat → I → Node A I
  | 0, i => atom i
  | j+1, i => mark j (chain A j i)

def encode (d : Nat) (w : Word A I) := Node.word (change (chain A d) w)

variable (r : A → A → Prop) (c : I → I → Prop)

theorem names (d : Nat) : Emb (chain A d) c (lt r c) := by
  induction d with
  | zero => exact ⟨fun _ _ h => Node.atom.inj h,Iff.rfl⟩
  | succ d ih =>
    refine ⟨fun _ _ h => ih.inj (Node.mark.inj h).2,?_⟩
    intro x y
    simp only [chain,markLtMark,Nat.lt_irrefl,false_or,true_and,ih.cmp]

theorem readChain (d : Nat) : Decodes (chain (I:=I) A d) := by
  induction d with
  | zero =>
    refine ⟨fun t => match t with | .atom i => some i | _ => none,?_⟩
    rintro (_|⟨_,_⟩|_) x <;> simp [chain]
  | succ j ih =>
    have h : Decodes (Node.mark (A:=A) (I:=I) j) := by
      refine ⟨fun t => match t with
        | .mark k b => if k = j then some b else none
        | _ => none,?_⟩
      rintro (_|⟨k,b⟩|_) x <;> simp
    exact h.comp ih

theorem cmp (d : Nat) (u v : Word A I) :
    lt r c (encode d u) (encode d v) ↔ Less r c u v :=
  (wordLtWord r c _ _).trans (compareChange _ (names r c d))

-- Exact old support, including the contents of markers.
theorem chainUses (d n : Nat) (i : I) (j : Nat) (b : Node A I) :
    Uses d (chain A n i) j b ↔ j < n ∧ b = chain A j i := by
  induction n with
  | zero =>
    constructor
    · intro u
      cases u with
      | here e => cases e
      | under e _ _ => cases e
    · exact fun h => False.elim (Nat.not_lt_zero _ h.1)
  | succ n ih =>
    rw [chain]
    constructor
    · intro u
      cases u with
      | here e => cases e; exact ⟨Nat.lt_succ_self _,rfl⟩
      | under e l v => cases e; exact ⟨Nat.lt_succ_of_lt l,(ih.mp v).2⟩
    · rintro ⟨h,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
      · exact .here (.mark _ _)
      · exact .under (.mark _ _) l (ih.mpr ⟨l,rfl⟩)

theorem support (d : Nat) (w : Word A I) (j : Nat) (b : Node A I) :
    Uses d (encode d w) j b ↔
      j ≤ d ∧ ∃ z ∈ w, b = chain A j z.2 := by
  constructor
  · intro u
    cases u with
    | here e =>
      cases e with
      | word m =>
        obtain ⟨z,h,e⟩ := List.mem_map.mp m
        exact ⟨Nat.le_refl _,z,h,(Prod.mk.inj e).2.symm⟩
    | under e l v =>
      cases e with
      | word m =>
        obtain ⟨z,h,e⟩ := List.mem_map.mp m
        rw [← (Prod.mk.inj e).2] at v
        exact ⟨Nat.le_of_lt l,z,h,((chainUses d d z.2 j b).mp v).2⟩
  · rintro ⟨h,z,m,rfl⟩
    have e : Edge d (encode d w) d (chain A d z.2) :=
      .word (a:=z.1) (List.mem_map_of_mem m)
    rcases Nat.eq_or_lt_of_le h with rfl|l
    · exact .here e
    · exact .under e l ((chainUses d d z.2 j _).mpr ⟨l,rfl⟩)

variable (U : Word A I → Prop) (d : Nat)

abbrev ok := Accept d (input d U c (lt r c)) (lt r c)

theorem chainOk (j : Nat) (h : j ≤ d) (i : I) :
    ok r c U d j (chain A j i) := by
  apply (unfoldAt _ _ _ _ _).mpr
  constructor
  · cases j with
    | zero => trivial
    | succ j => exact h
  · intro k b l u
    exact False.elim (Nat.not_lt_of_ge l ((chainUses d j i k b).mp u).1)

theorem accepted (w : Word A I) :
    ok r c U d 0 (encode d w) ↔ image U c c w := by
  rw [ok,unfoldAt]
  have h : input d U c (lt r c) (encode d w) ↔ image U c c w :=
    naturalDecoded _ (names r c d) (readChain d)
  refine ⟨fun a => h.mp a.1,fun a => ⟨h.mpr a,?_⟩⟩
  intro j b _ u
  obtain ⟨l,z,_,rfl⟩ := (support d w j b).mp u
  refine ⟨chainOk r c U d j l z.2,?_⟩
  cases j <;> trivial

abbrev Term := Subtype (ok r c U d 0)
def prior (x y : Term r c U d) := lt r c x.val y.val

def send (w : Subtype U) : Term r c U d :=
  ⟨encode d w.val,(accepted r c U d w.val).mpr (identity c w)⟩

theorem embed : Emb (send r c U d) (order U r c) (prior r c U d) := by
  refine ⟨?_,fun {x y} => cmp r c d x.val y.val⟩
  intro x y h
  have e := Node.word.inj (congrArg Subtype.val h)
  exact Subtype.ext (BM4MarkerTransport.changeInj _ (names r c d).inj e)

theorem termLinear (R : BM4Strict.Linear r) (C : BM4Strict.Linear c) :
    BM4Strict.Linear (prior r c U d) :=
  BM4Strict.pull (f:=Subtype.val) ⟨fun _ _ e => Subtype.ext e,Iff.rfl⟩ (linear R C)

#print axioms support
#print axioms accepted
#print axioms embed
end BM4Tower

namespace BM4Tower
open BM4BoundedRows BM4RowLex BM4Relabel BM4PathEmbedding
variable (n d : Nat)

abbrev Block (t : Nat) := Term lower (· < ·) (U n t) d
abbrev earlier (t : Nat) := prior lower (· < ·) (U n t) d
def component (t : Nat) := send lower (· < ·) (U n t) d

def translate : Row n → PSigma (Block n d) :=
  BM4TowerRows.map n (component n d)

theorem strict :
    BM4Strict.Linear (Descent (n:=n)) ∧
    BM4Strict.Linear (PSigma.Lex (· < ·) (earlier n d)) ∧
    Emb (translate n d) Descent (PSigma.Lex (· < ·) (earlier n d)) := by
  apply BM4TowerRows.strict n (component n d) (earlier n d)
  · exact fun t => embed lower (· < ·) (U n t) d
  · intro t
    exact termLinear lower (· < ·) (U n t) d
      ⟨lowerIrrefl,lowerTrans,lowerTri⟩
      ⟨fun i => Nat.lt_irrefl i.val,fun {_ _ _} => Fin.lt_trans,BM4WordInput.finTri _⟩

#print axioms translate
#print axioms strict
end BM4Tower
