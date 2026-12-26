import BM4PathOrder
import BM4Strict

/- Positive expansion paths on decoded seed codes.
   No assumption about infinite expansion sequences. -/
namespace BM4PathEmbedding
open BM4BoundedRows BM4Relabel

def Descent {n : Nat} (x y : Row n) : Prop :=
  BM4PathOrder.Positive n (word y).val (word x).val

theorem agrees {n : Nat} (x y : Row n) : earlier x y ↔ Descent x y :=
  (earlierIff x y).trans ((BM4Digits.agree (Nat.le_succ n)
    (BM4Padded.fixedWord (word x).property)
    (BM4Padded.fixedWord (word y).property)).trans
      (BM4PathOrder.positive (word x).property (word y).property))

theorem embedding (n d : Nat) :
    Emb (BM4UnionRows.map n d) Descent (BM4UnionRows.Before n d) :=
  ⟨(BM4UnionRows.embedding n d).inj,
    fun {x y} => (BM4UnionRows.embedding n d).cmp.trans (agrees x y)⟩

theorem strict (n d : Nat) :
    BM4Strict.Linear (Descent (n:=n)) ∧
    BM4Strict.Linear (BM4UnionRows.Before n d) ∧
    Emb (BM4UnionRows.map n d) Descent (BM4UnionRows.Before n d) :=
  ⟨BM4Strict.pull (embedding n d) (BM4Strict.target n d),
    BM4Strict.target n d,embedding n d⟩

-- Every diagonal descendant is represented by a bounded
-- seed code, including padded words with no nonzero rows.
#print axioms BM4BoundedRows.allWords
#print axioms BM4PathOrder.positive
#print axioms BM4UnionRows.map
#print axioms BM4UnionRows.embedding
#print axioms BM4Strict.target
#print axioms agrees
#print axioms embedding
#print axioms strict
end BM4PathEmbedding
