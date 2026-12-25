import BM4RowEmbedding

/- Digit comparison used in Primitive/Lex.lean at dc3aa065.
   A missing column is smaller than every present column.
   Missing rows of a present column read as zero entries.
   Digits therefore code entries by their successors.
   Work on columns as lists. Only length and digit values
   are needed to change physical presentations. -/
namespace BM4Digits
open BM4Padded BM4RowLex
abbrev Table := List (List Nat)
def entry (a : List Nat) (k : Nat) := a[k]?.getD 0
def digit (A : Table) (i r : Nat) :=
  if i < A.length then entry (A[i]?.getD []) r + 1 else 0

def Test (h len : Nat) (x y : Nat → Nat → Nat) :=
  ∃ j < len, (∀ i < j, ∀ k < h+1, x i k = y i k) ∧
    ∃ r < h+1, (∀ k < r, x j k = y j k) ∧ x j r < y j r

def Earlier (h : Nat) (A B : Table) := Test h B.length (digit A) (digit B)

theorem incompatible {h l m : Nat} {x y : Nat → Nat → Nat}
    (H : Test h l x y) (G : Test h m y x) : False := by
  obtain ⟨i,_,s,k,hk,t,u⟩ := H
  obtain ⟨j,_,v,r,hr,w,z⟩ := G
  rcases Nat.lt_trichotomy i j with a|rfl|a
  · exact Nat.ne_of_lt u (v i a k hk).symm
  · rcases Nat.lt_trichotomy k r with b|rfl|b
    · exact Nat.ne_of_lt u (w k b).symm
    · exact Nat.lt_asymm u z
    · exact Nat.ne_of_lt z (t r b).symm
  · exact Nat.ne_of_lt z (s j a r hr).symm

theorem firstRow {a b : List Nat} (l : lower a b) (e : a.length = b.length) :
    ∃ r < b.length, (∀ k < r, entry a k = entry b k) ∧ entry a r < entry b r := by
  induction l with
  | nil => exact False.elim (Nat.succ_ne_zero _ e.symm)
  | rel h => exact ⟨0,by simp,by simp,by simpa [entry]⟩
  | @cons a x y _ ih =>
    obtain ⟨r,hr,H,K⟩ := ih (Nat.succ.inj e)
    refine ⟨r+1,Nat.succ_lt_succ hr,?_,K⟩
    rintro (_|j) h
    · rfl
    · exact H j (Nat.lt_of_succ_lt_succ h)

theorem head (a : List Nat) (v : Table) (r : Nat) :
    digit (a::v) 0 r = entry a r + 1 := by simp [digit]

theorem tail (a : List Nat) (v : Table) (i r : Nat) :
    digit (a::v) (i+1) r = digit v i r := by simp [digit]

theorem toDigits {n h : Nat} {A B : Table} (le : n ≤ h)
    (l : List.Lex lower A B)
    (f : ∀ a ∈ A, a.length = n+1) (g : ∀ b ∈ B, b.length = n+1) :
    Earlier h A B := by
  induction l with
  | nil => exact ⟨0,by simp,by simp,0,by omega,by simp,by simp [digit]⟩
  | @rel a u b v r =>
    have e := g b (by simp)
    obtain ⟨j,l,H,K⟩ := firstRow r ((f a (by simp)).trans e.symm)
    refine ⟨0,by simp,by simp,j,by omega,fun i hi => ?_,?_⟩
    · rw [head,head,H i hi]
    · rw [head,head]; exact Nat.succ_lt_succ K
  | @cons a u v _ ih =>
    obtain ⟨j,l,H,r,hr,K,T⟩ := ih (fun x m => f x (by simp [m])) (fun x m => g x (by simp [m]))
    refine ⟨j+1,Nat.succ_lt_succ l,?_,r,hr,?_,?_⟩
    · rintro (_|i) p k q
      · rw [head,head]
      · rw [tail,tail]; exact H i (Nat.lt_of_succ_lt_succ p) k q
    · intro i hi; rw [tail,tail]; exact K i hi
    · rw [tail,tail]; exact T

theorem columnSize {n : Nat} {w : Mat} (f : BM4Padded.fixed n w) :
    ∀ a ∈ columns w, a.length = n+1 := by
  intro a m
  obtain ⟨x,H,rfl⟩ := List.mem_map.mp m
  simp [column,f x H]

theorem agree {n h : Nat} {u v : Mat} (le : n ≤ h)
    (f : BM4Padded.fixed n u) (g : BM4Padded.fixed n v) :
    Earlier h (columns u) (columns v) ↔ lt u v := by
  have eq := agreement (n:=n) f g
  constructor
  · intro E
    rcases tri u v with H|rfl|H
    · exact H
    · exact False.elim (incompatible E E)
    · exact False.elim (incompatible E
        (toDigits le ((agreement (n:=n) g f).mpr H) (columnSize g) (columnSize f)))
  · exact fun L => toDigits le (eq.mpr L) (columnSize f) (columnSize g)

#print axioms agree
end BM4Digits
