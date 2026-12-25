import AppliedAdmission
import AppliedBudget

/- Constants, markers and words on direct applications.
   Read exactly the requested presence bits and joint
   entries from the mixed panels. The other head forms
   and cross comparisons can be supplied separately. -/
namespace BM4Applied
open BM4Table BM4Table.Brackets BM4Tower
variable {A I Z : Type}

variable {s : Shapes Z}

def supply (E : Env A I s) : Supply A I :=
  fun j a => (E j).present (.inl a) = true
def matrix (E : Env A I s) : Tables A I :=
  fun j a b => (E j).read (.inl a) (.inl b) (unitJoint j)

theorem supplyEq (E : Env A I s) : supply E = domain (restrict E) := by
  funext j a
  exact propext ((projectAt (E j)).testAt (a:=a) (fun _ => rfl) (zero j).data).symm

theorem matrixEq (E : Env A I s) : matrix E = BM4Table.signs (restrict E) := by
  funext j a b
  exact ((projectAt (E j)).signAt (a:=a) (b:=b) (fun _ => rfl) (fun _ => rfl)
    (zero j).data).symm

variable [DecidableEq A] (d : Nat) (ra : A → A → Ordering)
    (ci : I → I → Ordering) (U : BM4Relabel.Word A I → Prop)
    (extra : Rule A I s)

def initial : Rule A I s where
  ok E
    | .inl x => seed d ci U (supply E) (matrix E) x
    | .inr z => extra.ok E (.inr z)
  cmp E
    | .inl x, .inl y => cmp d ra ci (d+1) (matrix E) x y
    | x, y => extra.cmp E x y

theorem baseLaw : Extends (initial d ra ci U extra) (inputRules d ra ci U) := by
  constructor
  · intro E x
    simp only [initial,supplyEq,matrixEq]
    rfl
  · intro E x y
    simp only [initial,matrixEq]
    rfl

variable [DecidableEq I] [DecidableEq Z] {S : Syntax A I s}
local instance : DecidableEq (Node A I) := syntaxEq

def result (S : Syntax A I s) := iterate S (initial d ra ci U extra) (d+1) 0
abbrev Target (S : Syntax A I s) := Subtype ((result d ra ci U extra S).ok (start A I s))

theorem closedLaw (h : Plain d S) :
    Extends (result d ra ci U extra S) (closedRules d U ra ci) :=
  iterations h (baseLaw d ra ci U extra) _ _

def includeOld (h : Plain d S) (x : Closed d U ra ci) : Target d ra ci U extra S :=
  ⟨.inl x.val, ((closedLaw d ra ci U extra h).ok _ _).mpr x.property⟩

def cmpTarget (S : Syntax A I s) (x y : Target d ra ci U extra S) :=
  (result d ra ci U extra S).cmp (start A I s) x.val y.val

theorem allSigns (h : Plain d S) (x y : Closed d U ra ci) :
    cmpTarget d ra ci U extra S (includeOld d ra ci U extra h x)
      (includeOld d ra ci U extra h y) = entry d U ra ci x y :=
  (closedLaw d ra ci U extra h).cmp _ _ _

theorem inclusion (h : Plain d S) :
    BM4Relabel.Emb (includeOld d ra ci U extra h) (earlier d U ra ci)
      (fun x y => cmpTarget d ra ci U extra S x y = .lt) :=
  ⟨fun _ _ e => Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)),
    fun {x y} => by rw [allSigns]; rfl⟩

#print axioms baseLaw
#print axioms inclusion
end BM4Applied
