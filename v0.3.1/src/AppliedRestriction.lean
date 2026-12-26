import AppliedTuple

/- Restricting complete tables and then coding gives
   the same result as directly restricting the codes.
   No injectivity assumption is needed here. -/
namespace BM4Applied
open BM4Lower BM4Kinds
variable {X Y : Type} {n : Nat}

variable {i : Nat} {a b : Sizes i}

theorem entriesPull (D : Tuple b) (f : Maps a b) :
    (∀ j x, (encode (along D f)).data.symbol j x = (encode D).data.symbol j (f j x)) ∧
    (∀ j x y, (encode (along D f)).data.pair j x y =
      (encode D).data.pair j (f j x) (f j y)) := by
  have p (j : Fin (i+1)) :=
    (componentEq j.val (D j) (along D f j) (f j)).mp rfl
  exact ⟨fun j x => ((p j).1 x).symm,fun j x y => ((p j).2 x y).symm⟩

theorem rawInj (D E : Tuple a) (h : encode D = encode E) : D = E := by
  have r : (encode D).data = (encode E).data := by
    unfold encode at h
    exact eq_of_heq (Shape.mk.inj h).2
  funext j
  have p := componentEq j.val (D j) (E j) id
  have e : pull j.val (D j) id = D j := by
    suffices ∀ m (x : Component m (Fin (a j))), pull m x id = x from this _ _
    intro m x
    cases m <;> rfl
  rw [← e] -- compare by using the identity restriction
  exact p.mpr ⟨fun x => congrArg (fun t : BM4Table.Fragment (i+1) a => t.symbol j x) r,
    fun x y => congrArg (fun t : BM4Table.Fragment (i+1) a => t.pair j x y) r⟩

def partSize (D : Tuple b) (L : Book (encode D)) : Sizes i :=
  fun j => (BM4Table.distinct (L j)).length

def part (D : Tuple b) (L : Book (encode D)) : Tuple (partSize D L) :=
  along D (fetch L)

theorem sliceCode (D : Tuple b) (L : Book (encode D)) :
    encode (part D L) = slice L := by
  have p := entriesPull D (a:=partSize D L) (fetch L)
  apply congrArg (Shape.mk (partSize D L))
  exact congr (congrArg BM4Table.Fragment.mk (funext fun j => funext (p.1 j)))
    (funext fun j => funext fun a => funext (p.2 j a))

theorem bothCode {c : Sizes i} {F : Tuple a} {G : Tuple c} (H : Tuple b)
    (p : Place (encode F) (encode H)) (q : Place (encode G) (encode H)) :
    encode (part H (both p q)) = (union p q).target :=
  sliceCode H _

#print axioms rawInj
#print axioms bothCode
end BM4Applied
