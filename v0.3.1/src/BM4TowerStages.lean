import BM4TowerGuard
import BM4Ready

/- An accessibility argument for nested slots. At step i
   old names are restricted to independently supplied
   well-founded parts. Supply the accessible part of the
   current field at i to the next step. No fixed point of
   a simultaneous system of well-orders is assumed. -/
namespace BM4Tower

variable {A I : Type} (d : Nat)
    (P : Node A I → Prop) (L : Node A I → Node A I → Prop)

abbrev Good (S : Node A I → Prop) :=
  WellFounded (fun x y : Subtype S => L x.val y.val)

-- A body introduced at i retains its old parameters.
theorem retain {x y z : Node A I} {i j}
    (u : Uses d x i y) (v : Uses d y j z) (l : j < i) :
    Uses d x j z := by
  induction u with
  | here e => exact .under e l v
  | under e k _ ih => exact .under e (Nat.lt_trans l k) (ih v l)

variable (B : Nat → Node A I → Prop)
def Field (i : Nat) (x : Node A I) :=
  Accept d P L i x ∧ ∀ j b, j < i → Uses d x j b → B j b

theorem present {i : Nat} {x y : Node A I}
    (h : Field d P L B i x) (u : Uses d x i y) :
    Field d P L B i y ∧ L y x := by
  have a := ((opening d P L i x).mp h.1).2 y u
  exact ⟨⟨a.1,fun j b l v => h.2 j b l (retain d u v l)⟩,a.2⟩

def PreservesAt (i : Nat) :=
  ∀ F : Nat → Node A I → Prop,
    (∀ j, j < i → Good L (F j)) → Good L (Field d P L F i)

theorem step {i : Nat} (tr : BM4Relabel.Tr L)
    (next : PreservesAt d P L (i+1)) : PreservesAt d P L i := by
  intro F H
  let S := Field d P L F i
  let s := fun x y : Subtype S => L x.val y.val
  let child := fun a x : Subtype S => Uses d x.val i a.val
  let R := fun x => S x ∧ ∀ h : S x, Acc s ⟨x,h⟩
  have G : Good L R := by
    let f (x : Subtype R) : {y // Acc s y} :=
      ⟨⟨x.val,x.property.1⟩,x.property.2 x.property.1⟩
    exact InvImage.wf f (BM4Ready.part s)
  let F' := fun j => if j = i then R else F j
  have K : ∀ j, j < i+1 → Good L (F' j) := by
    intro j l
    unfold F'
    split
    · exact G
    · rename_i n
      exact H j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l) n)
  have lift (x : Subtype S) (h : BM4Ready.Ready s child x) :
      Field d P L F' (i+1) x.val := by
    refine ⟨((opening d P L i x.val).mp x.property.1).1,?_⟩
    intro j b l u
    unfold F'
    split
    · rename_i e
      subst j
      exact ⟨(present d P L F x.property u).1,fun m => h ⟨b,m⟩ u⟩
    · rename_i n
      exact x.property.2 j b (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l) n) u
  let f (x : Subtype (BM4Ready.Ready s child)) : Subtype (Field d P L F' (i+1)) :=
    ⟨x.val.val,lift x.val x.property⟩
  exact BM4Ready.close (r:=s) (fun {_ _ _} => tr) (fun x => sizeOf x.val)
    child (fun {a x} u => ⟨(present d P L F x.property u).2,smaller d u⟩)
    (InvImage.wf f (next F' K))

theorem close (tr : BM4Relabel.Tr L) (base : PreservesAt d P L (d+1)) :
    Good L (Accept d P L 0) := by
  have down : ∀ n i, i + n = d+1 → PreservesAt d P L i := by
    intro n
    induction n with
    | zero => intro i e; change i = d+1 at e; exact e.symm ▸ base
    | succ n ih =>
      intro i e
      exact step d P L tr (ih (i+1) (by omega))
  let F := fun (_ : Nat) (_ : Node A I) => False
  let f (x : Subtype (Accept d P L 0)) : Subtype (Field d P L F 0) :=
    ⟨x.val,x.property,fun j _ l => False.elim (Nat.not_lt_zero j l)⟩
  exact InvImage.wf f (down (d+1) 0 (Nat.zero_add _) F
    (fun j l => False.elim (Nat.not_lt_zero j l)))

#print axioms retain
#print axioms step
#print axioms close
end BM4Tower
