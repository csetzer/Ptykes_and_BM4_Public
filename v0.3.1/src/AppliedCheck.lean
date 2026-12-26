import AppliedLookup

/- Boolean placement test and total pair table for a
   supplied family of finite fragments. A map between
   types is ruled out by the domain of a proposal. -/
namespace BM4Applied
open BM4Table
variable {i : Nat} {F G H K : Shape i}

abbrev MapTo (F H : Shape i) := ∀ j, Fin (F.count j) → Fin (H.count j)
def Valid (p : MapTo F H) :=
  (∀ j a b, p j a = p j b → a = b) ∧
  (∀ j a, F.data.symbol j a = H.data.symbol j (p j a)) ∧
  (∀ j a b, F.data.pair j a b = H.data.pair j (p j a) (p j b))

instance (p : MapTo F H) : Decidable (Valid p) := by
  unfold Valid
  infer_instance

def pack (p : MapTo F H) (h : Valid p) : Place F H :=
  ⟨p,fun j a b => h.1 j a b,h.2.1,h.2.2⟩

theorem valid (p : Place F H) : Valid (F:=F) (H:=H) p.pos :=
  ⟨fun j _ _ e => p.inj j e,p.unary,p.binary⟩

variable {A I Z : Type} {s : Shapes Z} (P : Panel A I s i)
    (x y : Term A I Z)

def check (p : MapTo (ar s i x) H) := P.present x && decide (Valid (F:=ar s i x) (H:=H) p)

theorem checkIff (p : MapTo (ar s i x) H) :
    check (H:=H) P x p = true ↔ P.present x = true ∧
      ∃ r : Place (ar s i x) H, r.pos = p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun _ =>
    ⟨fun h => ⟨pack _ h,rfl⟩,by rintro ⟨r,rfl⟩; exact valid r⟩

def total (p : MapTo (ar s i x) H) (q : MapTo (ar s i y) H) :=
  if h : Valid (F:=ar s i x) (H:=H) p ∧ Valid (F:=ar s i y) (H:=H) q then
    lookup P x y (pack p h.1) (pack q h.2)
  else .eq

theorem totalAt (p : Place (ar s i x) H) (q : Place (ar s i y) H) :
    total (H:=H) P x y p.pos q.pos = lookup P x y p q := by
  rw [total,dite_eq_left ⟨valid p,valid q⟩]
  rfl

theorem ambient (p : Place (ar s i x) H) (q : Place (ar s i y) H) (r : Place H K) :
    total (H:=K) P x y (p.thenPlace r).pos (q.thenPlace r).pos =
      total (H:=H) P x y p.pos q.pos := by
  rw [totalAt,totalAt,larger]

#print axioms checkIff
#print axioms totalAt
#print axioms ambient
end BM4Applied
