import LowerRecords

/- Keep the head fixed, and move only its lower input
   names into the first summands. The check and joint
   sign of the transported records are computed from
   these new placements, before the parent is admitted. -/
namespace BM4Lower
open BM4Kinds
variable {I J X Y K Z T L : Type} {a : I → Kind} {b : J → Kind}
    {c : K → Kind} {t : T → Kind} {n : Nat}

def Positions.left (Y : Type) {J : Type} (b : J → Kind) (p : Positions X a Z c) :
    Positions (X ⊕ Y) (Sum.elim a b) Z c :=
  ⟨Sum.inl ∘ p.pts,Sum.inl ∘ p.names,p.profile⟩

def Record.left (Y : Type) {J : Type} (b : J → Kind) (x : Record t X a) :
    Record t (X ⊕ Y) (Sum.elim a b) :=
  ⟨x.tag,x.pos.left Y b,
    fun _ _ e => x.inj.1 (Sum.inl.inj e),fun _ _ e => x.inj.2 (Sum.inl.inj e)⟩

theorem jointLeft {Z' K' : Type} {c' : K' → Kind}
    (p : Positions X a Z c) (q : Positions X a Z' c') :
    (p.left Y b).joint (q.left Y b) = (p.joint q).left Y b := by
  unfold Positions.left Positions.joint
  congr 1 <;> funext i <;> cases i <;> rfl

theorem sameRead (e : Old n X I a) (h : Old n Y J b) (p : Positions X a Z c) :
    (p.left Y b).read pickNulls (extend addNulls n e h) = p.read pickNulls e := by
  rcases p with ⟨f,g,rfl⟩
  cases n <;> rfl

theorem sameCheck (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x : Record t X a) :
    passes pickNulls d (extend addNulls n e h) (x.left Y b) =
    passes pickNulls d e x := by
  simp only [passes,Record.left,sameRead]

theorem samePair (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x y : Record t X a) :
    pair pickNulls d (extend addNulls n e h) (x.left Y b) (y.left Y b) =
    pair pickNulls d e x y := by
  simp only [pair,Record.left,jointLeft,sameRead]

theorem candidate (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x : Record t X a) :
    passes pickMatrix (translate d) (extend addMatrix n (translate e) (translate h))
      (x.left Y b) = passes pickNulls d e x := by
  rw [← append,admission,sameCheck]

theorem oldPair (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x y : Record t X a) :
    pair pickMatrix (translate d) (extend addMatrix n (translate e) (translate h))
      (x.left Y b) (y.left Y b) = pair pickNulls d e x y := by
  rw [opening,samePair]

-- The tests include the legality of the two compared
-- records. The parent in every opening is computed.
theorem beforeHead (d : Old (n+1) L T t) (e : Old n X I a) (h : Old n Y J b)
    (x : Record t X a) (u : Record t (X ⊕ Y) (Sum.elim a b)) :
    let E := extend addMatrix n (translate e) (translate h)
    let H := extend addNulls n e h
    (passes pickMatrix (translate d) E (x.left Y b) = true ∧
     passes pickMatrix (translate d) E u = true ∧
     pair pickMatrix (translate d) E u (x.left Y b) = .lt) ↔
    (passes pickNulls d e x = true ∧ passes pickNulls d H u = true ∧
     pair pickNulls d H u (x.left Y b) = .lt) := by
  dsimp only
  rw [candidate,opening,← append,admission]

theorem allOpenings (d : Old (n+1) L T t) (e : Old n X I a)
    (x : Record t X a) (J : K → Type) (Y : K → Type)
    (b : ∀ i, J i → Kind) (h : ∀ i, Old n (Y i) (J i) (b i))
    (child : ∀ i, Record t (X ⊕ Y i) (Sum.elim a (b i))) :
    guarded pickMatrix addMatrix (translate d) (translate e) x J Y b
      (fun i => translate (h i)) child (fun i => x.left (Y i) (b i)) ↔
    guarded pickNulls addNulls d e x J Y b h child (fun i => x.left (Y i) (b i)) :=
  guard d e x J Y b h child _

#print axioms sameRead
#print axioms sameCheck
#print axioms samePair
#print axioms candidate
#print axioms oldPair
#print axioms beforeHead
#print axioms allOpenings
end BM4Lower
