import Std

/- Codex and Anton Setzer. OpenAI grant-supported work.
   Weak lists embed into strict lists using natural counts.
   The count at an occurrence is the number of equal
   entries still to its right. -/
namespace BM4MinimalLists

variable {α β : Type}
variable {r : α → α → Prop}
variable [DecidableEq α]

def Weak (r : α → α → Prop) (a b : α) : Prop :=
  a = b ∨ r b a

def counted : List α → List (α × Nat)
  | [] => []
  | a :: xs => (a,xs.count a) :: counted xs

abbrev ProductLess (r : α → α → Prop) := Prod.Lex r Nat.lt

theorem countedProjection (xs : List α) :
    (counted xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [counted,ih]

private theorem countHead (a : α) (xs : List α) :
    (a :: xs).count a = xs.count a + 1 := by
  simp

private theorem countedMember {p : α × Nat} {xs : List α}
    (h : p ∈ counted xs) :
    ∃ pre tail : List α, xs = pre ++ p.fst :: tail ∧ p.2 = tail.count p.fst := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    simp only [counted,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[],xs,rfl,rfl⟩
    · obtain ⟨pre,tail,eq,rank⟩ := ih h
      exact ⟨a::pre,tail,congrArg (List.cons a) eq,rank⟩

theorem countedStrict (xs : List α) (h : xs.Pairwise (Weak r)) :
    (counted xs).Pairwise (fun a b => ProductLess r b a) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    apply List.Pairwise.cons _ (ih tail)
    intro p mem
    obtain ⟨pre,rest,eq,rank⟩ := countedMember mem
    have hp : p.fst ∈ xs := by
      rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
    rcases head p.fst hp with same | less
    · apply Prod.lex_def.mpr
      right
      refine ⟨same.symm,?_⟩
      have le := (List.sublist_append_right pre (p.fst::rest)).count_le a
      rw [← eq,← same,countHead] at le
      change p.2 < xs.count a
      rw [rank,← same]
      omega
    · exact .left _ _ less

private theorem countMono (trans : ∀ {a b c}, r a b → r b c → r a c)
    (irr : ∀ a, ¬r a a) {a : α} {xs ys : List α}
    (h : List.Lex r xs ys) (sorted : xs.Pairwise (Weak r))
    (upper : ∀ b ∈ ys, Weak r a b) :
    xs.count a ≤ ys.count a := by
  induction h with
  | nil => simp
  | @rel x xs y ys xy =>
    obtain ⟨head,_⟩ := List.pairwise_cons.mp sorted
    have la : r x a := by
      rcases upper y List.mem_cons_self with e | lt
      · exact e ▸ xy
      · exact trans xy lt
    have absent : a ∉ x::xs := by
      intro mem
      rcases List.mem_cons.mp mem with e | mem
      · exact irr a (e ▸ la)
      · rcases head a mem with e | lt
        · exact irr a (e ▸ la)
        · exact irr a (trans lt la)
    rw [List.count_eq_zero.mpr absent]
    exact Nat.zero_le _
  | @cons x xs ys _ ih =>
    rw [List.count_cons,List.count_cons]
    exact Nat.add_le_add_right (ih (List.pairwise_cons.mp sorted).2
      (fun b hb => upper b (List.mem_cons_of_mem _ hb))) _

theorem countedPreserves (trans : ∀ {a b c}, r a b → r b c → r a c)
    (irr : ∀ a, ¬r a a) {xs ys : List α}
    (h : List.Lex r xs ys) (sx : xs.Pairwise (Weak r))
    (sy : ys.Pairwise (Weak r)) :
    List.Lex (ProductLess r) (counted xs) (counted ys) := by
  induction h with
  | nil => exact .nil
  | rel q => exact .rel (.left _ _ q)
  | @cons a xs ys lex ih =>
    obtain ⟨_,x⟩ := List.pairwise_cons.mp sx
    obtain ⟨top,y⟩ := List.pairwise_cons.mp sy
    rcases Nat.lt_or_eq_of_le (countMono (r:=r) trans irr lex x top) with l | e
    · exact .rel (.right _ l)
    · simp only [counted,e]
      exact .cons (ih x y)

omit [DecidableEq α] in
private theorem lexTrichotomy
    (tri : ∀ a b : α, r a b ∨ a = b ∨ r b a)
    (xs ys : List α) : List.Lex r xs ys ∨ xs = ys ∨ List.Lex r ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inr (.inl rfl)
    | cons a ys => exact .inl .nil
  | cons a xs ih =>
    cases ys with
    | nil => exact .inr (.inr .nil)
    | cons b ys =>
      rcases tri a b with l | rfl | l
      · exact .inl (.rel l)
      · rcases ih ys with l | rfl | l
        · exact .inl (.cons l)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.cons l))
      · exact .inr (.inr (.rel l))

omit [DecidableEq α] in
private theorem prodTrans (trans : ∀ {a b c}, r a b → r b c → r a c)
    {x y z : α × Nat} (u : ProductLess r x y) (v : ProductLess r y z) :
    ProductLess r x z := by
  unfold ProductLess at u v ⊢
  cases u with
  | left a b u =>
    cases v with
    | left b c v => exact .left _ _ (trans u v)
    | right _ v => exact .left _ _ u
  | right a u =>
    cases v with
    | left b c v => exact .left _ _ v
    | right _ v => exact .right _ (Nat.lt_trans u v)

omit [DecidableEq α] in
private theorem prodIrrefl (irr : ∀ a, ¬r a a) (x : α × Nat) :
    ¬ ProductLess r x x := by
  intro h
  rcases Prod.lex_def.mp h with h | ⟨_,h⟩
  · exact irr _ h
  · exact Nat.lt_irrefl _ h

theorem countedOrder (trans : ∀ {a b c}, r a b → r b c → r a c)
    (irr : ∀ a, ¬r a a) (tri : ∀ a b : α, r a b ∨ a = b ∨ r b a)
    {xs ys : List α} (sx : xs.Pairwise (Weak r)) (sy : ys.Pairwise (Weak r)) :
    List.Lex (ProductLess r) (counted xs) (counted ys) ↔ List.Lex r xs ys := by
  refine ⟨?_,fun h => countedPreserves (r:=r) trans irr h sx sy⟩
  intro q
  rcases lexTrichotomy tri xs ys with l | rfl | l
  · exact l
  · exact False.elim (List.lex_irrefl (prodIrrefl (r:=r) irr) _ q)
  · have back := countedPreserves (r:=r) trans irr l sy sx
    exact False.elim (List.lex_irrefl (prodIrrefl (r:=r) irr) _
      (List.lex_trans (prodTrans (r:=r) trans) q back))

theorem countedNaturality [DecidableEq β] (f : α → β) (inj : Function.Injective f)
    (xs : List α) :
    counted (xs.map f) = (counted xs).map (fun p => (f p.1,p.2)) := by
  have cnt (a : α) (xs : List α) : (xs.map f).count (f a) = xs.count a := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      by_cases e : b = a
      · subst b
        simp only [List.map_cons,countHead,ih]
      · have ne : f b ≠ f a := fun eq => e (inj eq)
        simp [e,ne,ih]
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [counted,cnt,ih]

omit [DecidableEq α] in
def pairCode (p : α × Nat) : List (Nat ⊕ α) :=
  [.inr p.1,.inl p.2]

abbrev LetterLess (r : α → α → Prop) : (Nat ⊕ α) → (Nat ⊕ α) → Prop :=
  Sum.Lex Nat.lt r

omit [DecidableEq α] in
theorem pairStrict (p : α × Nat) :
    (pairCode p).Pairwise (fun x y => LetterLess r y x) := by
  unfold pairCode
  apply List.Pairwise.cons
  · intro x h
    have e := List.mem_singleton.mp h
    subst x
    exact .sep _ _
  · exact .cons (by simp) .nil

omit [DecidableEq α] in
theorem pairOrder {p q : α × Nat} :
    List.Lex (LetterLess r) (pairCode p) (pairCode q) ↔ ProductLess r p q := by
  simp only [pairCode,List.cons_lex_cons_iff,Sum.lex_inr_inr,Sum.lex_inl_inl,
    Sum.inr.injEq,Sum.inl.injEq,Prod.lex_def]
  have empty : ¬ List.Lex (LetterLess r) [] [] := by intro h; cases h
  simp [empty]

omit [DecidableEq α] in
theorem pairInjective : Function.Injective (pairCode (α:=α)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have e : a = b ∧ i = j := by simpa [pairCode] using h
  exact Prod.ext e.1 e.2

private theorem mapLex {γ δ : Type} {s : γ → γ → Prop} {t : δ → δ → Prop}
    (f : γ → δ) (inj : Function.Injective f)
    (cmp : ∀ a b, t (f a) (f b) ↔ s a b) (xs ys : List γ) :
    List.Lex t (xs.map f) (ys.map f) ↔ List.Lex s xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons b ys => exact ⟨fun _ => .nil,fun _ => .nil⟩
  | cons a xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons b ys =>
      have fe : f a = f b ↔ a = b := ⟨fun h => inj h,congrArg f⟩
      simp only [List.map_cons,List.cons_lex_cons_iff,cmp,fe,ih]

/-- The outer strict list uses two-letter strict lists
    over the tagged sum of the counters and old entries. -/
def strictWords (xs : List α) : List (List (Nat ⊕ α)) :=
  (counted xs).map pairCode

theorem strictWordsOuter (xs : List α) (h : xs.Pairwise (Weak r)) :
    (strictWords xs).Pairwise (fun x y => List.Lex (LetterLess r) y x) := by
  exact List.pairwise_map.mpr ((countedStrict xs h).imp (fun l => pairOrder.mpr l))

theorem strictWordsInner (xs : List α) {ys : List (Nat ⊕ α)} (h : ys ∈ strictWords xs) :
    ys.Pairwise (fun x y => LetterLess r y x) := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact pairStrict p

theorem strictWordsOrder (trans : ∀ {a b c}, r a b → r b c → r a c)
    (irr : ∀ a, ¬r a a) (tri : ∀ a b : α, r a b ∨ a = b ∨ r b a)
    {xs ys : List α} (sx : xs.Pairwise (Weak r)) (sy : ys.Pairwise (Weak r)) :
    List.Lex (List.Lex (LetterLess r)) (strictWords xs) (strictWords ys) ↔
      List.Lex r xs ys :=
  (mapLex pairCode pairInjective (fun _ _ => pairOrder) _ _).trans
    (countedOrder (r:=r) trans irr tri sx sy)

omit [DecidableEq α] in
def oldEntry : Nat ⊕ α → Option α := Sum.elim (fun _ => none) some

theorem strictWordsProjection (xs : List α) :
    (strictWords xs).flatMap (List.filterMap oldEntry) = xs := by
  rw [strictWords,List.flatMap_map]
  have e (p : α × Nat) : (pairCode p).filterMap oldEntry = [p.1] := rfl
  simp only [e,← List.map_eq_flatMap]
  exact countedProjection xs

theorem strictWordsInjective : Function.Injective (strictWords (α:=α)) := by
  intro xs ys eq
  have h := congrArg (fun ws : List (List (Nat ⊕ α)) =>
    ws.flatMap (List.filterMap oldEntry)) eq
  simpa only [strictWordsProjection] using h

theorem strictWordsSupport {Name : Type} (supp : α → List Name) (xs : List α) :
    (strictWords xs).flatMap (fun w => w.flatMap
      (Sum.elim (fun _ => []) supp)) = xs.flatMap supp := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((pairCode (a,xs.count a) :: strictWords xs).flatMap (fun w => w.flatMap
      (Sum.elim (fun _ => []) supp))) = (a::xs).flatMap supp
    simp [pairCode,ih]

theorem strictWordsNaturality [DecidableEq β] (f : α → β)
    (inj : Function.Injective f) (xs : List α) :
    strictWords (xs.map f) = (strictWords xs).map (List.map (Sum.map id f)) := by
  rw [strictWords,countedNaturality f inj,strictWords,List.map_map,List.map_map]
  rfl

#print axioms countedStrict
#print axioms countedOrder
#print axioms countedNaturality
#print axioms strictWordsOrder
#print axioms strictWordsInjective
#print axioms strictWordsSupport
#print axioms strictWordsNaturality
end BM4MinimalLists
