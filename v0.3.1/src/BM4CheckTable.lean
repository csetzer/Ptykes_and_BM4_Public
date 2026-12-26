import BM4Relabel

/- Paper II, Section 3. The Boolean checking table for
   a supplied source word u and proposed relabelling v.
   First compare the entire sequence of lower letters,
   which fixes the length. Each ordered pair of positions
   must give the same strict sign test and equality test
   on the old and new labels. The diagonal and repeated
   occurrences are included. No order axioms are needed.

   The accepted table recovers a partial assignment by
   first occurrence, defined exactly on the used colours.
   Checking a given witness does not decide whether an
   arbitrary input field U contains such a witness. -/

namespace BM4CheckTable
open BM4Relabel

variable {A I X : Type}

/-- The source colour and its proposed label at each
    position. Equality of the lower words rules out
    truncation by zip. -/
def slots (u : Word A I) (v : Word A X) : List (I × X) :=
  (u.map Prod.snd).zip (v.map Prod.snd)

theorem renIff (f : I → Option X) (u : Word A I) (v : Word A X) :
    Ren f u v ↔
      u.map Prod.fst = v.map Prod.fst ∧
      ∀ z ∈ slots u v, f z.1 = some z.2 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨fun _ => ⟨rfl,fun _ e => by cases e⟩,fun _ => .nil⟩
    | cons =>
      constructor
      · intro h; cases h
      · intro h; cases h.1
  | cons a u ih =>
    obtain ⟨a,i⟩ := a
    cases v with
    | nil =>
      constructor
      · intro h; cases h
      · intro h; cases h.1
    | cons b v =>
      obtain ⟨b,x⟩ := b
      constructor
      · intro h
        cases h with
        | cons e r =>
          obtain ⟨k,m⟩ := (ih _).mp r
          refine ⟨congrArg (List.cons a) k,?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl|l
          · exact e
          · exact m z l
      · rintro ⟨h,m⟩
        obtain ⟨rfl,k⟩ := List.cons.inj h
        exact .cons (m _ (.head _)) ((ih _).mpr ⟨k,fun z l => m z (.tail _ l)⟩)

variable (c : I → I → Prop) (s : X → X → Prop)

/-- Equality is tested independently of both strict
    comparisons. This also works for arbitrary relations. -/
def matchesAt (z w : I × X) : Prop :=
  (s z.2 w.2 ↔ c z.1 w.1) ∧ (z.2 = w.2 ↔ z.1 = w.1)

def consistent (zs : List (I × X)) : Prop :=
  ∀ z ∈ zs, ∀ w ∈ zs, matchesAt c s z w

variable [DecidableEq I]

def assign : List (I × X) → I → Option X
  | [], _ => none
  | (i,x)::zs, j => if j = i then some x else assign zs j

theorem assigned {zs : List (I × X)} {i : I} {x : X}
    (h : assign zs i = some x) : (i,x) ∈ zs := by
  induction zs with
  | nil => cases h
  | cons z zs ih =>
    obtain ⟨j,y⟩ := z
    rw [assign] at h
    split at h
    · rename_i e
      subst j
      cases h
      exact .head _
    · exact .tail _ (ih h)

theorem assignment {zs : List (I × X)} (H : consistent c s zs) (i : I) (x : X) :
    assign zs i = some x ↔ (i,x) ∈ zs := by
  refine ⟨assigned,?_⟩
  intro m
  induction zs with
  | nil => cases m
  | cons z zs ih =>
    obtain ⟨j,y⟩ := z
    rw [assign]
    split
    · rename_i e
      exact congrArg some ((H _ (.head _) _ m).2.mpr e.symm)
    · rename_i e
      rcases List.mem_cons.mp m with k|l
      · exact False.elim (e (Prod.mk.inj k).1)
      · exact ih (fun z p w q => H z (.tail _ p) w (.tail _ q)) l

theorem assignmentMap {zs : List (I × X)} (H : consistent c s zs) :
    MapOn c s (assign zs) :=
  fun {_ _ _ _} a b => H _ (assigned a) _ (assigned b)

theorem tableIff (u : Word A I) (v : Word A X) :
    (u.map Prod.fst = v.map Prod.fst ∧ consistent c s (slots u v)) ↔
      ∃ f : I → Option X, MapOn c s f ∧ Ren f u v := by
  constructor
  · rintro ⟨e,H⟩
    exact ⟨assign (slots u v),assignmentMap c s H,
      (renIff _ _ _).mpr ⟨e,fun z m => (assignment c s H _ _).mpr m⟩⟩
  · rintro ⟨f,F,h⟩
    obtain ⟨e,m⟩ := (renIff _ _ _).mp h
    exact ⟨e,fun z a w b => F (m z a) (m w b)⟩

-- Renaming the proposed labels preserves and reflects
-- the table, including when the embedding has no given
-- inverse and equality in the target is undecidable.
omit [DecidableEq I] in
theorem naturalTable {Y : Type} {t : Y → Y → Prop} (e : X → Y)
    (E : Emb e s t) (u : Word A I) (v : Word A X) :
    consistent c t (slots u (change e v)) ↔ consistent c s (slots u v) := by
  have z : slots u (change e v) = (slots u v).map (Prod.map id e) := by
    have h : (change e v).map Prod.snd = (v.map Prod.snd).map e := by
      simp only [change,List.map_map,Function.comp_def]
    rw [slots,h,List.zip_map_right]
    rfl
  rw [z]
  have pair (a b : I × X) :
      matchesAt c t (Prod.map id e a) (Prod.map id e b) ↔ matchesAt c s a b := by
    have l : e a.2 = e b.2 ↔ a.2 = b.2 := ⟨fun h => E.inj h,congrArg e⟩
    exact and_congr (iff_congr E.cmp Iff.rfl) (iff_congr l Iff.rfl)
  constructor
  · intro h a ha b hb
    exact (pair a b).mp (h _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _
      (List.mem_map.mpr ⟨b,hb,rfl⟩))
  · intro h a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact (pair x y).mpr (h x hx y hy)

theorem imageNatural {Y : Type} {t : Y → Y → Prop} (e : X → Y)
    (E : Emb e s t) (U : Word A I → Prop) (v : Word A X) :
    image U c t (change e v) ↔ image U c s v := by
  unfold image
  refine exists_congr fun u => ?_
  rw [← tableIff,← tableIff,naturalTable c s e E]
  have h : (change e v).map Prod.fst = v.map Prod.fst := by
    simp only [change,List.map_map,Function.comp_def]
  rw [h]

variable [DecidableEq A] [DecidableEq X] [DecidableRel c] [DecidableRel s]

def check (u : Word A I) (v : Word A X) : Bool :=
  let zs := slots u v
  decide (u.map Prod.fst = v.map Prod.fst) &&
    zs.all (fun z => zs.all (fun w =>
      decide ((s z.2 w.2 ↔ c z.1 w.1) ∧ (z.2 = w.2 ↔ z.1 = w.1))))

theorem checkSpec (u : Word A I) (v : Word A X) :
    check c s u v = true ↔
      u.map Prod.fst = v.map Prod.fst ∧ consistent c s (slots u v) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    consistent, matchesAt]

theorem domain {u : Word A I} {v : Word A X} (ok : check c s u v = true) (i : I) :
    (∃ x, assign (slots u v) i = some x) ↔ i ∈ u.map Prod.snd := by
  obtain ⟨e,h⟩ := (checkSpec c s u v).mp ok
  have k : u.length = v.length := by simpa using congrArg List.length e
  have m : (slots u v).map Prod.fst = u.map Prod.snd :=
    List.map_fst_zip (by simp only [List.length_map,k,Nat.le_refl])
  rw [← m,List.mem_map]
  constructor
  · rintro ⟨x,l⟩
    exact ⟨(i,x),assigned l,rfl⟩
  · rintro ⟨⟨j,x⟩,l,rfl⟩
    exact ⟨x,(assignment c s h _ _).mpr l⟩

theorem checkIff (u : Word A I) (v : Word A X) :
    check c s u v = true ↔ ∃ f : I → Option X, MapOn c s f ∧ Ren f u v :=
  (checkSpec c s u v).trans (tableIff c s u v)

theorem imageIff (U : Word A I → Prop) (v : Word A X) :
    image U c s v ↔ ∃ u, U u ∧ check c s u v = true := by
  constructor
  · rintro ⟨⟨u,h⟩,f,F,k⟩
    exact ⟨u,h,(checkIff c s _ _).mpr ⟨f,F,k⟩⟩
  · rintro ⟨u,h,k⟩
    exact ⟨⟨u,h⟩,(checkIff c s _ _).mp k⟩

#print axioms assignment
#print axioms domain
#print axioms imageNatural
#print axioms checkIff
#print axioms imageIff
end BM4CheckTable
