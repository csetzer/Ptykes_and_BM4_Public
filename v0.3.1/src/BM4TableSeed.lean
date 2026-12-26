import BM4TableAgreement
import BM4TableRename

/- The initial check consults the immediate supply bits,
   lower letters and the pair entries between used names.
   Transporting just these data preserves the check even
   for arbitrary comparison functions. This proof does
   not require injectivity, order laws or admission. -/
namespace BM4Table
open BM4Tower BM4Tower.Node BM4Relabel BM4CheckTable
variable {A I X Y : Type} [DecidableEq A]

theorem fitsRename (ci : I → I → Ordering)
    (T : X → X → Ordering) (S : Y → Y → Ordering)
    (f : X → Y) (u : Word A I) (w : Word A X)
    (p : ∀ a x, (a,x) ∈ w → ∀ b y, (b,y) ∈ w → S (f x) (f y) = T x y) :
    fits ci S u (change f w) = fits ci T u w := by
  have letters : (change f w).map Prod.fst = w.map Prod.fst := by
    simp only [change,List.map_map,Function.comp_def]
  have names : slots u (change f w) = (slots u w).map (Prod.map id f) := by
    have e : (change f w).map Prod.snd = (w.map Prod.snd).map f := by
      simp only [change,List.map_map,Function.comp_def]
    rw [slots,e,List.zip_map_right]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [fits,letters,names,List.all_map,Function.comp_apply,
    Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine and_congr Iff.rfl (forall_congr' fun z => imp_congr_right fun m =>
    forall_congr' fun q => imp_congr_right fun n => ?_)
  obtain ⟨a,h⟩ := occurs m
  obtain ⟨b,k⟩ := occurs n
  change S (f z.2) (f q.2) = ci z.1 q.1 ↔ _
  rw [p _ _ h _ _ k]

variable (d : Nat) (ci : I → I → Ordering) (U : Word A I → Prop)

private theorem seedMark (B : Supply A I) (T : Tables A I)
    (j : Nat) (a : Node A I) :
    seed d ci U B T (.mark j a) ↔ B j a ∧ j < d := by
  constructor
  · exact fun h => ⟨h.1 _ _ (.mark _ _),h.2⟩
  · rintro ⟨h,k⟩
    exact ⟨fun _ _ e => by cases e; exact h,k⟩

private theorem seedWord (B : Supply A I) (T : Tables A I)
    (w : Word A (Node A I)) :
    seed d ci U B T (.word w) ↔
      (∀ z ∈ w, B d z.2) ∧ (∃ u, U u ∧ fits ci (T d) u w = true) := by
  constructor
  · exact fun h => ⟨fun z m => h.1 _ _ (.word m),h.2⟩
  · rintro ⟨h,k⟩
    refine ⟨?_,k⟩
    intro j a e
    cases e with
    | word m => exact h _ m

theorem seedRename (B D : Supply A I) (T S : Tables A I)
    (f : Nat → Node A I → Node A I) (x : Node A I)
    (e : ∀ j a, Front d (d+1) x j a → (D j (f j a) ↔ B j a))
    (p : ∀ j a b, Front d (d+1) x j a → Front d (d+1) x j b →
      S j (f j a) (f j b) = T j a b) :
    seed d ci U D S (rename d (d+1) f x) ↔ seed d ci U B T x := by
  cases x with
  | atom a =>
    have h (M : Supply A I) (N : Tables A I) : seed d ci U M N (.atom a) :=
      ⟨(fun _ _ e => by cases e),True.intro⟩
    exact iff_of_true (h D S) (h B T)
  | mark j a =>
    rw [renameMark,seedMark,seedMark]
    apply and_congr_left
    intro h
    have l := Nat.lt_succ_of_lt h
    rw [renameBody,ite_eq_left l]
    exact e j a (.here (.mark j a) l)
  | word w =>
    have slot : renameBody d (d+1) f d = f d := by
      funext a
      rw [renameBody,ite_eq_left (Nat.lt_succ_self _)]
    rw [renameWord,slot,seedWord,seedWord]
    refine and_congr ?_ (exists_congr fun u => and_congr Iff.rfl ?_)
    · constructor
      · intro h z m
        exact (e d z.2 (.here (.word m) (Nat.lt_succ_self d))).mp
          (h _ (List.mem_map.mpr ⟨z,m,rfl⟩))
      · intro h z m
        obtain ⟨q,b,rfl⟩ := List.mem_map.mp m
        exact (e d q.2 (.here (.word b) (Nat.lt_succ_self d))).mpr (h _ b)
    · rw [fitsRename ci (T d) (S d) (f d) u w (fun _ x m _ y n =>
        p d x y (.here (.word m) (Nat.lt_succ_self d))
          (.here (.word n) (Nat.lt_succ_self d)))]

#print axioms fitsRename
#print axioms seedRename
end BM4Table
