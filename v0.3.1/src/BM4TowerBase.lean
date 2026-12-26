import BM4Relabel

/- A closed tree with a separate argument slot for
   each empty-binder collapse. Marker numbers start
   at zero. The word arguments occupy the last slot. -/
namespace BM4Tower

inductive Node (A I : Type) where
  | atom (i : I)
  | mark (j : Nat) (b : Node A I)
  | word (w : List (A × Node A I))

end BM4Tower
