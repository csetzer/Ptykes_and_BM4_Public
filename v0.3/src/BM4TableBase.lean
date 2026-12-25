import BM4TowerIteration
import BM4JointTable

/- Tables on names. Only the entries on the joint
   fragment will be used. Slots start at zero. -/
namespace BM4Table
open BM4Tower
variable {A I : Type}

abbrev Tables (A I : Type) := Nat → Node A I → Node A I → Ordering

def put (T : Tables A I) (i : Nat) (f : Node A I → Node A I → Ordering) :
    Tables A I :=
  fun j => if j = i then f else T j

end BM4Table
