/-
Finite sub-check for the eight-column example in §14.64 of
PtyxFiniteDiagrams.tex.
Run with Lean 4.36.0, no Mathlib required.
This is a direct implementation of the three-row top rule of
Hunter, Definition 1.1, and the two scans. No imported BM4 library
or general preservation theorem is assumed.
-/
import Std
namespace BM4CutWitness
abbrev Column := Nat × Nat × Nat
abbrev Word := List Column

def depth (a : Word) (i : Nat) := (a[i]?.getD (0,0,0)).1
def level (a : Word) (i : Nat) := (a[i]?.getD (0,0,0)).2.1
def colour (a : Word) (i : Nat) := (a[i]?.getD (0,0,0)).2.2

-- Strict minima give the native parent chains. The first
-- comparison scan includes ties instead.
def minima (f : Nat → Nat) (ties : Bool) (bound : Nat) :
    List Nat → List Nat
  | [] => []
  | j :: js =>
    if f j < bound || (ties && f j == bound)
    then j :: minima f ties (f j) js
    else minima f ties bound js

def bottom (a : Word) (i : Nat) :=
  minima (depth a) false (depth a i) (List.range i).reverse

def middle (a : Word) (i : Nat) :=
  minima (level a) false (level a i) (bottom a i)

def top (a : Word) (i : Nat) :=
  minima (colour a) false (colour a i) (middle a i)

-- None when the last column has no top parent.
def expandTop (a : Word) (q : Nat) : Option Word := do
  let z := a.length - 1
  let p ← (top a z).head?
  let blocks := (List.range (q+1)).flatMap fun k =>
    (List.range (z-p)).map fun j =>
      let i := p+j
      let shift := fun (f : Word → Nat → Nat) (anc : Word → Nat → List Nat) =>
        f a i + if i == p || (anc a i).contains p then k*(f a z - f a p) else 0
      (shift depth bottom, shift level middle, colour a i)
  return a.take p ++ blocks

def subtree (a : Word) (i : Nat) :=
  ((List.range a.length).drop i).takeWhile fun j => j == i || depth a i < depth a j

-- Expand an exit in its original coordinates. Its first column
-- carries a smaller tag than a displayed node at the same depth.
def read (a : Word) (i : Nat) (normalize strict : Bool) : List (List Nat) :=
  (subtree a i).map fun j =>
    let stopped := fun k => i < k &&
      (level a k < level a i || (strict && level a k == level a i))
    let openNode := normalize && !(j :: bottom a j).any stopped
    [depth a j - depth a i, if openNode then 1 else 0,
     if openNode then level a j - level a i else level a j, colour a j]

def guard (a : Word) (i j : Nat) (strict : Bool) :=
  let rise := level a j < level a i
  compare (read a i rise false) (read a j rise strict) == .lt

def checkAt (a : Word) (strict : Bool) (i : Nat) : Bool :=
  let d := depth a i
  let m := level a i
  let t := colour a i
  let near := (List.range i).reverse.find? fun j => depth a j <= d
  let scan := minima (level a) true m (bottom a i)
  let shape := match (bottom a i).head? with
    | none => d == 0 && m == 0
    | some j => d == depth a j + 1 && m <= level a j + 1
  let edge := match (middle a i).head? with
    | none => m == 0
    | some j => t <= colour a j + 1
  let sorted := match near with
    | none => true
    | some j => depth a j != d ||
        compare (read a i false false) (read a j false false) != .gt
  let tie := match scan.head? with
    | none => true
    | some j => level a j != m || guard a i j false
  let caller := match scan.find? (fun j => colour a j <= t) with
    | none => true
    | some j => colour a j != t || guard a i j strict
  decide (t <= m) && shape && edge && sorted && tie && caller

def accepted (a : Word) (strict : Bool) :=
  (List.range a.length).all (checkAt a strict)

def source : Word :=
  [(0,0,0), (1,1,1), (2,2,1), (3,0,0),
   (2,2,0), (3,3,1), (4,4,1), (5,1,1)]

def once : Word :=
  source.take 7 ++ [(5,1,0), (6,2,1), (7,3,1), (8,0,0),
                    (7,3,0), (8,4,1), (9,5,1)]

def twice : Word :=
  once ++ [(10,2,0), (11,3,1), (12,4,1), (13,0,0),
           (12,4,0), (13,5,1), (14,6,1)]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem copies : top source 7 = [0] ∧
    expandTop source 1 = some once ∧ expandTop source 2 = some twice := by
  decide +kernel

theorem separation : accepted source false = true ∧
    accepted source true = false ∧ accepted once false = true ∧
    accepted twice false = false := by
  decide +kernel

theorem decidingPair : guard source 4 0 false = true ∧
    guard source 4 0 true = false ∧ guard once 11 7 false = true ∧
    guard twice 11 7 false = false := by
  decide +kernel

def rejected (a : Word) (strict : Bool) :=
  (List.range a.length).filter fun i => !(checkAt a strict i)

theorem failedPositions :
    rejected source true = [4] ∧ rejected twice false = [11] := by
  decide +kernel

#print axioms failedPositions
#print axioms copies
#print axioms separation
#print axioms decidingPair
end BM4CutWitness
