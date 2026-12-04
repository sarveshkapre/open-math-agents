import FiniteCheck

namespace GolayLeaf
open GolayFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Population count on eleven-bit subsets, using three four-bit lookups. -/
def nibble (x : Nat) := (4841987667533046032 >>> (4 * (x % 16))) % 16
def countBits (x : Nat) := nibble x + nibble (x >>> 4) + nibble (x >>> 8)

theorem countBits_correct : (List.range 2048).all (fun x => countBits x ==
    ((List.range 11).filter (fun j => x.testBit j)).length) = true := by decide +kernel

def refineBlocks (x y : Nat) : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | (a,b) :: rest =>
    let c := a &&& x
    let d := b &&& y
    if countBits c != countBits d then none else do
      let other ← refineBlocks x y rest
      let outside := if c = a then other else (a ^^^ c, b ^^^ d) :: other
      return if c = 0 then outside else (c,d) :: outside

/-- Matched singleton blocks determine the permutation on all eleven columns. -/
def translate (blocks : List (Nat × Nat)) (row : Nat) :=
  blocks.foldl (fun w (a,b) => if (row &&& a) != 0 then w ||| b else w) 0

def choices : List Nat → List Nat → List (Nat × Nat) → Nat
  | [], _, _ => 1
  | x :: xs, ys, blocks =>
    if blocks.length = 11 then
      if (x :: xs).all (fun r => ys.contains (translate blocks r)) then 1 else 0
    else (ys.map fun y =>
      match refineBlocks x y blocks with
      | none => 0
      | some next => choices xs (ys.erase y) next).sum

def order (rows : List Nat) := choices rows rows [(2047,2047)]

/-- A row descriptor is the pivot coordinate and its eleven nonpivot bits.
The lifted row must be in the Golay code, with its single specified pivot bit. -/
def realRow (outside : List Nat) (pivot tail : Nat) :=
  ((List.range outside.length).zip outside).foldl
    (fun v (i,j) => if tail.testBit i then v ||| (1 <<< j) else v) (1 <<< pivot)

def inputOK (mask : Nat) (rows : List (Nat × Nat)) : Bool :=
  let outside := (List.range 23).filter (fun j => !(mask.testBit j))
  rows.length == 12 && outside.length == 11 && (rows.map Prod.fst).Nodup &&
    (rows.map Prod.snd).Nodup && rows.all (fun (p,v) => p < 23 && mask.testBit p &&
      v < 2048 && reduceVec codeRows (realRow outside p v) == 0)


def leaf0 : List (Nat × Nat) := [(7,493), (8,986), (1,1183), (3,1763), (9,1972), (4,435), (10,797), (5,870), (0,1141), (2,1355), (11,1594), (6,1740)]
theorem inputs0 : inputOK 4095 leaf0 = true := by decide +kernel
theorem terminal0 : order (leaf0.map Prod.snd) = 20 := by decide +kernel

def leaf1 : List (Nat × Nat) := [(7,2015), (6,253), (2,883), (10,1327), (3,1766), (9,1976), (4,438), (1,683), (5,876), (0,1146), (8,1505), (15,1589)]
theorem inputs1 : inputOK 34815 leaf1 = true := by decide +kernel
theorem terminal1 : order (leaf1.map Prod.snd) = 60 := by decide +kernel

def leaf2 : List (Nat × Nat) := [(8,2047), (2,219), (3,438), (20,573), (1,846), (7,993), (0,1260), (4,1323), (9,1365), (13,1650), (5,1671), (6,1944)]
theorem inputs2 : inputOK 1057791 leaf2 = true := by decide +kernel
theorem terminal2 : order (leaf2.map Prod.snd) = 660 := by decide +kernel

end GolayLeaf
