"""Emit three small exact terminal stabilizer checks for the punctured Golay code."""
from collections import Counter
from pathlib import Path
from golay import COLUMNS, FULL, coordinates, members

LEAN = r'''import FiniteCheck

namespace GolayLeaf
open GolayFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Population count on eleven-bit subsets, using three four-bit lookups. -/
def nibble (x : Nat) := (4832986979334365456 >>> (4 * (x % 16))) % 16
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

'''
def main():
    lookup = sum(i.bit_count() << (4*i) for i in range(16))
    text = LEAN.replace('4832986979334365456',str(lookup))
    for i,(mask,order) in enumerate([(0xfff,20),(0x87ff,60),(0x1023ff,660)]):
        sp=coordinates(mask)
        tails=[sp[COLUMNS[j]] for j in members(FULL^mask)]
        rows=[(p,sum(1<<j for j,v in enumerate(tails) if v>>t&1)) for t,p in enumerate(members(mask))]
        freq=Counter(v.bit_count() for _,v in rows)
        rows.sort(key=lambda pair:(freq[pair[1].bit_count()],pair[1]))
        text+='\ndef leaf'+str(i)+' : List (Nat × Nat) := ['+', '.join(f'({p},{v})' for p,v in rows)+']\n'
        text+=f'theorem inputs{i} : inputOK {mask} leaf{i} = true := by decide +kernel\n'
        text+=f'theorem terminal{i} : order (leaf{i}.map Prod.snd) = {order} := by decide +kernel\n'
    (Path(__file__).with_name('LeafCheck.lean')).write_text(text+'\nend GolayLeaf\n')

if __name__=='__main__':
    main()
