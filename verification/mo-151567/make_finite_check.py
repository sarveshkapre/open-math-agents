"""Render the compact orbit certificate as a kernel-reducible Lean computation."""
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HEADER = r'''import Mathlib

namespace GolayFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Coordinate bitmasks of the twelve generator rows are 3189 shifted left by 0..11. -/
def coefficient (j : Nat) : Nat :=
  (List.range 12).foldl (fun x i => if (3189 <<< i).testBit j then x + 2^i else x) 0

def reduceVec (pivots : List Nat) (v : Nat) : Nat :=
  pivots.foldl (fun u r => min u (u ^^^ r)) v

def insertPivot (x : Nat) : List Nat → List Nat
  | [] => [x]
  | p :: ps => if p < x then x :: p :: ps else p :: insertPivot x ps

def basis (mask : Nat) : List Nat :=
  (List.range 23).foldl (fun p j =>
    if mask.testBit j then
      let x := reduceVec p (coefficient j)
      if x = 0 then p else insertPivot x p
    else p) []

def nextColumns (mask : Nat) : List Nat :=
  let bs := basis mask
  (List.range 23).filter (fun j => reduceVec bs (coefficient j) != 0)

def rotation (v : Nat) := (v >>> 1) ||| ((v % 2) <<< 22)

/-- Inverse of the five-cycle product used in the two-generator orbit calculation. -/
def targets : List Nat := [TWIST]

def twist (v : Nat) := ((List.range 23).zip targets).foldl
  (fun x (j,i) => if v.testBit j then x ||| (1 <<< i) else x) 0

/-- Low bit is the first move; the terminal 1 marks an empty suffix. -/
def walk : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | depth+1, word, x =>
    if word ≤ 1 then x else walk depth (word / 2) (if word % 2 = 0 then rotation x else twist x)

def codeRows := (List.range 12).reverse.map fun i => 3189 <<< i

theorem generatorsPreserve : targets.Nodup ∧ (∀ i ∈ targets, i < 23) ∧
    codeRows.all (fun r => reduceVec codeRows (rotation r) == 0 &&
      reduceVec codeRows (twist r) == 0) = true := by decide +kernel

structure Edge where
  col : Nat
  dest : Nat
  word : Nat
  deriving DecidableEq

def edgesCheck (mask : Nat) (edges : List Edge) : Bool :=
  edges.map Edge.col == nextColumns mask &&
    edges.all fun e => e.word > 0 && e.word < 2^23 &&
      walk 22 e.word (mask ||| (1 <<< e.col)) == e.dest

'''
def main():
    c = json.loads((ROOT/'orbit-certificate.json').read_text())
    twist = list(range(23))
    for cyc in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
        for a,b in zip(cyc,cyc[1:]+cyc[:1]):
            twist[b-1] = a-1
    lines = [HEADER.replace('TWIST', ','.join(map(str,twist)))]
    def word(w):
        return (1<<len(w)) | sum((ch=='t') << i for i,ch in enumerate(w))
    for i,(mask,edges) in enumerate(c['transitions']):
        vals = ', '.join(f'⟨{j},{d},{word(w)}⟩' for j,d,w in edges)
        lines.extend([f'def row{i} : List Edge := [{vals}]',
                      f'theorem geometry{i} : edgesCheck {mask} row{i} = true := by decide +kernel',''])
    leafMasks = c['leaves']
    stateMasks = [m for m,_ in c['transitions']]
    lines.append('def markedCount (m : Nat) := ((List.range 23).filter (fun j => m.testBit j)).length')
    lines.append('def terminalMasks : List Nat := ['+','.join(map(str,leafMasks))+']')
    lines.append('def graph : List (Nat × List Edge) := ['+','.join(f'({m},row{i})' for i,m in enumerate(stateMasks))+']')
    lines.append('def allMasks := graph.map Prod.fst ++ terminalMasks')
    lines.append('theorem closedGraph : allMasks.Nodup ∧ allMasks.contains 0 = true ∧')
    lines.append('    graph.all (fun (m,es) => !es.isEmpty && markedCount m < 12 && es.all (fun e =>')
    lines.append('      allMasks.contains e.dest && markedCount e.dest == markedCount m + 1)) = true ∧')
    lines.append('    terminalMasks.all (fun m => markedCount m == 12 && (nextColumns m).isEmpty) = true := by decide +kernel')
    # State weights are the three absorption probabilities. Independent recurrence uses
    # only the child masks and the labeled admissible-column counts from the certificate.
    leaves = c['leaves']
    dist = {m: tuple(Fraction(m==v) for v in leaves) for m in leaves}
    for m,edges in reversed(c['transitions']):
        dist[m] = tuple(sum(dist[d][t] for _,d,_ in edges)/len(edges) for t in range(3))
    assert dist[0] == (Fraction(957,1292),Fraction(2137,9044),Fraction(52,2261))
    def q(x):
        return f'({x.numerator} / {x.denominator} : ℚ)'
    for t in range(3):
        lines.append(f'def prob{t} : Nat → ℚ')
        for m,ps in sorted(dist.items()):
            lines.append(f'  | {m} => {q(ps[t])}')
        lines.extend(['  | _ => 0',''])
    for i,(m,_) in enumerate(c['transitions']):
        props=[f'(prob{t} {m} * (row{i}.length : ℚ) = ((row{i}.map fun e => prob{t} e.dest).sum))'
               for t in range(3)]
        lines.append(f'theorem average{i} : '+' ∧ '.join(props)+' := by decide +kernel')
    for t in range(3):
        props=[f'prob{t} {m} = {int(i==t)}' for i,m in enumerate(leaves)]
        props.append(f'prob{t} 0 = {q(dist[0][t])}')
        lines.append(f'theorem boundary{t} : '+' ∧ '.join(props)+' := by decide +kernel')
    lines+=['end GolayFinite','']
    (ROOT/'FiniteCheck.lean').write_text('\n'.join(lines))

if __name__=='__main__':
    main()
