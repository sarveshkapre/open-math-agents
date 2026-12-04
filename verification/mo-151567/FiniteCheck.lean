import Mathlib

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
def targets : List Nat := [0,1,8,4,18,5,9,22,6,16,17,10,3,12,15,20,2,7,13,14,21,19,11]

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


def row0 : List Edge := [⟨0,1,1⟩, ⟨1,1,2⟩, ⟨2,1,4⟩, ⟨3,1,8⟩, ⟨4,1,16⟩, ⟨5,1,32⟩, ⟨6,1,39⟩, ⟨7,1,78⟩, ⟨8,1,79⟩, ⟨9,1,19⟩, ⟨10,1,37⟩, ⟨11,1,74⟩, ⟨12,1,17⟩, ⟨13,1,34⟩, ⟨14,1,68⟩, ⟨15,1,136⟩, ⟨16,1,9⟩, ⟨17,1,18⟩, ⟨18,1,36⟩, ⟨19,1,72⟩, ⟨20,1,144⟩, ⟨21,1,145⟩, ⟨22,1,149⟩]
theorem geometry0 : edgesCheck 0 row0 = true := by decide +kernel

def row1 : List Edge := [⟨1,3,1⟩, ⟨2,3,1281⟩, ⟨3,3,605⟩, ⟨4,3,302⟩, ⟨5,3,324⟩, ⟨6,3,1132⟩, ⟨7,3,174⟩, ⟨8,3,640⟩, ⟨9,3,1161⟩, ⟨10,3,182⟩, ⟨11,3,170⟩, ⟨12,3,1211⟩, ⟨13,3,178⟩, ⟨14,3,613⟩, ⟨15,3,306⟩, ⟨16,3,580⟩, ⟨17,3,349⟩, ⟨18,3,357⟩, ⟨19,3,628⟩, ⟨20,3,1348⟩, ⟨21,3,1140⟩, ⟨22,3,298⟩]
theorem geometry1 : edgesCheck 1 row1 = true := by decide +kernel

def row2 : List Edge := [⟨2,7,1⟩, ⟨3,7,3668⟩, ⟨4,7,1838⟩, ⟨5,7,596⟩, ⟨6,7,15⟩, ⟨7,7,1459⟩, ⟨8,7,31⟩, ⟨9,7,7⟩, ⟨10,7,950⟩, ⟨11,7,364⟩, ⟨12,7,340⟩, ⟨13,7,681⟩, ⟨14,7,1644⟩, ⟨15,7,7448⟩, ⟨16,7,3⟩, ⟨17,7,2919⟩, ⟨18,7,1363⟩, ⟨19,7,3289⟩, ⟨20,7,4920⟩, ⟨21,7,2696⟩, ⟨22,7,729⟩]
theorem geometry2 : edgesCheck 3 row2 = true := by decide +kernel

def row3 : List Edge := [⟨3,15,1⟩, ⟨4,15,7606⟩, ⟨5,15,1193⟩, ⟨6,15,4405⟩, ⟨7,15,1459⟩, ⟨8,15,7691⟩, ⟨9,15,1458⟩, ⟨10,15,10395⟩, ⟨11,15,11536⟩, ⟨12,15,2483⟩, ⟨13,15,946⟩, ⟨14,15,15021⟩, ⟨15,15,6691⟩, ⟨16,15,15383⟩, ⟨17,15,46146⟩, ⟨18,15,16490⟩, ⟨19,15,3275⟩, ⟨20,15,12704⟩, ⟨21,15,10786⟩, ⟨22,15,853⟩]
theorem geometry3 : edgesCheck 7 row3 = true := by decide +kernel

def row4 : List Edge := [⟨4,31,1⟩, ⟨5,47,1⟩, ⟨6,31,2357⟩, ⟨7,31,70088⟩, ⟨8,31,127313⟩, ⟨9,31,13801⟩, ⟨10,31,89165⟩, ⟨11,31,11536⟩, ⟨12,31,6482⟩, ⟨13,31,19601⟩, ⟨14,47,13690⟩, ⟨15,31,43764⟩, ⟨16,31,46038⟩, ⟨17,47,5851⟩, ⟨18,31,22081⟩, ⟨19,31,3275⟩, ⟨20,31,36389⟩, ⟨21,31,5851⟩, ⟨22,31,853⟩]
theorem geometry4 : edgesCheck 15 row4 = true := by decide +kernel

def row5 : List Edge := [⟨5,63,1⟩, ⟨6,63,22833⟩, ⟨7,159,1⟩, ⟨8,63,96749⟩, ⟨9,63,46408⟩, ⟨10,159,39962⟩, ⟨11,63,25613⟩, ⟨12,159,6482⟩, ⟨13,63,49256⟩, ⟨14,63,21056⟩, ⟨15,63,27380⟩, ⟨16,63,336455⟩, ⟨17,63,38835⟩, ⟨18,63,20661⟩, ⟨19,63,369416⟩, ⟨20,63,73462⟩, ⟨21,63,139684⟩, ⟨22,63,853⟩]
theorem geometry5 : edgesCheck 31 row5 = true := by decide +kernel

def row6 : List Edge := [⟨4,63,1⟩, ⟨6,63,91271⟩, ⟨7,63,279858⟩, ⟨8,63,14040⟩, ⟨9,63,49751⟩, ⟨10,63,80006⟩, ⟨11,63,117406⟩, ⟨12,63,16009⟩, ⟨13,63,10329⟩, ⟨14,16431,1⟩, ⟨15,63,92490⟩, ⟨16,63,126288⟩, ⟨17,16431,3908⟩, ⟨18,63,50754⟩, ⟨19,63,227416⟩, ⟨20,63,257331⟩, ⟨21,63,165497⟩, ⟨22,63,253287⟩]
theorem geometry6 : edgesCheck 47 row6 = true := by decide +kernel

def row7 : List Edge := [⟨6,127,1⟩, ⟨7,127,595133⟩, ⟨8,127,147899⟩, ⟨9,127,35240⟩, ⟨10,127,12899⟩, ⟨11,127,65797⟩, ⟨12,127,324570⟩, ⟨13,127,710711⟩, ⟨14,16447,1⟩, ⟨15,127,83854⟩, ⟨16,127,213820⟩, ⟨17,16447,38835⟩, ⟨18,127,44902⟩, ⟨19,127,15212⟩, ⟨20,127,944188⟩, ⟨21,127,238658⟩, ⟨22,127,853⟩]
theorem geometry7 : edgesCheck 63 row7 = true := by decide +kernel

def row8 : List Edge := [⟨5,127,595133⟩, ⟨6,127,22833⟩, ⟨8,127,84676⟩, ⟨9,127,147884⟩, ⟨10,1183,1⟩, ⟨11,127,67842⟩, ⟨12,1183,1459⟩, ⟨13,127,78800⟩, ⟨14,127,23894⟩, ⟨15,127,173021⟩, ⟨16,127,227417⟩, ⟨17,127,86045⟩, ⟨18,127,223523⟩, ⟨19,127,320327⟩, ⟨20,127,194451⟩, ⟨21,127,64235⟩, ⟨22,127,91467⟩]
theorem geometry8 : edgesCheck 159 row8 = true := by decide +kernel

def row9 : List Edge := [⟨4,16447,1⟩, ⟨6,16447,850⟩, ⟨7,16447,21557⟩, ⟨8,16447,62311⟩, ⟨9,16447,58519⟩, ⟨10,16447,1892⟩, ⟨11,16447,31581⟩, ⟨12,16447,15617⟩, ⟨13,16447,17368⟩, ⟨15,16447,25604⟩, ⟨16,16447,49970⟩, ⟨17,147503,1⟩, ⟨18,16447,60983⟩, ⟨19,16447,3418⟩, ⟨20,16447,6842⟩, ⟨21,16447,3676⟩, ⟨22,16447,13690⟩]
theorem geometry9 : edgesCheck 16431 row9 = true := by decide +kernel

def row10 : List Edge := [⟨7,255,1⟩, ⟨8,255,176358⟩, ⟨9,255,18856⟩, ⟨10,1151,1⟩, ⟨11,1151,117406⟩, ⟨12,255,91271⟩, ⟨13,255,492646⟩, ⟨14,1151,1671969⟩, ⟨15,1151,301614⟩, ⟨16,65663,1⟩, ⟨17,1151,402649⟩, ⟨18,1151,158146⟩, ⟨19,255,377465⟩, ⟨20,255,648007⟩, ⟨21,65663,37106⟩, ⟨22,255,853⟩]
theorem geometry10 : edgesCheck 127 row10 = true := by decide +kernel

def row11 : List Edge := [⟨6,1151,1671969⟩, ⟨7,1151,471619⟩, ⟨8,1151,211235⟩, ⟨9,1151,506323⟩, ⟨10,1151,577072⟩, ⟨11,1151,46824⟩, ⟨12,1151,34874⟩, ⟨13,1151,150245⟩, ⟨15,1151,89291⟩, ⟨16,1151,146050⟩, ⟨17,147519,1⟩, ⟨18,1151,44902⟩, ⟨19,1151,41909⟩, ⟨20,1151,413901⟩, ⟨21,1151,630090⟩, ⟨22,1151,150807⟩]
theorem geometry11 : edgesCheck 16447 row11 = true := by decide +kernel

def row12 : List Edge := [⟨5,65663,91377⟩, ⟨6,65663,9229⟩, ⟨8,65663,58130⟩, ⟨9,65663,38930⟩, ⟨11,65663,67842⟩, ⟨13,65663,11409⟩, ⟨14,65663,12864⟩, ⟨15,65663,146448⟩, ⟨16,65663,102459⟩, ⟨17,65663,67364⟩, ⟨18,65663,90564⟩, ⟨19,65663,165159⟩, ⟨20,65663,151088⟩, ⟨21,65663,5697⟩, ⟨22,65663,7020⟩]
theorem geometry12 : edgesCheck 1183 row12 = true := by decide +kernel

def row13 : List Edge := [⟨4,147519,1⟩, ⟨6,147519,850⟩, ⟨7,147519,6567⟩, ⟨8,147519,7415⟩, ⟨9,147519,3908⟩, ⟨10,147519,1892⟩, ⟨11,147519,7225⟩, ⟨12,147519,15617⟩, ⟨13,147519,665⟩, ⟨15,147519,4613⟩, ⟨16,147519,8887⟩, ⟨18,147519,587⟩, ⟨19,147519,3418⟩, ⟨20,147519,6842⟩, ⟨21,147519,1193⟩, ⟨22,147519,3347⟩]
theorem geometry13 : edgesCheck 147503 row13 = true := by decide +kernel

def row14 : List Edge := [⟨8,511,1⟩, ⟨9,767,1⟩, ⟨10,511,265687⟩, ⟨11,2303,1⟩, ⟨12,511,700256⟩, ⟨13,767,154469⟩, ⟨14,2303,1150985⟩, ⟨15,2303,623904⟩, ⟨16,511,2273394⟩, ⟨17,511,22833⟩, ⟨18,511,1338138⟩, ⟨19,2303,22833⟩, ⟨20,767,60348⟩, ⟨21,511,1296014⟩, ⟨22,511,853⟩]
theorem geometry14 : edgesCheck 255 row14 = true := by decide +kernel

def row15 : List Edge := [⟨7,511,265687⟩, ⟨8,2303,314593⟩, ⟨9,2303,114809⟩, ⟨11,3199,1⟩, ⟨12,511,91271⟩, ⟨13,2303,12899⟩, ⟨14,2303,941680⟩, ⟨15,2303,83854⟩, ⟨16,511,240762⟩, ⟨17,2303,232163⟩, ⟨18,2303,92610⟩, ⟨19,511,467693⟩, ⟨20,511,586703⟩, ⟨21,511,505115⟩, ⟨22,2303,853⟩]
theorem geometry15 : edgesCheck 1151 row15 = true := by decide +kernel

def row16 : List Edge := [⟨7,511,2273394⟩, ⟨8,511,183521⟩, ⟨9,511,107290⟩, ⟨10,511,240762⟩, ⟨11,511,254933⟩, ⟨12,511,117188⟩, ⟨13,511,38178⟩, ⟨14,511,139382⟩, ⟨15,511,62657⟩, ⟨17,511,963311⟩, ⟨18,511,330190⟩, ⟨19,511,295767⟩, ⟨20,511,416483⟩, ⟨22,511,145556⟩]
theorem geometry16 : edgesCheck 65663 row16 = true := by decide +kernel

def row17 : List Edge := [⟨6,3199,61149⟩, ⟨7,3199,110⟩, ⟨8,3199,85537⟩, ⟨9,3199,35240⟩, ⟨10,3199,27602⟩, ⟨11,3199,4006⟩, ⟨12,3199,9290⟩, ⟨13,3199,9627⟩, ⟨15,3199,56505⟩, ⟨16,3199,126273⟩, ⟨18,3199,6582⟩, ⟨19,3199,41909⟩, ⟨20,3199,43721⟩, ⟨21,3199,4325⟩, ⟨22,3199,41927⟩]
theorem geometry17 : edgesCheck 147519 row17 = true := by decide +kernel

def row18 : List Edge := [⟨9,1023,1⟩, ⟨10,1023,265687⟩, ⟨11,1023,1447274⟩, ⟨12,1023,1705383⟩, ⟨13,1023,1124890⟩, ⟨14,1023,308938⟩, ⟨15,33279,1⟩, ⟨16,1023,183521⟩, ⟨17,1023,14641⟩, ⟨19,1023,401962⟩, ⟨20,1023,527831⟩, ⟨21,1023,1917488⟩, ⟨22,1023,853⟩]
theorem geometry18 : edgesCheck 511 row18 = true := by decide +kernel

def row19 : List Edge := [⟨8,1023,1⟩, ⟨10,1023,1508802⟩, ⟨11,1023,3626568⟩, ⟨12,1023,693080⟩, ⟨13,8959,1⟩, ⟨14,1023,172826⟩, ⟨15,1023,82348⟩, ⟨16,1023,114809⟩, ⟨17,1023,22833⟩, ⟨18,1023,4218189⟩, ⟨19,1023,168082⟩, ⟨20,8959,3721⟩, ⟨21,1023,669518⟩, ⟨22,1023,347082⟩]
theorem geometry19 : edgesCheck 767 row19 = true := by decide +kernel

def row20 : List Edge := [⟨8,1023,1447274⟩, ⟨9,1023,3626568⟩, ⟨10,33279,265687⟩, ⟨12,33279,201917⟩, ⟨13,1023,365448⟩, ⟨14,18687,1⟩, ⟨15,18687,109292⟩, ⟨16,1023,369105⟩, ⟨17,1023,666010⟩, ⟨18,1023,393623⟩, ⟨19,18687,82397⟩, ⟨20,1023,587696⟩, ⟨21,1023,1173406⟩, ⟨22,1023,2306978⟩]
theorem geometry20 : edgesCheck 2303 row20 = true := by decide +kernel

def row21 : List Edge := [⟨7,33279,265687⟩, ⟨8,33279,110822⟩, ⟨9,33279,18856⟩, ⟨12,33279,22146⟩, ⟨13,33279,36711⟩, ⟨14,33279,12864⟩, ⟨15,33279,63763⟩, ⟨16,33279,240762⟩, ⟨17,33279,252129⟩, ⟨18,33279,44902⟩, ⟨19,33279,187406⟩, ⟨20,33279,586703⟩, ⟨21,33279,45857⟩, ⟨22,33279,350128⟩]
theorem geometry21 : edgesCheck 3199 row21 = true := by decide +kernel

def row22 : List Edge := [⟨10,2047,1⟩, ⟨11,2047,712359⟩, ⟨12,2047,1745882⟩, ⟨13,9215,1⟩, ⟨14,2047,308938⟩, ⟨15,33791,1⟩, ⟨16,33791,114809⟩, ⟨17,2047,14641⟩, ⟨20,9215,236354⟩, ⟨21,33791,1031445⟩, ⟨22,2047,853⟩]
theorem geometry22 : edgesCheck 1023 row22 = true := by decide +kernel

def row23 : List Edge := [⟨9,33791,1⟩, ⟨10,33791,1116849⟩, ⟨11,33791,697109⟩, ⟨12,33791,26730⟩, ⟨13,33791,33748⟩, ⟨14,33791,56418⟩, ⟨16,33791,168996⟩, ⟨17,33791,14641⟩, ⟨19,33791,225942⟩, ⟨20,33791,511675⟩, ⟨21,33791,20938⟩, ⟨22,33791,314593⟩]
theorem geometry23 : edgesCheck 33279 row23 = true := by decide +kernel

def row24 : List Edge := [⟨8,9215,1⟩, ⟨10,9215,12399⟩, ⟨11,9215,18856⟩, ⟨12,9215,156690⟩, ⟨14,9215,20523⟩, ⟨15,9215,69862⟩, ⟨16,9215,114809⟩, ⟨17,9215,22833⟩, ⟨18,9215,77361⟩, ⟨19,9215,10001⟩, ⟨20,1057535,1⟩, ⟨21,9215,89226⟩, ⟨22,9215,151301⟩]
theorem geometry24 : edgesCheck 8959 row24 = true := by decide +kernel

def row25 : List Edge := [⟨8,2047,177866⟩, ⟨9,33791,991527⟩, ⟨10,33791,29361⟩, ⟨12,33791,463293⟩, ⟨13,2047,116176⟩, ⟨15,51455,1⟩, ⟨16,2047,1923203⟩, ⟨17,33791,346979⟩, ⟨18,2047,473915⟩, ⟨19,51455,6185⟩, ⟨20,2047,287575⟩, ⟨21,2047,1677862⟩, ⟨22,33791,13365⟩]
theorem geometry25 : edgesCheck 18687 row25 = true := by decide +kernel

def row26 : List Edge := [⟨11,4095,1⟩, ⟨13,4095,436702⟩, ⟨15,34815,1⟩, ⟨16,4095,1187287⟩, ⟨17,34815,134615⟩, ⟨21,4095,695724⟩, ⟨22,4095,853⟩]
theorem geometry26 : edgesCheck 2047 row26 = true := by decide +kernel

def row27 : List Edge := [⟨10,4095,436702⟩, ⟨12,4095,26275⟩, ⟨14,4095,308938⟩, ⟨15,4095,50829⟩, ⟨16,4095,507173⟩, ⟨20,1057791,1⟩, ⟨21,4095,1847989⟩]
theorem geometry27 : edgesCheck 9215 row27 = true := by decide +kernel

def row28 : List Edge := [⟨10,34815,1⟩, ⟨11,4095,290889⟩, ⟨12,4095,693080⟩, ⟨13,4095,50829⟩, ⟨14,4095,1752448⟩, ⟨17,34815,14641⟩, ⟨20,4095,552023⟩, ⟨22,4095,6178574⟩]
theorem geometry28 : edgesCheck 33791 row28 = true := by decide +kernel

def row29 : List Edge := [⟨8,1057791,1⟩, ⟨10,1057791,4966⟩, ⟨11,1057791,16807⟩, ⟨12,1057791,19800⟩, ⟨14,1057791,20523⟩, ⟨15,1057791,3721⟩, ⟨16,1057791,85593⟩, ⟨17,1057791,22833⟩, ⟨18,1057791,32797⟩, ⟨19,1057791,7982⟩, ⟨21,1057791,14361⟩, ⟨22,1057791,60962⟩]
theorem geometry29 : edgesCheck 1057535 row29 = true := by decide +kernel

def row30 : List Edge := [⟨8,34815,217644⟩, ⟨9,34815,62118⟩, ⟨10,34815,24662⟩, ⟨12,34815,305031⟩, ⟨13,34815,116176⟩, ⟨16,34815,31896⟩, ⟨17,34815,5481⟩, ⟨18,34815,116744⟩, ⟨20,34815,190774⟩, ⟨21,34815,89713⟩, ⟨22,34815,84498⟩]
theorem geometry30 : edgesCheck 51455 row30 = true := by decide +kernel

def markedCount (m : Nat) := ((List.range 23).filter (fun j => m.testBit j)).length
def terminalMasks : List Nat := [4095,34815,1057791]
def graph : List (Nat × List Edge) := [(0,row0),(1,row1),(3,row2),(7,row3),(15,row4),(31,row5),(47,row6),(63,row7),(159,row8),(16431,row9),(127,row10),(16447,row11),(1183,row12),(147503,row13),(255,row14),(1151,row15),(65663,row16),(147519,row17),(511,row18),(767,row19),(2303,row20),(3199,row21),(1023,row22),(33279,row23),(8959,row24),(18687,row25),(2047,row26),(9215,row27),(33791,row28),(1057535,row29),(51455,row30)]
def allMasks := graph.map Prod.fst ++ terminalMasks
theorem closedGraph : allMasks.Nodup ∧ allMasks.contains 0 = true ∧
    graph.all (fun (m,es) => !es.isEmpty && markedCount m < 12 && es.all (fun e =>
      allMasks.contains e.dest && markedCount e.dest == markedCount m + 1)) = true ∧
    terminalMasks.all (fun m => markedCount m == 12 && (nextColumns m).isEmpty) = true := by decide +kernel
def prob0 : Nat → ℚ
  | 0 => (957 / 1292 : ℚ)
  | 1 => (957 / 1292 : ℚ)
  | 3 => (957 / 1292 : ℚ)
  | 7 => (957 / 1292 : ℚ)
  | 15 => (957 / 1292 : ℚ)
  | 31 => (64179 / 86632 : ℚ)
  | 47 => (32059 / 43316 : ℚ)
  | 63 => (705 / 952 : ℚ)
  | 127 => (3777 / 5096 : ℚ)
  | 159 => (64299 / 86632 : ℚ)
  | 255 => (4737 / 6370 : ℚ)
  | 511 => (3 / 4 : ℚ)
  | 767 => (963 / 1274 : ℚ)
  | 1023 => (3 / 4 : ℚ)
  | 1151 => (9363 / 12740 : ℚ)
  | 1183 => (3 / 4 : ℚ)
  | 2047 => (5 / 7 : ℚ)
  | 2303 => (1839 / 2548 : ℚ)
  | 3199 => (3 / 4 : ℚ)
  | 4095 => (1 / 1 : ℚ)
  | 8959 => (72 / 91 : ℚ)
  | 9215 => (6 / 7 : ℚ)
  | 16431 => (31911 / 43316 : ℚ)
  | 16447 => (1875 / 2548 : ℚ)
  | 18687 => (225 / 364 : ℚ)
  | 33279 => (3 / 4 : ℚ)
  | 33791 => (3 / 4 : ℚ)
  | 34815 => (0 / 1 : ℚ)
  | 51455 => (0 / 1 : ℚ)
  | 65663 => (3 / 4 : ℚ)
  | 147503 => (3 / 4 : ℚ)
  | 147519 => (3 / 4 : ℚ)
  | 1057535 => (0 / 1 : ℚ)
  | 1057791 => (0 / 1 : ℚ)
  | _ => 0

def prob1 : Nat → ℚ
  | 0 => (2137 / 9044 : ℚ)
  | 1 => (2137 / 9044 : ℚ)
  | 3 => (2137 / 9044 : ℚ)
  | 7 => (2137 / 9044 : ℚ)
  | 15 => (2137 / 9044 : ℚ)
  | 31 => (224935 / 952952 : ℚ)
  | 47 => (113219 / 476476 : ℚ)
  | 63 => (32189 / 136136 : ℚ)
  | 127 => (13177 / 56056 : ℚ)
  | 159 => (222995 / 952952 : ℚ)
  | 255 => (3205 / 14014 : ℚ)
  | 511 => (905 / 4004 : ℚ)
  | 767 => (207 / 1078 : ℚ)
  | 1023 => (69 / 308 : ℚ)
  | 1151 => (6911 / 28028 : ℚ)
  | 1183 => (905 / 4004 : ℚ)
  | 2047 => (2 / 7 : ℚ)
  | 2303 => (7331 / 28028 : ℚ)
  | 3199 => (1 / 4 : ℚ)
  | 4095 => (0 / 1 : ℚ)
  | 8959 => (0 / 1 : ℚ)
  | 9215 => (0 / 1 : ℚ)
  | 16431 => (117679 / 476476 : ℚ)
  | 16447 => (6917 / 28028 : ℚ)
  | 18687 => (139 / 364 : ℚ)
  | 33279 => (1 / 4 : ℚ)
  | 33791 => (1 / 4 : ℚ)
  | 34815 => (1 / 1 : ℚ)
  | 51455 => (1 / 1 : ℚ)
  | 65663 => (905 / 4004 : ℚ)
  | 147503 => (1 / 4 : ℚ)
  | 147519 => (1 / 4 : ℚ)
  | 1057535 => (0 / 1 : ℚ)
  | 1057791 => (0 / 1 : ℚ)
  | _ => 0

def prob2 : Nat → ℚ
  | 0 => (52 / 2261 : ℚ)
  | 1 => (52 / 2261 : ℚ)
  | 3 => (52 / 2261 : ℚ)
  | 7 => (52 / 2261 : ℚ)
  | 15 => (52 / 2261 : ℚ)
  | 31 => (212 / 9163 : ℚ)
  | 47 => (12 / 539 : ℚ)
  | 63 => (783 / 34034 : ℚ)
  | 127 => (333 / 14014 : ℚ)
  | 159 => (5667 / 238238 : ℚ)
  | 255 => (969 / 35035 : ℚ)
  | 511 => (24 / 1001 : ℚ)
  | 767 => (365 / 7007 : ℚ)
  | 1023 => (2 / 77 : ℚ)
  | 1151 => (648 / 35035 : ℚ)
  | 1183 => (24 / 1001 : ℚ)
  | 2047 => (0 / 1 : ℚ)
  | 2303 => (9 / 539 : ℚ)
  | 3199 => (0 / 1 : ℚ)
  | 4095 => (0 / 1 : ℚ)
  | 8959 => (19 / 91 : ℚ)
  | 9215 => (1 / 7 : ℚ)
  | 16431 => (1944 / 119119 : ℚ)
  | 16447 => (243 / 14014 : ℚ)
  | 18687 => (0 / 1 : ℚ)
  | 33279 => (0 / 1 : ℚ)
  | 33791 => (0 / 1 : ℚ)
  | 34815 => (0 / 1 : ℚ)
  | 51455 => (0 / 1 : ℚ)
  | 65663 => (24 / 1001 : ℚ)
  | 147503 => (0 / 1 : ℚ)
  | 147519 => (0 / 1 : ℚ)
  | 1057535 => (1 / 1 : ℚ)
  | 1057791 => (1 / 1 : ℚ)
  | _ => 0

theorem average0 : (prob0 0 * (row0.length : ℚ) = ((row0.map fun e => prob0 e.dest).sum)) ∧ (prob1 0 * (row0.length : ℚ) = ((row0.map fun e => prob1 e.dest).sum)) ∧ (prob2 0 * (row0.length : ℚ) = ((row0.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average1 : (prob0 1 * (row1.length : ℚ) = ((row1.map fun e => prob0 e.dest).sum)) ∧ (prob1 1 * (row1.length : ℚ) = ((row1.map fun e => prob1 e.dest).sum)) ∧ (prob2 1 * (row1.length : ℚ) = ((row1.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average2 : (prob0 3 * (row2.length : ℚ) = ((row2.map fun e => prob0 e.dest).sum)) ∧ (prob1 3 * (row2.length : ℚ) = ((row2.map fun e => prob1 e.dest).sum)) ∧ (prob2 3 * (row2.length : ℚ) = ((row2.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average3 : (prob0 7 * (row3.length : ℚ) = ((row3.map fun e => prob0 e.dest).sum)) ∧ (prob1 7 * (row3.length : ℚ) = ((row3.map fun e => prob1 e.dest).sum)) ∧ (prob2 7 * (row3.length : ℚ) = ((row3.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average4 : (prob0 15 * (row4.length : ℚ) = ((row4.map fun e => prob0 e.dest).sum)) ∧ (prob1 15 * (row4.length : ℚ) = ((row4.map fun e => prob1 e.dest).sum)) ∧ (prob2 15 * (row4.length : ℚ) = ((row4.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average5 : (prob0 31 * (row5.length : ℚ) = ((row5.map fun e => prob0 e.dest).sum)) ∧ (prob1 31 * (row5.length : ℚ) = ((row5.map fun e => prob1 e.dest).sum)) ∧ (prob2 31 * (row5.length : ℚ) = ((row5.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average6 : (prob0 47 * (row6.length : ℚ) = ((row6.map fun e => prob0 e.dest).sum)) ∧ (prob1 47 * (row6.length : ℚ) = ((row6.map fun e => prob1 e.dest).sum)) ∧ (prob2 47 * (row6.length : ℚ) = ((row6.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average7 : (prob0 63 * (row7.length : ℚ) = ((row7.map fun e => prob0 e.dest).sum)) ∧ (prob1 63 * (row7.length : ℚ) = ((row7.map fun e => prob1 e.dest).sum)) ∧ (prob2 63 * (row7.length : ℚ) = ((row7.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average8 : (prob0 159 * (row8.length : ℚ) = ((row8.map fun e => prob0 e.dest).sum)) ∧ (prob1 159 * (row8.length : ℚ) = ((row8.map fun e => prob1 e.dest).sum)) ∧ (prob2 159 * (row8.length : ℚ) = ((row8.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average9 : (prob0 16431 * (row9.length : ℚ) = ((row9.map fun e => prob0 e.dest).sum)) ∧ (prob1 16431 * (row9.length : ℚ) = ((row9.map fun e => prob1 e.dest).sum)) ∧ (prob2 16431 * (row9.length : ℚ) = ((row9.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average10 : (prob0 127 * (row10.length : ℚ) = ((row10.map fun e => prob0 e.dest).sum)) ∧ (prob1 127 * (row10.length : ℚ) = ((row10.map fun e => prob1 e.dest).sum)) ∧ (prob2 127 * (row10.length : ℚ) = ((row10.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average11 : (prob0 16447 * (row11.length : ℚ) = ((row11.map fun e => prob0 e.dest).sum)) ∧ (prob1 16447 * (row11.length : ℚ) = ((row11.map fun e => prob1 e.dest).sum)) ∧ (prob2 16447 * (row11.length : ℚ) = ((row11.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average12 : (prob0 1183 * (row12.length : ℚ) = ((row12.map fun e => prob0 e.dest).sum)) ∧ (prob1 1183 * (row12.length : ℚ) = ((row12.map fun e => prob1 e.dest).sum)) ∧ (prob2 1183 * (row12.length : ℚ) = ((row12.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average13 : (prob0 147503 * (row13.length : ℚ) = ((row13.map fun e => prob0 e.dest).sum)) ∧ (prob1 147503 * (row13.length : ℚ) = ((row13.map fun e => prob1 e.dest).sum)) ∧ (prob2 147503 * (row13.length : ℚ) = ((row13.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average14 : (prob0 255 * (row14.length : ℚ) = ((row14.map fun e => prob0 e.dest).sum)) ∧ (prob1 255 * (row14.length : ℚ) = ((row14.map fun e => prob1 e.dest).sum)) ∧ (prob2 255 * (row14.length : ℚ) = ((row14.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average15 : (prob0 1151 * (row15.length : ℚ) = ((row15.map fun e => prob0 e.dest).sum)) ∧ (prob1 1151 * (row15.length : ℚ) = ((row15.map fun e => prob1 e.dest).sum)) ∧ (prob2 1151 * (row15.length : ℚ) = ((row15.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average16 : (prob0 65663 * (row16.length : ℚ) = ((row16.map fun e => prob0 e.dest).sum)) ∧ (prob1 65663 * (row16.length : ℚ) = ((row16.map fun e => prob1 e.dest).sum)) ∧ (prob2 65663 * (row16.length : ℚ) = ((row16.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average17 : (prob0 147519 * (row17.length : ℚ) = ((row17.map fun e => prob0 e.dest).sum)) ∧ (prob1 147519 * (row17.length : ℚ) = ((row17.map fun e => prob1 e.dest).sum)) ∧ (prob2 147519 * (row17.length : ℚ) = ((row17.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average18 : (prob0 511 * (row18.length : ℚ) = ((row18.map fun e => prob0 e.dest).sum)) ∧ (prob1 511 * (row18.length : ℚ) = ((row18.map fun e => prob1 e.dest).sum)) ∧ (prob2 511 * (row18.length : ℚ) = ((row18.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average19 : (prob0 767 * (row19.length : ℚ) = ((row19.map fun e => prob0 e.dest).sum)) ∧ (prob1 767 * (row19.length : ℚ) = ((row19.map fun e => prob1 e.dest).sum)) ∧ (prob2 767 * (row19.length : ℚ) = ((row19.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average20 : (prob0 2303 * (row20.length : ℚ) = ((row20.map fun e => prob0 e.dest).sum)) ∧ (prob1 2303 * (row20.length : ℚ) = ((row20.map fun e => prob1 e.dest).sum)) ∧ (prob2 2303 * (row20.length : ℚ) = ((row20.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average21 : (prob0 3199 * (row21.length : ℚ) = ((row21.map fun e => prob0 e.dest).sum)) ∧ (prob1 3199 * (row21.length : ℚ) = ((row21.map fun e => prob1 e.dest).sum)) ∧ (prob2 3199 * (row21.length : ℚ) = ((row21.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average22 : (prob0 1023 * (row22.length : ℚ) = ((row22.map fun e => prob0 e.dest).sum)) ∧ (prob1 1023 * (row22.length : ℚ) = ((row22.map fun e => prob1 e.dest).sum)) ∧ (prob2 1023 * (row22.length : ℚ) = ((row22.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average23 : (prob0 33279 * (row23.length : ℚ) = ((row23.map fun e => prob0 e.dest).sum)) ∧ (prob1 33279 * (row23.length : ℚ) = ((row23.map fun e => prob1 e.dest).sum)) ∧ (prob2 33279 * (row23.length : ℚ) = ((row23.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average24 : (prob0 8959 * (row24.length : ℚ) = ((row24.map fun e => prob0 e.dest).sum)) ∧ (prob1 8959 * (row24.length : ℚ) = ((row24.map fun e => prob1 e.dest).sum)) ∧ (prob2 8959 * (row24.length : ℚ) = ((row24.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average25 : (prob0 18687 * (row25.length : ℚ) = ((row25.map fun e => prob0 e.dest).sum)) ∧ (prob1 18687 * (row25.length : ℚ) = ((row25.map fun e => prob1 e.dest).sum)) ∧ (prob2 18687 * (row25.length : ℚ) = ((row25.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average26 : (prob0 2047 * (row26.length : ℚ) = ((row26.map fun e => prob0 e.dest).sum)) ∧ (prob1 2047 * (row26.length : ℚ) = ((row26.map fun e => prob1 e.dest).sum)) ∧ (prob2 2047 * (row26.length : ℚ) = ((row26.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average27 : (prob0 9215 * (row27.length : ℚ) = ((row27.map fun e => prob0 e.dest).sum)) ∧ (prob1 9215 * (row27.length : ℚ) = ((row27.map fun e => prob1 e.dest).sum)) ∧ (prob2 9215 * (row27.length : ℚ) = ((row27.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average28 : (prob0 33791 * (row28.length : ℚ) = ((row28.map fun e => prob0 e.dest).sum)) ∧ (prob1 33791 * (row28.length : ℚ) = ((row28.map fun e => prob1 e.dest).sum)) ∧ (prob2 33791 * (row28.length : ℚ) = ((row28.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average29 : (prob0 1057535 * (row29.length : ℚ) = ((row29.map fun e => prob0 e.dest).sum)) ∧ (prob1 1057535 * (row29.length : ℚ) = ((row29.map fun e => prob1 e.dest).sum)) ∧ (prob2 1057535 * (row29.length : ℚ) = ((row29.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem average30 : (prob0 51455 * (row30.length : ℚ) = ((row30.map fun e => prob0 e.dest).sum)) ∧ (prob1 51455 * (row30.length : ℚ) = ((row30.map fun e => prob1 e.dest).sum)) ∧ (prob2 51455 * (row30.length : ℚ) = ((row30.map fun e => prob2 e.dest).sum)) := by decide +kernel
theorem boundary0 : prob0 4095 = 1 ∧ prob0 34815 = 0 ∧ prob0 1057791 = 0 ∧ prob0 0 = (957 / 1292 : ℚ) := by decide +kernel
theorem boundary1 : prob1 4095 = 0 ∧ prob1 34815 = 1 ∧ prob1 1057791 = 0 ∧ prob1 0 = (2137 / 9044 : ℚ) := by decide +kernel
theorem boundary2 : prob2 4095 = 0 ∧ prob2 34815 = 0 ∧ prob2 1057791 = 1 ∧ prob2 0 = (52 / 2261 : ℚ) := by decide +kernel
end GolayFinite
