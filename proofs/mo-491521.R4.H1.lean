import OMAReductions.R_mo_491521_R4
import Mathlib

/-!
# The two-mark and middle-radius cases of the Hamming-ball volume inequality

Source: Hailin Wang (MathOverflow 491521). Catalog statement by @sarrazola.
Credit: @sarveshkapre. Earlier radius, run and transition reductions by @Rainbows4Blood.
We construct a weight-reflection injection on free coordinates in a path with
pins. Mixed assignments on two marks have equal distance to the two centers.
At the middle radius complementation pairs every word with exactly one accepted word.
-/

/-!
A de Bruijn–Tengbergen–Kruyswijk symmetric chain decomposition whose descending
steps erase a one next to a zero. The free coordinates are listed in reverse
order, so the preceding coordinate is the tail's head.
-/
namespace HammingPins

inductive Shape where
  | empty
  | long (s : Shape)
  | short (s : Shape)
deriving DecidableEq, Repr

def height : Shape → ℕ
  | .empty => 0
  | .long s => height s + 1
  | .short s => height s - 1

def baseRank : Shape → ℕ
  | .empty => 0
  | .long s => baseRank s
  | .short s => baseRank s + 1

def valid : Shape → Prop
  | .empty => True
  | .long s => valid s
  | .short s => valid s ∧ 0 < height s

def entry : Shape → ℕ → List Bool
  | .empty, _ => []
  | .long s, 0 => false :: entry s 0
  | .long s, j+1 => true :: entry s j
  | .short s, j => false :: entry s (j+1)

def locate : List Bool → Shape × ℕ
  | [] => (.empty, 0)
  | b :: w =>
    let (s,j) := locate w
    if b then (.long s, j+1)
    else if j = 0 then (.long s,0) else (.short s,j-1)

theorem locate_spec (w : List Bool) :
    valid (locate w).1 ∧ (locate w).2 ≤ height (locate w).1 ∧
    entry (locate w).1 (locate w).2 = w := by
  induction w with
  | nil => simp [locate,valid,height,entry]
  | cons b w ih =>
    obtain ⟨s,j,hs⟩ : ∃ s j, locate w = (s,j) := ⟨_,_,(Prod.eta _).symm⟩
    rw [hs] at ih
    obtain ⟨hv,hj,he⟩ := ih
    simp only at hv hj he
    cases b <;> cases j <;> simp_all [locate,valid,height,entry] <;> omega

theorem locate_entry {s : Shape} (hv : valid s) {j : ℕ} (hj : j ≤ height s) :
    locate (entry s j) = (s,j) := by
  induction s generalizing j with
  | empty =>
    have : j = 0 := by simpa [height] using hj
    simp [this,entry,locate]
  | long s ih =>
    cases j with
    | zero => simp [entry,locate,ih (by simpa [valid] using hv) (Nat.zero_le _)]
    | succ j =>
      have hj' : j ≤ height s := by simpa [height] using hj
      simp [entry,locate,ih (by simpa [valid] using hv) hj']
  | short s ih =>
    obtain ⟨hv',hk⟩ := hv
    have hj' : j+1 ≤ height s := by simp [height] at hj; omega
    simp [entry,locate,ih hv' hj']

theorem entry_stats {s : Shape} (hv : valid s) {j : ℕ} (hj : j ≤ height s) :
    (entry s j).length = 2 * baseRank s + height s ∧
    (entry s j).count true = baseRank s + j := by
  induction s generalizing j with
  | empty =>
    simp [height] at hj
    simp [entry,baseRank,height,hj]
  | long s ih =>
    have hv' : valid s := hv
    cases j with
    | zero =>
      obtain ⟨l,w⟩ := ih hv' (Nat.zero_le _)
      simp [entry,l,w,height,baseRank]; omega
    | succ j =>
      have hj' : j ≤ height s := by simpa [height] using hj
      obtain ⟨l,w⟩ := ih hv' hj'
      simp [entry,l,w,height,baseRank]; omega
  | short s ih =>
    obtain ⟨hv',hk⟩ := hv
    have hj' : j+1 ≤ height s := by simp [height] at hj; omega
    obtain ⟨l,w⟩ := ih hv' hj'
    simp [entry,l,w,height,baseRank]; omega

inductive Step : List Bool → List Bool → Prop where
  | flip (w : List Bool) (hp : w.head? ≠ some true) : Step (false::w) (true::w)
  | keep (b : Bool) {u v : List Bool} : Step u v → Step (b::u) (b::v)

theorem bottom_head (s : Shape) : (entry s 0).head? ≠ some true := by
  cases s <;> simp [entry]

theorem entry_step {s : Shape} (hv : valid s) {j : ℕ} (hj : j < height s) :
    Step (entry s j) (entry s (j+1)) := by
  induction s generalizing j with
  | empty => simp [height] at hj
  | long s ih =>
    cases j with
    | zero => exact Step.flip _ (bottom_head s)
    | succ j =>
      exact Step.keep true (ih hv (by simpa [height] using hj))
  | short s ih =>
    exact Step.keep false (ih hv.1 (by simp [height] at hj; omega))

def mirror (w : List Bool) : List Bool :=
  let (s,j) := locate w
  entry s (height s-j)

theorem mirror_spec (w : List Bool) :
    mirror (mirror w) = w ∧ (mirror w).length = w.length ∧
    (mirror w).count true + w.count true = w.length := by
  obtain ⟨s,j,hs⟩ : ∃ s j, locate w = (s,j) := ⟨_,_,(Prod.eta _).symm⟩
  obtain ⟨hv,hj,he⟩ := locate_spec w
  rw [hs] at hv hj he
  simp only at hv hj he
  have hm : mirror w = entry s (height s-j) := by simp [mirror,hs]
  have hloc := locate_entry hv (Nat.sub_le (height s) j)
  obtain ⟨l₁,w₁⟩ := entry_stats hv hj
  obtain ⟨l₂,w₂⟩ := entry_stats hv (Nat.sub_le (height s) j)
  rw [he] at l₁ w₁
  refine ⟨?_,by rw [hm,l₂,l₁],?_⟩
  · rw [hm]
    simp [mirror,hloc,show height s-(height s-j)=j by omega,he]
  · rw [hm,w₂,w₁,l₁]; omega

theorem mirror_cost (cost : List Bool → ℕ)
    (hcost : ∀ u v, Step u v → cost u ≤ cost v)
    (w : List Bool) (hw : w.length ≤ 2 * w.count true) :
    cost (mirror w) ≤ cost w := by
  obtain ⟨s,j,hs⟩ : ∃ s j, locate w = (s,j) := ⟨_,_,(Prod.eta _).symm⟩
  obtain ⟨hv,hj,he⟩ := locate_spec w
  rw [hs] at hv hj he
  simp only at hv hj he
  obtain ⟨l,v⟩ := entry_stats hv hj
  rw [he] at l v
  have low : height s-j ≤ j := by omega
  have mono : ∀ a b, a ≤ b → b ≤ height s → cost (entry s a) ≤ cost (entry s b) := by
    intro a b hab
    induction b,hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih =>
      intro hk
      exact le_trans (ih (by omega)) (hcost _ _ (entry_step hv (by omega : b < height s)))
  simpa [mirror,hs,he] using mono (height s-j) j low hj

end HammingPins

/-! An oriented path is read from its outer end toward a fixed zero. At a break
the current arm ends at its root zero and the next arm begins with a free end.
Any nonempty set of pins on a physical path can be represented by choosing one
pin as the common root and reading the two arms toward it. -/
namespace HammingPins

inductive Slot where
  | free
  | zero
  | armBreak
deriving DecidableEq

def bond : Option Bool → Bool → ℕ
  | none, _ => 0
  | some b, c => if b = c then 0 else 1

def energy : List Slot → List Bool → Option Bool → ℕ
  | [], _, prev => bond prev false
  | .zero :: s, w, prev => bond prev false + energy s w (some false)
  | .armBreak :: s, w, prev => bond prev false + energy s w none
  | .free :: s, w, prev =>
    let b := w.head?.getD false
    bond prev b + energy s w.tail (some b)

theorem incoming_zero (slots : List Slot) (w : List Bool) (h : w.head? ≠ some true) :
    energy slots w (some true) = energy slots w (some false) + 1 := by
  cases slots with
  | nil => rfl
  | cons tag s =>
    cases tag with
    | armBreak | zero => simp [energy,bond,Nat.add_comm]
    | free =>
      have hw : w.head?.getD false = false := by
        cases w with
        | nil => rfl
        | cons b t => cases b <;> simp_all
      simp [energy,hw,bond,Nat.add_comm]

theorem energy_step (slots : List Slot) {u v : List Bool} (h : Step u v)
    (prev : Option Bool) : energy slots u prev ≤ energy slots v prev := by
  induction slots generalizing u v prev with
  | nil => exact le_rfl
  | cons tag s ih =>
    cases tag with
    | armBreak => simpa [energy] using Nat.add_le_add_left (ih h none) (bond prev false)
    | zero => simpa [energy] using Nat.add_le_add_left (ih h (some false)) (bond prev false)
    | free =>
      cases h with
      | flip w hp =>
        simp only [energy,List.head?_cons,Option.getD_some,List.tail_cons]
        rw [incoming_zero s w hp]
        cases prev with
        | none => simp [bond]
        | some b => cases b <;> simp [bond] <;> omega
      | keep b h =>
        simpa [energy] using Nat.add_le_add_left (ih h (some b)) (bond prev b)

/-- Reflection from the heavy to the light rank on a path with arbitrary pins. -/
theorem pinned_injection (slots : List Slot) (m r k : ℕ) (hr : 2*r ≤ m) :
    ∃ f : {w : List Bool // w.length=m ∧ w.count true=m-r ∧ energy slots w none ≤ k} →
          {w : List Bool // w.length=m ∧ w.count true=r ∧ energy slots w none ≤ k},
      Function.Injective f := by
  let f (x : {w : List Bool // w.length=m ∧ w.count true=m-r ∧ energy slots w none ≤ k}) :
      {w : List Bool // w.length=m ∧ w.count true=r ∧ energy slots w none ≤ k} := ⟨mirror x.val, by
    obtain ⟨xl,xr,xk⟩ := x.property
    obtain ⟨_,ml,mr⟩ := mirror_spec x.val
    refine ⟨ml.trans xl, by omega, ?_⟩
    exact le_trans (mirror_cost (fun z => energy slots z none)
      (fun _ _ h => energy_step slots h none) x.val (by omega)) xk⟩
  refine ⟨f, ?_⟩
  intro x y h
  have he : mirror x.val = mirror y.val := congrArg Subtype.val h
  apply Subtype.ext
  simpa only [(mirror_spec x.val).1, (mirror_spec y.val).1] using congrArg mirror he

end HammingPins

namespace HammingPins

def invert (w : List Bool) := w.map Bool.not

theorem invert_invol (w : List Bool) : invert (invert w) = w := by
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simp_all [invert]
theorem invert_weight (w : List Bool) : (invert w).count true + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b t ih => cases b <;> simp [invert] at * <;> omega

abbrev Row (m : ℕ) := Bool × Bool × List.Vector Bool m

def weight {m} (x : Row m) : ℕ := x.2.2.val.count true

def marked {m} (x : Row m) : ℕ := x.1.toNat + x.2.1.toNat

def distance0 {m} (x : Row m) : ℕ := weight x + marked x
def distance2 {m} (x : Row m) : ℕ := weight x + (2-marked x)

def replaceMarks {m} (x : Row m) : Row m :=
  (false,false,⟨mirror (invert x.2.2.val), by
    rw [(mirror_spec _).2.1]; simp [invert]⟩)

theorem replace_weight {m} (x : Row m) : weight (replaceMarks x) = weight x := by
  have h₁ := (mirror_spec (invert x.2.2.val)).2.2
  have h₂ := invert_weight x.2.2.val
  have h₃ : (invert x.2.2.val).length = m := by simp [invert,x.2.2.property]
  rw [h₃] at h₁
  rw [x.2.2.property] at h₂
  change (mirror (invert x.2.2.val)).count true = x.2.2.val.count true
  omega

theorem exceptional_marks {m d} (x : Row m) (h : distance2 x ≤ d) (h' : d < distance0 x) :
    x.1 = true ∧ x.2.1 = true := by
  rcases x with ⟨a,b,w⟩
  cases a <;> cases b <;> simp_all [distance0,distance2,marked] <;> omega

/-- The free bits have any layout of pinned-zero path segments. Rows with mixed
marks are common to both balls and can obey an arbitrary acceptance predicate. -/
theorem two_marks_injection (slots : List Slot) (m k d : ℕ) (hd : 2*d ≤ m)
    (ok : Row m → Prop)
    (zeroRow : ∀ w, ok (false,false,w) ↔ energy slots w.val none ≤ k)
    (onesRow : ∀ w, ok (true,true,w) ↔ energy slots (invert w.val) none ≤ k) :
    ∃ f : {x : Row m // ok x ∧ distance2 x ≤ d} → {x : Row m // ok x ∧ distance0 x ≤ d},
      Function.Injective f := by
  let f (x : {x : Row m // ok x ∧ distance2 x ≤ d}) :
      {x : Row m // ok x ∧ distance0 x ≤ d} :=
    ⟨if distance0 x.val ≤ d then x.val else replaceMarks x.val,by
      split
      · exact ⟨x.property.1,by assumption⟩
      · rename_i h
        obtain hx := x.property
        obtain ⟨ha,hb⟩ := exceptional_marks x.val hx.2 (by omega)
        have hw : weight x.val ≤ d := le_trans (Nat.le_add_right _ _) hx.2
        have hm := invert_weight x.val.2.2.val
        have hl := x.val.2.2.property
        have hil : (invert x.val.2.2.val).length = m := by simp [invert]
        have cost := mirror_cost (fun z => energy slots z none) (fun _ _ h => energy_step slots h none)
                                 (invert x.val.2.2.val) (by unfold weight at hw; omega)
        constructor
        · apply (zeroRow _).2
          apply le_trans cost
          apply (onesRow _).1
          have idp : x.val = (true,true,x.val.2.2) := Prod.ext ha (Prod.ext hb rfl)
          rw [←idp]; exact hx.1
        · change weight (replaceMarks x.val) + 0 ≤ d
          rw [replace_weight]; exact hw⟩
  refine ⟨f,?_⟩
  intro x y h
  have v := congrArg Subtype.val h
  change (if distance0 x.val ≤ d then x.val else replaceMarks x.val) =
         (if distance0 y.val ≤ d then y.val else replaceMarks y.val) at v
  apply Subtype.ext
  split at v <;> split at v
  · exact v
  · rename_i hx hy
    have he := exceptional_marks y.val y.property.2 (by omega)
    have hd₂ := x.property.2
    rw [v] at hd₂
    simp only [distance2, replace_weight, show marked (replaceMarks y.val) = 0 from rfl] at hd₂
    simp [distance0,marked,he.1,he.2] at hy
    omega
  · rename_i hx hy
    have he := exceptional_marks x.val x.property.2 (by omega)
    have hd₂ := y.property.2
    rw [← v] at hd₂
    simp only [distance2,replace_weight,show marked (replaceMarks x.val) = 0 from rfl] at hd₂
    simp [distance0,marked,he.1,he.2] at hx
    omega
  · rename_i hx hy
    obtain ⟨xa,xb⟩ := exceptional_marks x.val x.property.2 (by omega)
    obtain ⟨ya,yb⟩ := exceptional_marks y.val y.property.2 (by omega)
    have he : mirror (invert x.val.2.2.val) = mirror (invert y.val.2.2.val) :=
      congrArg (fun t : Row m => t.2.2.val) v
    have hi : invert x.val.2.2.val = invert y.val.2.2.val := by
      simpa only [(mirror_spec _).1] using congrArg mirror he
    have hw : x.val.2.2.val = y.val.2.2.val := by simpa only [invert_invol] using congrArg invert hi
    exact Prod.ext (xa.trans ya.symm) (Prod.ext (xb.trans yb.symm) (Subtype.ext hw))

end HammingPins

namespace HammingPins

def edge : Option Bool → Option Bool → ℕ
  | some b, some c => if b = c then 0 else 1
  | _, _ => 0

theorem edge_bond (p : Option Bool) (b : Bool) : edge p (some b) = bond p b := by cases p <;> rfl
theorem edge_comm (p q : Option Bool) : edge p q = edge q p := by
  cases p <;> cases q <;> simp [edge,eq_comm]

def walk (p : Option Bool) : List Bool → Option Bool → ℕ
  | [], q => edge p q
  | b::w, q => edge p (some b) + walk (some b) w q

theorem walk_split (p q : Option Bool) (u v : List Bool) (b : Bool) :
    walk p (u ++ b::v) q = walk p u (some b) + walk (some b) v q := by
  induction u generalizing p with
  | nil => rfl
  | cons t l ih => simp [walk,ih,Nat.add_assoc]

theorem walk_reverse (p q : Option Bool) (w : List Bool) :
    walk p w.reverse q = walk q w p := by
  induction w generalizing p q with
  | nil => exact edge_comm p q
  | cons b w ih =>
    rw [List.reverse_cons,walk_split,ih]
    simp [walk,edge_comm (some b) q,Nat.add_comm]

def flipEnd (t : Option Bool) := t.map Bool.not

theorem walk_invert (p q : Option Bool) (w : List Bool) :
    walk (flipEnd p) (invert w) (flipEnd q) = walk p w q := by
  have eqe : ∀ a b, edge (flipEnd a) (flipEnd b) = edge a b := by
    intro a b
    cases a with
    | none => rfl
    | some a => cases b with
      | none => rfl
      | some b => cases a <;> cases b <;> rfl
  induction w generalizing p with
  | nil => exact eqe _ _
  | cons b w ih =>
    exact congrArg₂ (·+·) (eqe p (some b)) (ih (some b))

def freeSlots (t : ℕ) := List.replicate t Slot.free

theorem energy_first (p : Option Bool) (u v : List Bool) (s : List Slot) :
    energy (freeSlots u.length ++ .armBreak::s) (u++v) p =
      walk p u (some false) + energy s v none := by
  induction u generalizing p with
  | nil => simp [energy,freeSlots,walk,edge_bond]
  | cons b u ih => simp [freeSlots,List.replicate_succ,energy,walk,edge_bond,← ih,Nat.add_assoc]

theorem energy_pin (p : Option Bool) (u v : List Bool) (s : List Slot) :
    energy (freeSlots u.length ++ .zero::s) (u++v) p =
      walk p u (some false) + energy s v (some false) := by
  induction u generalizing p with
  | nil => simp [energy,freeSlots,walk,edge_bond]
  | cons b u ih => simp [freeSlots,List.replicate_succ,energy,walk,edge_bond,← ih,Nat.add_assoc]

theorem energy_last (p : Option Bool) (u : List Bool) :
    energy (freeSlots u.length) u p = walk p u (some false) := by
  induction u generalizing p with
  | nil => simp [freeSlots,energy,walk,edge_bond]
  | cons b u ih => simp [freeSlots,List.replicate_succ,energy,walk,edge_bond,← ih]

def layout (a b c : ℕ) :=
  freeSlots a ++ .armBreak :: (freeSlots c ++ .zero :: freeSlots b)

def pack (l middle r : List Bool) := l ++ (r.reverse ++ middle.reverse)

theorem energy_physical (l middle r : List Bool) :
    energy (layout l.length middle.length r.length) (pack l middle r) none =
    walk none (l ++ false :: (middle ++ false :: r)) none := by
  unfold layout pack
  rw [energy_first,← (List.length_reverse (as:=r)),energy_pin,← (List.length_reverse (as:=middle)),energy_last,
    walk_reverse,walk_reverse,walk_split,walk_split]
  omega

def physical {m : ℕ} (a c : ℕ) (x : Row m) : List Bool :=
  x.2.2.val.take a ++ x.1 :: ((((x.2.2.val.drop a).drop c).reverse) ++
      x.2.1 :: ((x.2.2.val.drop a).take c).reverse)

theorem energy_row {a b c : ℕ} (w : List.Vector Bool (a+c+b)) :
    energy (layout a b c) w.val none = walk none (physical a c (false,false,w)) none := by
  let l := w.val.take a
  let r := ((w.val.drop a).take c).reverse
  let m := ((w.val.drop a).drop c).reverse
  have hl : l.length = a := by simp [l,w.property]; omega
  have hr : r.length = c := by simp [r,w.property]; omega
  have hm : m.length = b := by simp [m,w.property]
  have hpk : pack l m r = w.val := by simp [pack,l,m,r]
  have h := energy_physical l m r
  rw [hl,hm,hr,hpk] at h
  exact h

theorem energy_row_one {a b c : ℕ} (w : List.Vector Bool (a+c+b)) :
    energy (layout a b c) (invert w.val) none = walk none (physical a c (true,true,w)) none := by
  let w' : List.Vector Bool (a+c+b) := ⟨invert w.val, by simp [invert]⟩
  have h := energy_row (a:=a) (b:=b) (c:=c) w'
  have eqw : physical a c (false,false,w') = invert (physical a c (true,true,w)) := by
    simp [physical,w',invert,List.map_take,List.map_drop,List.map_reverse]
  rw [eqw] at h
  exact h.trans (walk_invert none none _)

theorem physical_volume_le (a b c d k : ℕ) (hd : 2*d ≤ a+c+b) :
    Nat.card {x : Row (a+c+b) // walk none (physical a c x) none ≤ k ∧ distance2 x ≤ d} ≤
    Nat.card {x : Row (a+c+b) // walk none (physical a c x) none ≤ k ∧ distance0 x ≤ d} := by
  obtain ⟨f,hf⟩ := two_marks_injection (layout a b c) (a+c+b) k d hd
    (fun x => walk none (physical a c x) none ≤ k)
    (fun w => by rw [energy_row]) (fun w => by rw [energy_row_one])
  exact Nat.card_le_card_of_injective f hf

end HammingPins

namespace HammingPins
open OMA.S_mo_491521

def bit (x : Fin 2) : Bool := decide (x=0)

theorem bit_inj : Function.Injective bit := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

def bits {n : ℕ} (x : Fin n → Fin 2) := List.ofFn (fun i => bit (x i))

def bitsEquiv (n : ℕ) : (Fin n → Fin 2) ≃ List.Vector Bool n where
  toFun x := ⟨bits x,by simp [bits]⟩
  invFun w i := if w.get i then 0 else 1
  left_inv x := by
    funext i
    change (if (List.ofFn (fun i => bit (x i)))[i.val]'(by simp) then (0 : Fin 2) else 1) = _
    simp only [List.getElem_ofFn]
    change (if bit (x i) then 0 else 1) = x i
    generalize x i = t; fin_cases t <;> decide
  right_inv w := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [bits]
    · intro i hi hi'
      simp only [bits,List.getElem_ofFn]
      change bit (if w.val[i] then 0 else 1) = w.val[i]
      cases w.val[i] <;> rfl

def nextEdge {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) : Prop :=
  ∃ j : Fin n, j.val=i.val+1 ∧ x i ≠ x j

theorem next_succ {n : ℕ} (x : Fin (n+1) → Fin 2) (i : Fin n) :
    nextEdge x i.succ ↔ nextEdge (fun j => x j.succ) i := by
  constructor
  · rintro ⟨j,hj,hne⟩
    cases j using Fin.cases with
    | zero => simp at hj
    | succ j => exact ⟨j,by simpa using hj,hne⟩
  · rintro ⟨j,hj,hne⟩
    exact ⟨j.succ,by simp [hj],hne⟩

theorem jumps_drop {n : ℕ} (x : Fin (n+2) → Fin 2) :
    jumps x = (if x 0 = x 1 then 0 else 1) + jumps (fun j => x j.succ) := by
  classical
  have eq0 : nextEdge x 0 ↔ x 0 ≠ x 1 := by
    constructor
    · rintro ⟨j,hj,hn⟩
      have hj' : j = 1 := Fin.ext (by simpa using hj)
      simpa [hj'] using hn
    · exact fun h => ⟨1,by simp,h⟩
  have form {t : ℕ} (z : Fin t → Fin 2) :
      jumps z = ∑ i, if nextEdge z i then 1 else 0 := by
    unfold jumps
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [form,Fin.sum_univ_succ,form]
  simp only [next_succ,eq0]
  by_cases h : x 0 = x 1 <;> simp [h]

theorem walk_first (a b : Bool) (w : List Bool) :
    walk none (a::b::w) none =
    edge (some a) (some b) + walk none (b::w) none := by simp [walk,edge]

theorem word_jumps {n : ℕ} (x : Fin n → Fin 2) :
    jumps x = walk none (bits x) none := by
  induction n using Nat.twoStepInduction with
  | zero => simp [jumps,bits,walk,edge]
  | one =>
    simp [jumps,bits,List.ofFn_succ,walk,edge]
  | more n _ ih =>
    rw [jumps_drop,ih]
    have hbits : bits x = bit (x 0) :: bit (x 1) :: bits (fun i : Fin n => x i.succ.succ) := by
      rw [bits,List.ofFn_succ,List.ofFn_succ]; rfl
    rw [hbits,walk_first]
    have ht : bits (fun i : Fin (n+1) => x i.succ) =
        bit (x 1) :: bits (fun i : Fin n => x i.succ.succ) := by rw [bits,List.ofFn_succ]; rfl
    rw [ht]
    simp [edge,bit_inj.eq_iff]

def distList : List Bool → List Bool → ℕ
  | a::u,b::v => (if a=b then 0 else 1) + distList u v
  | _,_ => 0

theorem word_distance {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist x y = distList (bits x) (bits y) := by
  classical
  induction n with
  | zero => simp [hammingDist,distList,bits]
  | succ n ih =>
    have s (v : Fin (n+1) → Fin 2) : bits v = bit (v 0) :: bits (fun i => v i.succ) := by
      rw [bits,List.ofFn_succ]; rfl
    rw [s,s]
    have ht := ih (fun i => x i.succ) (fun i => y i.succ)
    simp only [hammingDist,Finset.card_filter] at ht ⊢
    rw [Fin.sum_univ_succ,ht]
    simp only [distList,bit_inj.eq_iff]
    split_ifs <;> simp_all

end HammingPins

namespace HammingPins
open OMA.S_mo_491521

theorem breakAt (u : List Bool) (a : ℕ) (ha : a < u.length) :
    ∃ l e v, l.length=a ∧ l++e::v=u := by
  cases h : u.drop a with
  | nil =>
    have := congrArg List.length h
    simp at this; omega
  | cons e v =>
    refine ⟨u.take a,e,v,by simp [Nat.le_of_lt ha],?_⟩
    rw [← h,List.take_append_drop]

def unphysical (a b : ℕ) (v : List Bool) : Bool × Bool × List Bool :=
  let after := v.drop a
  let last := after.tail.drop b
  (after.head?.getD false,last.head?.getD false,pack (v.take a) (after.tail.take b) last.tail)

theorem unpack_word (l mid r : List Bool) (e f : Bool) :
    unphysical l.length mid.length (l++e::(mid++f::r)) = (e,f,pack l mid r) := by
  simp [unphysical]

theorem physical_pack (l mid r : List Bool) (e f : Bool) {m : ℕ} (h : (pack l mid r).length=m) :
    physical l.length r.length ((e,f,⟨pack l mid r,h⟩) : Row m) = l++e::(mid++f::r) := by
  have hd : List.drop r.length (r.reverse ++ mid.reverse) = mid.reverse := by
    simpa only [List.length_reverse] using List.drop_left (l₁:=r.reverse) (l₂:=mid.reverse)
  have ht : List.take r.length (r.reverse ++ mid.reverse) = r.reverse := by
    simpa only [List.length_reverse] using List.take_left (l₁:=r.reverse) (l₂:=mid.reverse)
  simp only [physical,pack,List.take_left,List.drop_left,hd,ht,List.reverse_reverse]

theorem physical_parts {a b c : ℕ} (x : Row (a+c+b)) :
    ∃ l mid r : List Bool, l.length=a ∧ mid.length=b ∧ r.length=c ∧
      pack l mid r=x.2.2.val ∧ physical a c x = l++x.1::(mid++x.2.1::r) := by
  let w := x.2.2.val
  let l := w.take a
  let r := ((w.drop a).take c).reverse
  let mid := ((w.drop a).drop c).reverse
  refine ⟨l,mid,r,?_,?_,?_,?_,rfl⟩
  · simp [l,w,x.2.2.property]; omega
  · simp [mid,w,x.2.2.property]
  · simp [r,w,x.2.2.property]; omega
  · simp [pack,l,r,mid,w]

def placed (a b c : ℕ) (x : Row (a+c+b)) : List.Vector Bool (a+b+c+2) :=
  ⟨physical a c x,by
    obtain ⟨l,mid,r,hl,hm,hr,_,hp⟩ := physical_parts x
    rw [hp]; simp [hl,hm,hr]; omega⟩

theorem placed_bij (a b c : ℕ) : Function.Bijective (placed a b c) := by
  constructor
  · intro x y h
    have v := congrArg (fun t : List.Vector Bool (a+b+c+2) => unphysical a b t.val) h
    obtain ⟨l,mid,r,hl,hm,_,hpk,hp⟩ := physical_parts x
    obtain ⟨l',mid',r',hl',hm',_,hpk',hp'⟩ := physical_parts y
    change unphysical a b (physical a c x) = unphysical a b (physical a c y) at v
    rw [hp,hp'] at v
    have e₁ := unpack_word l mid r x.1 x.2.1
    have e₂ := unpack_word l' mid' r' y.1 y.2.1
    rw [hl,hm,hpk] at e₁; rw [hl',hm',hpk'] at e₂
    rw [e₁,e₂] at v
    obtain ⟨he,hf,hw⟩ := Prod.mk.inj v |>.imp_right Prod.mk.inj
    exact Prod.ext he (Prod.ext hf (Subtype.ext hw))
  · intro w
    obtain ⟨l,e,v,hl,hs⟩ := breakAt w.val a (by rw [w.property]; omega)
    have hv := congrArg List.length hs
    simp [hl,w.property] at hv
    obtain ⟨mid,f,r,hm,ht⟩ := breakAt v b (by omega)
    have hr := congrArg List.length ht
    simp [hm] at hr
    have hlr : r.length=c := by omega
    have hlen : (pack l mid r).length = a+c+b := by simp [pack,hl,hm,hlr,Nat.add_assoc]
    refine ⟨(e,f,⟨pack l mid r,hlen⟩),Subtype.ext ?_⟩
    change physical a c _ = w.val
    have hp := physical_pack l mid r e f hlen
    rw [hl,hlr] at hp; rw [hp,ht,hs]

def pattern (a b c : ℕ) (p : Bool) : List Bool :=
  List.replicate a false ++ p :: (List.replicate b false ++ p :: List.replicate c false)

theorem dist_boundary (l v t : List Bool) (e f : Bool) :
    distList (l++e::v) (List.replicate l.length false ++ f::t) =
      l.count true + (if e=f then 0 else 1) + distList v t := by
  induction l with
  | nil => simp [distList]
  | cons b l ih =>
    cases b <;> simp [List.replicate_succ,distList,ih] <;> omega

theorem dist_suffix (r : List Bool) : distList r (List.replicate r.length false) = r.count true := by
  induction r with
  | nil => rfl
  | cons e r ih => cases e <;> simp [distList,List.replicate_succ,ih] <;> omega

theorem dist_placed {a b c : ℕ} (x : Row (a+c+b)) (p : Bool) :
    distList (physical a c x) (pattern a b c p) =
       if p then distance2 x else distance0 x := by
  obtain ⟨l,mid,r,hl,hm,hr,hpk,hp⟩ := physical_parts x
  have hw : weight x = l.count true + r.count true + mid.count true := by
    unfold weight; rw [←hpk]; simp [pack,Nat.add_assoc]
  rw [hp]; unfold pattern
  rw [←congrArg (fun n => List.replicate n false) hl,
      ←congrArg (fun n => List.replicate n false) hm,
      ←congrArg (fun n => List.replicate n false) hr,dist_boundary,dist_boundary,dist_suffix]
  cases ha : x.1 <;> cases hb : x.2.1 <;> cases p <;>
    simp [distance0,distance2,marked,hw,ha,hb] <;> omega

theorem volume_equiv {a b c k d : ℕ} (p : Bool) (y : Fin (a+b+c+2) → Fin 2)
    (hy : bits y = pattern a b c p) :
    volume (a+b+c+2) k d y =
    Nat.card {x : Row (a+c+b) // walk none (physical a c x) none ≤ k ∧
       (if p then distance2 x else distance0 x) ≤ d} := by
  classical
  let e := (Equiv.ofBijective (placed a b c) (placed_bij a b c)).trans (bitsEquiv _).symm
  have hbits (x : Row (a+c+b)) : bits (e x) = physical a c x :=
    congrArg Subtype.val ((bitsEquiv _).apply_symm_apply (placed a b c x))
  have heq (x : Row (a+c+b)) : (walk none (physical a c x) none ≤ k ∧
     (if p then distance2 x else distance0 x) ≤ d) ↔
     (jumps (e x) ≤ k ∧ hammingDist (e x) y ≤ d) := by
    rw [word_jumps,word_distance,hbits,hy,dist_placed]
  have hc := Nat.card_congr (e.subtypeEquiv (p:=fun x => walk none (physical a c x) none ≤ k ∧ (if p then distance2 x else distance0 x) ≤ d) (q:=fun x => jumps x ≤ k ∧ hammingDist x y ≤ d) heq)
  rw [hc]
  unfold volume
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem catalog_two_marks (a b c k d : ℕ) (y : Fin (a+b+c+2) → Fin 2)
    (hy : bits y = pattern a b c true) (hd : 2*d ≤ a+c+b) :
    volume (a+b+c+2) k d y ≤ volume (a+b+c+2) k d (fun _ => 1) := by
  have hc : bits (n:=a+b+c+2) (fun _ => 1) = pattern a b c false := by
    have hb : bits (n:=a+b+c+2) (fun _ => 1) = List.replicate (a+b+c+2) false := by
      simp [bits,bit,List.ofFn_const,List.replicate_succ]
    rw [hb,eq_comm,List.eq_replicate_iff]
    constructor
    · simp [pattern]; omega
    · intro z hz; simp [pattern] at hz; tauto
  rw [volume_equiv true y hy,volume_equiv false _ hc]
  exact physical_volume_le a b c d k hd

end HammingPins

namespace HammingPins
open OMA.S_mo_491521

def opp {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) : Fin 2 := (x i).rev

theorem opp_opp {n : ℕ} (x : Fin n → Fin 2) : opp (opp x) = x := by
  funext i; simp [opp]

theorem bits_opp {n : ℕ} (x : Fin n → Fin 2) : bits (opp x) = invert (bits x) := by
  simp only [bits,invert,List.map_ofFn]
  apply congrArg List.ofFn; funext i
  change bit (x i).rev = !(bit (x i))
  generalize x i = a; fin_cases a <;> decide

theorem jumps_opp {n : ℕ} (x : Fin n → Fin 2) : jumps (opp x) = jumps x := by
  rw [word_jumps,word_jumps,bits_opp]
  exact walk_invert none none _

theorem dist_opp {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist (opp x) y + hammingDist x y = n := by
  simp only [hammingDist,Finset.card_filter,←Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      change (if (x i).rev ≠ y i then 1 else 0) + (if x i ≠ y i then 1 else 0) = 1
      generalize x i = a; generalize y i = b
      fin_cases a <;> fin_cases b <;> decide
    _ = _ := by simp

theorem middle_le {n d : ℕ} (h : n=2*d+1) (k : ℕ) (y z : Fin n → Fin 2) :
    volume n k d y ≤ volume n k d z := by
  classical
  let f (x : Fin n → Fin 2) := if hammingDist x z ≤ d then x else opp x
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    unfold f; split
    · exact ⟨hx.1,by assumption⟩
    · rw [jumps_opp]; exact ⟨hx.1,by have := dist_opp x z; omega⟩
  · intro x hx u hu eqf
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hx hu
    unfold f at eqf; split at eqf <;> split at eqf
    · exact eqf
    · have e := congrArg (fun t => hammingDist t y) eqf
      have := dist_opp u y; omega
    · have e := congrArg (fun t => hammingDist t y) eqf
      have := dist_opp x y; omega
    · simpa only [opp_opp] using congrArg opp eqf

theorem two_marks_all_radii (a b c k d : ℕ) (y : Fin (a+b+c+2) → Fin 2)
    (hy : bits y = pattern a b c true) (hd : 2*d < a+b+c+2) :
    volume (a+b+c+2) k d y ≤ volume (a+b+c+2) k d (fun _ => 1) := by
  by_cases h : 2*d ≤ a+c+b
  · exact catalog_two_marks a b c k d y hy h
  · exact middle_le (by omega) k y _

end HammingPins

namespace HammingPins
open OMA.S_mo_491521

theorem zeros_of_weight_zero (w : List Bool) (h : w.count true = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]; exact ih (by simpa using h)
    | true => simp at h

theorem one_mark_shape (w : List Bool) (h : w.count true = 1) :
    ∃ a b : ℕ, w = List.replicate a false ++ true :: List.replicate b false := by
  induction w with
  | nil => simp at h
  | cons v w ih =>
    cases v with
    | false =>
      obtain ⟨a,b,e⟩ := ih (by simpa using h)
      exact ⟨a+1,b,by simp [List.replicate_succ,e]⟩
    | true =>
      exact ⟨0,w.length,by simpa using zeros_of_weight_zero w (by simpa using h)⟩

theorem two_mark_shape (w : List Bool) (h : w.count true = 2) :
    ∃ a b c, w = pattern a b c true := by
  induction w with
  | nil => simp at h
  | cons v w ih =>
    cases v with
    | false =>
      obtain ⟨a,b,c,e⟩ := ih (by simpa using h)
      exact ⟨a+1,b,c,by simp [e,pattern,List.replicate_succ]⟩
    | true =>
      obtain ⟨b,c,e⟩ := one_mark_shape w (by simpa using h)
      exact ⟨0,b,c,by simp [pattern,e]⟩

theorem weight_catalog {n : ℕ} (y : Fin n → Fin 2) :
    hammingDist y (fun _ => 1) = (bits y).count true := by
  rw [word_distance]
  have hb : bits (n:=n) (fun _ => 1) = List.replicate n false := by
    simp [bits,bit,List.ofFn_const]
  have hl : (bits y).length = n := by simp [bits]
  rw [hb]
  simpa only [hl] using dist_suffix (bits y)

end HammingPins

theorem OMA.solution : OMA.R_mo_491521_R4.H1 := by
  intro n k d y hd hc
  rcases hc with h|h
  · exact HammingPins.middle_le h k y _
  rw [HammingPins.weight_catalog] at h
  obtain ⟨a,b,c,hy⟩ := HammingPins.two_mark_shape _ h
  have hl := congrArg List.length hy
  simp [HammingPins.bits,HammingPins.pattern] at hl
  have hn : n=a+b+c+2 := by omega
  clear hl
  subst n
  exact HammingPins.two_marks_all_radii a b c k d y hy hd
