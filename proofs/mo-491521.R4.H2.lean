import OMAReductions.R_mo_491521_R4
import Mathlib

/-!
# Homogeneous marked coordinates in bounded-variation Hamming balls

Source: Hailin Wang, MathOverflow 491521. Original Lean statement by @sarrazola.
Credit: @sarveshkapre. Antecedents include the classical Boolean symmetric-chain
decomposition and the reductions by @Rainbows4Blood (#159606, #165898, #181231).

For every mask and proper radius, inject the words accepted exclusively at
the marked center and uniform on its marks into the corresponding exclusive
words at the constant center. Complement each loss. If its free weight now
exceeds the radius, reflect the free bits down their Boolean symmetric chain.
The output free weight determines which of these two cases occurred. A downward
step erases a one adjacent to a zero on the oriented path, so this operation
never increases the number of adjacent changes.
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

end HammingPins

namespace HammingPins

def fill : List Bool → Bool → List Bool → List Bool
  | [], _, _ => []
  | true::t, b, w => b :: fill t b w
  | false::t, b, w => w.head?.getD false :: fill t b w.tail

def pick : List Bool → List Bool → List Bool
  | [], _ => []
  | true::t, w => pick t w.tail
  | false::t, w => w.head?.getD false :: pick t w.tail

def tagged (t : List Bool) := t.map (fun b => if b then Slot.zero else Slot.free)
def fits : List Bool → Bool → List Bool → Prop
  | [], _, w => w=[]
  | _::_, _, [] => False
  | h::hs, b, x::xs => (h=true → x=b) ∧ fits hs b xs

theorem count_bits (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

theorem fill_length (t : List Bool) (b : Bool) (w : List Bool) :
    (fill t b w).length = t.length := by
  induction t generalizing w with
  | nil => rfl
  | cons s t ih => cases s <;> simp [fill,ih]

theorem fill_fits (t : List Bool) (b : Bool) (w : List Bool) :
    fits t b (fill t b w) := by
  induction t generalizing w with
  | nil => rfl
  | cons s t ih => cases s <;> simp [fits,fill,ih]

theorem fill_pick {t x : List Bool} {b} (h : fits t b x) : fill t b (pick t x) = x := by
  induction t generalizing x with
  | nil => exact h.symm
  | cons a t ih =>
    cases x with
    | nil => contradiction
    | cons v x =>
      obtain ⟨hv,hx⟩ := h
      cases a <;> simp_all [fill,pick]

theorem pick_length (t x : List Bool) : (pick t x).length = t.count false := by
  induction t generalizing x with
  | nil => rfl
  | cons a t ih => cases a <;> simp [pick,ih]

theorem pick_fill (t : List Bool) (b : Bool) {w : List Bool} (h : w.length=t.count false) :
    pick t (fill t b w) = w := by
  induction t generalizing w with
  | nil =>
    have hw : w=[] := by simpa using h
    cases hw; rfl
  | cons s t ih =>
    cases s with
    | true => simp [fill,pick,ih (by simpa using h)]
    | false =>
      cases w with
      | nil => simp at h
      | cons v w => simp [fill,pick,ih (by simpa using h)]

theorem fill_invert (t : List Bool) (b : Bool) {w : List Bool} (h : w.length=t.count false) :
    fill t (!b) (invert w) = invert (fill t b w) := by
  induction t generalizing w with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | true =>
      exact congrArg (List.cons (!b)) (ih (by simpa using h))
    | false =>
      cases w with
      | nil => simp at h
      | cons v w => exact congrArg (List.cons (!v)) (ih (by simpa using h))

theorem fill_dist (t : List Bool) {w : List Bool} (h : w.length=t.count false) (b c : Bool) :
    distList (fill t b w) (t.map fun s => s && c) =
      w.count true + (if b=c then 0 else t.count true) := by
  induction t generalizing w with
  | nil =>
    have : w = [] := by simpa using h
    simp [this,fill,distList]
  | cons s t ih =>
    cases s with
    | true =>
      have eq := ih (by simpa using h)
      cases b <;> cases c <;> simp [fill,distList] at eq ⊢ <;> omega
    | false =>
      cases w with
      | nil => simp at h
      | cons v w =>
        have eq := ih (w:=w) (by simpa using h)
        cases v <;> simp [fill,distList] at eq ⊢ <;> omega

theorem boundary_layout (t : List Bool) (p : Option Bool) {w : List Bool} (h : w.length=t.count false)
    (s : List Slot) (v : List Bool) :
    energy (tagged t ++ .armBreak::s) (w++v) p =
      walk p (fill t false w) (some false) + energy s v none := by
  induction t generalizing w p with
  | nil =>
    have : w=[] := by simpa using h
    simp [this,tagged,walk,fill,energy,edge_bond]
  | cons a t ih =>
    cases a with
    | true => simp [tagged,energy,walk,fill,edge_bond,Nat.add_assoc,←ih (some false) (by simpa using h)]
    | false =>
      cases w with
      | nil => simp at h
      | cons v w =>
        simp [tagged,energy,walk,fill,edge_bond,Nat.add_assoc,←ih (some v) (w:=w) (by simpa using h)]

theorem tail_layout (t : List Bool) (p : Option Bool) {w : List Bool} (h : w.length=t.count false) :
    energy (tagged t) w p = walk p (fill t false w) (some false) := by
  induction t generalizing w p with
  | nil => simp [tagged,walk,fill,energy,edge_bond]
  | cons a t ih =>
    cases a with
    | true => simp [tagged,energy,walk,fill,edge_bond,←ih (some false) (by simpa using h)]
    | false =>
      cases w with
      | nil => simp at h
      | cons v w =>
        simp [tagged,energy,walk,fill,edge_bond,←ih (some v) (w:=w) (by simpa using h)]

end HammingPins

namespace HammingPins

/-- Among words on a pinned path, inject the reflected interval of free weights
into the original interval without spending any additional transitions. -/
theorem homogeneous_layers (slots : List Slot) (m h k d : ℕ) (hd : 2*d < m+h) :
    ∃ f : {w : List Bool // w.length=m ∧ energy slots w none ≤ k ∧
          m-w.count true ≤ d ∧ d < m-w.count true+h} →
          {w : List Bool // w.length=m ∧ energy slots w none ≤ k ∧
          w.count true ≤ d ∧ d < w.count true+h}, Function.Injective f := by
  let shift (w : List Bool) := if d < w.count true then mirror w else w
  have works (w : List Bool) (hw : w.length=m) (hk : energy slots w none ≤ k)
      (hr : m-w.count true ≤ d) (hb : d < m-w.count true+h) :
      (shift w).length=m ∧ energy slots (shift w) none ≤ k ∧
      (shift w).count true ≤ d ∧ d < (shift w).count true+h := by
    have hs := mirror_spec w
    unfold shift
    split
    · have step := mirror_cost (fun t => energy slots t none) (fun _ _ st => energy_step slots st none) w (by omega)
      exact ⟨hs.2.1.trans hw,step.trans hk,by omega,by omega⟩
    · exact ⟨hw,hk,by omega,by omega⟩
  let f (s : {w : List Bool // w.length=m ∧ energy slots w none ≤ k ∧
      m-w.count true ≤ d ∧ d < m-w.count true+h}) :
      {w : List Bool // w.length=m ∧ energy slots w none ≤ k ∧ w.count true ≤ d ∧ d < w.count true+h} :=
    ⟨shift s.val,works _ s.property.1 s.property.2.1 s.property.2.2.1 s.property.2.2.2⟩
  refine ⟨f,?_⟩
  intro x y e
  have v : shift x.val = shift y.val := congrArg Subtype.val e
  apply Subtype.ext
  have hx := x.property
  have hy := y.property
  have sx := mirror_spec x.val
  have sy := mirror_spec y.val
  unfold shift at v
  split at v <;> split at v
  · simpa only [sx.1,sy.1] using congrArg mirror v
  · have eq := congrArg (List.count true) v
    omega
  · have eq := congrArg (List.count true) v
    omega
  · exact v

/-- A marked word is traversed from each free end toward the specified middle pin. -/
def expand (L R : List Bool) (b : Bool) (w : List Bool) : List Bool :=
  fill L b (w.take (L.count false)) ++ b :: (fill R b (w.drop (L.count false))).reverse

theorem expand_length (L R : List Bool) (b : Bool) (w : List Bool) :
    (expand L R b w).length=L.length+1+R.length := by
  simp [expand,fill_length]; omega

theorem expand_energy (L R : List Bool) {w : List Bool}
    (hw : w.length=L.count false+R.count false) :
    walk none (expand L R false w) none = energy (tagged L ++ .armBreak::tagged R) w none := by
  let u := w.take (L.count false)
  let v := w.drop (L.count false)
  have hu : u.length=L.count false := by simp [u,hw]
  have hv : v.length=R.count false := by simp [v,hw]
  have splitword : u++v=w := List.take_append_drop ..
  have he := boundary_layout L none hu (tagged R) v
  rw [splitword,tail_layout R none hv] at he
  unfold expand
  rw [walk_split,walk_reverse]
  exact he.symm

theorem expand_invert (L R : List Bool) (b : Bool) {w : List Bool}
    (hw : w.length=L.count false+R.count false) :
    expand L R (!b) (invert w) = invert (expand L R b w) := by
  have hu : (w.take (L.count false)).length=L.count false := by simp [hw]
  have hv : (w.drop (L.count false)).length=R.count false := by simp [hw]
  unfold expand
  simp only [invert,←List.map_take,←List.map_drop,List.map_append,List.map_cons,List.map_reverse]
  change fill L (!b) (invert _) ++ (!b) :: (fill R (!b) (invert _)).reverse =
    invert (fill L b _) ++ (!b) :: (invert (fill R b _)).reverse
  rw [fill_invert L b hu,fill_invert R b hv]

theorem dist_append (x u y v : List Bool) (h : x.length=y.length) :
    distList (x++u) (y++v) = distList x y + distList u v := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [distList]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y => simp [distList,ih y (by simpa using h),Nat.add_assoc]

theorem dist_reverse (x y : List Bool) (h : x.length=y.length) :
    distList x.reverse y.reverse = distList x y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have hl : x.length=y.length := by simpa using h
      simp only [List.reverse_cons]
      rw [dist_append x.reverse [a] y.reverse [b] (by simpa using hl),ih y hl]
      simp [distList,Nat.add_comm]

def mask (L R : List Bool) := L ++ true :: R.reverse

theorem expand_distance (L R : List Bool) {w : List Bool}
    (hw : w.length=L.count false+R.count false) (b c : Bool) :
    distList (expand L R b w) ((mask L R).map fun s => s && c) =
      w.count true + (if b=c then 0 else L.count true+1+R.count true) := by
  let u := w.take (L.count false)
  let v := w.drop (L.count false)
  have hu : u.length=L.count false := by simp [u,hw]
  have hv : v.length=R.count false := by simp [v,hw]
  have hh : u.count true + v.count true = w.count true := by
    rw [←List.count_append, List.take_append_drop]
  have hl := fill_dist L hu b c
  have hr := fill_dist R hv b c
  unfold expand mask
  simp only [List.map_append,List.map_cons,List.map_reverse,Bool.true_and]
  rw [dist_append _ _ _ _ (by simp [fill_length]),distList,
    dist_reverse _ _ (by simp [fill_length])]
  change distList (fill L b u) _ + ((if b=c then 0 else 1) + distList (fill R b v) _) = _
  rw [hl,hr]
  split <;> omega

end HammingPins

namespace HammingPins
open OMA.S_mo_491521

theorem fits_rel (t x : List Bool) (b : Bool) :
    fits t b x ↔ List.Forall₂ (fun s v => s=true → v=b) t x := by
  induction t generalizing x with
  | nil => cases x <;> simp [fits]
  | cons a t ih => cases x <;> simp [fits,ih,List.forall₂_cons]

theorem fits_rev (t x : List Bool) (b : Bool) :
    fits t.reverse b x.reverse ↔ fits t b x := by
  rw [fits_rel,fits_rel,List.forall₂_reverse_iff]

theorem fits_app (t u x v : List Bool) (b : Bool) (h : t.length=x.length) :
    fits (t++u) b (x++v) ↔ fits t b x ∧ fits u b v := by
  induction t generalizing x with
  | nil => cases x <;> simp_all [fits]
  | cons a t ih =>
    cases x with
    | nil => simp at h
    | cons z x =>
      simp [fits,ih x (by simpa using h),and_assoc]

theorem fits_length {t x : List Bool} {b : Bool} (h : fits t b x) :
    t.length=x.length := ((fits_rel ..).mp h).length_eq

theorem fits_bits {n : ℕ} (y x : Fin n → Fin 2) (b : Bool) :
    fits (bits y) b (bits x) ↔ ∀ i, y i=0 → bit (x i)=b := by
  induction n with
  | zero => simp [bits,fits]
  | succ n ih =>
    have cons (z : Fin (n+1) → Fin 2) :
        bits z = bit (z 0)::bits (fun i : Fin n => z i.succ) := by rw [bits,List.ofFn_succ]; rfl
    rw [cons y,cons x]
    change ((bit (y 0)=true → bit (x 0)=b) ∧ fits _ b _) ↔ _
    rw [ih]
    simp only [Fin.forall_fin_succ,bit,decide_eq_true_eq]

def decode (L R x : List Bool) :=
  pick L (x.take L.length) ++ pick R ((x.drop (L.length+1)).reverse)

theorem decode_length (L R x : List Bool) :
    (decode L R x).length = L.count false+R.count false := by simp [decode,pick_length]

theorem decode_parts (L R l r : List Bool) (b : Bool) (hl : l.length=L.length) :
    decode L R (l++b::r) = pick L l ++ pick R r.reverse := by
  unfold decode
  rw [←hl]
  have hn : l.drop (l.length+1)=[] := List.drop_eq_nil_of_le (by omega)
  simp [List.drop_append, hn]

theorem decode_expand (L R : List Bool) (b : Bool) {w : List Bool}
    (hw : w.length=L.count false+R.count false) :
    decode L R (expand L R b w) = w := by
  have hu : (w.take (L.count false)).length=L.count false := by simp [hw]
  have hv : (w.drop (L.count false)).length=R.count false := by simp [hw]
  unfold expand
  rw [decode_parts L R _ _ b (fill_length ..),List.reverse_reverse,pick_fill L b hu,pick_fill R b hv,List.take_append_drop]

theorem fits_expand (L R : List Bool) (b : Bool) (w : List Bool) :
    fits (mask L R) b (expand L R b w) := by
  unfold mask expand
  rw [fits_app _ _ _ _ _ (fill_length ..).symm]
  exact ⟨fill_fits ..,fun _ => rfl,(fits_rev ..).mpr (fill_fits ..)⟩

theorem expand_decode (L R x : List Bool) (b : Bool) (hx : fits (mask L R) b x) :
    expand L R b (decode L R x) = x := by
  have hlen := fits_length hx
  simp [mask] at hlen
  obtain ⟨l,e,r,hl,hr⟩ := breakAt x L.length (by omega)
  subst x
  have hs := (fits_app L (true::R.reverse) l (e::r) b hl.symm).mp hx
  obtain ⟨he,ht⟩ := hs.2
  have heb : e=b := he rfl
  subst e
  have hright : fits R b r.reverse := (fits_rev R r.reverse b).mp (by simpa using ht)
  rw [decode_parts L R l r b hl]
  unfold expand
  have q := pick_length L l
  rw [←q]
  simp [fill_pick hs.1,fill_pick hright]

theorem data_distances {n : ℕ} (L R : List Bool) (x y : Fin n → Fin 2) (b : Bool)
    (w : List Bool) (hw : w.length=L.count false+R.count false)
    (hy : bits y = mask L R) (hx : bits x = expand L R b w) :
    hammingDist x y = w.count true + (if b=true then 0 else L.count true+1+R.count true) ∧
    hammingDist x (fun _ => 1) = w.count true + (if b=false then 0 else L.count true+1+R.count true) := by
  have hy0 : bits (n:=n) (fun _ => 1) = (mask L R).map (fun s => s && false) := by
    have hm : (mask L R).length=n := by rw [←hy]; simp [bits]
    simp [bits,bit,List.ofFn_const,List.map_const',hm]
  constructor
  · rw [word_distance,hx,hy]
    simpa using expand_distance L R hw b true
  · rw [word_distance,hx,hy0]; exact expand_distance L R hw b false

end HammingPins

namespace HammingPins
open OMA.S_mo_491521
open scoped Classical

def sameMarks {n : ℕ} (y x : Fin n → Fin 2) : Prop :=
  ∀ i j, y i=0 → y j=0 → x i=x j

theorem uniform_count {n k d : ℕ} (y : Fin n → Fin 2) (hd : 2*d < n) :
    let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    let lost := marked \ constant
    let gained := constant \ marked
    (lost.filter (sameMarks y)).card ≤ (gained.filter (sameMarks y)).card := by
  classical
  by_cases noMarks : ∀ i, y i ≠ 0
  · have hy : y=(fun _ => 1) := by
      funext i; have ht := noMarks i
      generalize y i = b at *; fin_cases b <;> simp_all
    subst y; simp
  push Not at noMarks
  obtain ⟨pin,hpin⟩ := noMarks
  have ht : true ∈ bits y := List.mem_ofFn.mpr ⟨pin,by simp [bit,hpin]⟩
  obtain ⟨L,R₀,hs⟩ := List.append_of_mem ht
  let R := R₀.reverse
  have hy : bits y = mask L R := by simpa [mask,R] using hs
  let m := L.count false+R.count false
  let h := L.count true+1+R.count true
  let slots := tagged L ++ .armBreak::tagged R
  have hn : L.length+1+R.length=n := by
    have e := congrArg List.length hy
    simp [bits,mask] at e; omega
  have hmh : m+h=n := by
    have sl := count_bits L
    have sr := count_bits R
    dsimp [m,h]; omega
  let M := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
  let C : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
  let A := (M \ C).filter (sameMarks y)
  let B := (C \ M).filter (sameMarks y)
  change A.card ≤ B.card
  have loss_facts (x : ↥A) : jumps x.val ≤ k ∧ hammingDist x.val y ≤ d ∧
      d < hammingDist x.val (fun _ => 1) ∧ sameMarks y x.val := by
    have hx := x.property
    simp only [A,M,C,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and] at hx
    exact ⟨hx.1.1.1,hx.1.1.2,by have := hx.1.2; by_contra! h; exact this ⟨hx.1.1.1,h⟩,hx.2⟩
  have repr (x : ↥A) : expand L R true (decode L R (bits x.val)) = bits x.val := by
    obtain ⟨_,hm,hc,hu⟩ := loss_facts x
    let b := bit (x.val pin)
    have hf : fits (mask L R) b (bits x.val) := by
      rw [←hy,fits_bits]; intro i hi
      exact congrArg bit (hu i pin hi hpin)
    have he := expand_decode L R (bits x.val) b hf
    have dots := data_distances L R x.val y b _ (decode_length ..) hy he.symm
    cases hb : b with
    | true => simpa [hb] using he
    | false => simp [hb] at dots; omega
  let D := {w : List Bool // w.length=m ∧ energy slots w none ≤ k ∧
           m-w.count true ≤ d ∧ d < m-w.count true+h}
  let E := {w : List Bool // w.length=m ∧ energy slots w none ≤ k ∧
           w.count true ≤ d ∧ d < w.count true+h}
  let encode (x : ↥A) : D := by
    let v := decode L R (bits x.val)
    have hv : v.length=m := decode_length ..
    have he : expand L R true v = bits x.val := repr x
    have hin : (invert v).length=m := by simpa [invert] using hv
    have hi := expand_invert L R true hv
    have cost : energy slots (invert v) none = jumps x.val := by
      rw [word_jumps,←he, ←expand_energy L R hin]
      change walk none (expand L R (!true) (invert v)) none = _
      rw [hi]
      exact walk_invert none none _
    have dots := data_distances L R x.val y true v hv hy he.symm
    have facts := loss_facts x
    have wt := invert_weight v
    simp only [Bool.true_eq_false,if_false] at dots
    exact ⟨invert v,hin,cost.trans_le facts.1,by omega,by dsimp [h]; omega⟩
  have hinj : Function.Injective encode := by
    intro x u e
    have hi := congrArg Subtype.val e
    change invert (decode L R (bits x.val)) = invert (decode L R (bits u.val)) at hi
    have he := congrArg invert hi
    simp only [invert_invol] at he
    have hb := congrArg (expand L R true) he
    rw [repr,repr] at hb
    apply Subtype.ext
    apply (bitsEquiv n).injective
    exact Subtype.ext hb
  obtain ⟨f,hf⟩ := homogeneous_layers slots m h k d (by omega)
  let emit (z : E) : ↥B := by
    let v : List.Vector Bool n := ⟨expand L R false z.val,(expand_length ..).trans hn⟩
    let x := (bitsEquiv n).symm v
    have hx : bits x = expand L R false z.val :=
      congrArg Subtype.val ((bitsEquiv n).apply_symm_apply v)
    have hz := z.property
    have cost : jumps x ≤ k := by
      rw [word_jumps,hx,expand_energy L R hz.1]; exact hz.2.1
    have dots := data_distances L R x y false z.val hz.1 hy hx
    simp only [Bool.false_eq_true,if_false] at dots
    have hm : d < hammingDist x y := by have h₀ := hz.2.2.2; dsimp [h] at h₀; omega
    have hc : hammingDist x (fun _ => 1) ≤ d := dots.2.trans_le hz.2.2.1
    have hu : sameMarks y x := by
      have fit : fits (bits y) false (bits x) := by rw [hy,hx]; exact fits_expand ..
      have eqb := (fits_bits y x false).mp fit
      intro i j hi hj
      exact bit_inj ((eqb i hi).trans (eqb j hj).symm)
    refine ⟨x,?_⟩
    simp only [B,M,C,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
    exact ⟨⟨⟨cost,hc⟩,fun q => (Nat.not_le_of_lt hm) q.2⟩,hu⟩
  have einj : Function.Injective emit := by
    intro z u e
    have extz (v : E) : bits (emit v).val = expand L R false v.val :=
      congrArg Subtype.val ((bitsEquiv n).apply_symm_apply _)
    have hb := congrArg (fun t : ↥B => bits t.val) e
    change bits (emit z).val = bits (emit u).val at hb
    rw [extz,extz] at hb
    have he := congrArg (decode L R) hb
    rw [decode_expand L R false z.property.1,decode_expand L R false u.property.1] at he
    exact Subtype.ext he
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (emit ∘ f ∘ encode)
    (einj.comp (hf.comp hinj))

end HammingPins

theorem OMA.solution : OMA.R_mo_491521_R4.H2 := by
  classical
  intro n k d y _ hd _
  have hu := HammingPins.uniform_count (n:=n) (k:=k) (d:=d) y (by omega)
  dsimp only at hu ⊢
  convert hu using 1 <;> congr 1 <;> ext x <;> simp [HammingPins.sameMarks]
