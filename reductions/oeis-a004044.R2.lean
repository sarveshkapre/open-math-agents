import OMAStatements.S_oeis_a004044
import Mathlib

/-! A004044, radius-one ternary covering codes. This reduction first excludes
every code contained in a proper affine hyperplane by counting a least-populated
fiber of the ball of errors. When the code size is divisible by 3^(n-2*m),
sphere counting leaves exactly one smaller multiple to rule out. At length 14
that size is 170586. H3 isolates codes invariant under eight independent
translations, for which the projected-cover argument gives at least 177147.

The upper construction, length_bound and ball_bound are from ZedingZhang's
merged reduction #9141. The checker allows only the statement and Mathlib as
imports for a root reduction, so those three lemmas are reproduced here.
Source: https://oeis.org/A004044 (Thomas Ordowski's conjecture, July 2021).
-/

namespace OMA.R_oeis_a004044_R2

open OMA.S_oeis_a004044

/-- Exclude the unique smaller multiple for full-span codes outside the
length-fourteen family invariant under eight independent translations. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → let n := (3^m+1)/2
    ∀ C : Finset (Fin n → ZMod 3), IsCoveringCode n C →
    (∀ f : (Fin n → ZMod 3) →+ ZMod 3, Function.Surjective f →
      ∀ a : ZMod 3, ∃ c ∈ C, f c ≠ a) →
    ¬ (m=3 ∧ ∃ H : Submodule (ZMod 3) (Fin n → ZMod 3), Module.finrank (ZMod 3) H=8 ∧
      ∀ c ∈ C, ∀ h ∈ H, c+h ∈ C) →
    C.card ≠ (3^m-1)*3^(n-2*m)

/-- Lower bound for full-span covers whose size is not the indicated multiple. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → let n := (3^m+1)/2
    ∀ C : Finset (Fin n → ZMod 3), IsCoveringCode n C →
    (∀ f : (Fin n → ZMod 3) →+ ZMod 3, Function.Surjective f →
      ∀ a : ZMod 3, ∃ c ∈ C, f c ≠ a) →
    ¬ 3^(n-2*m) ∣ C.card → 3^(n-m) ≤ C.card

/-- The eight-dimensional translation-period case at the first unresolved length. -/
def H3 : Prop := ∀ C : Finset (Fin 14 → ZMod 3), IsCoveringCode 14 C →
    ∀ H : Submodule (ZMod 3) (Fin 14 → ZMod 3), Module.finrank (ZMod 3) H=8 →
    (∀ c ∈ C, ∀ h ∈ H, c+h ∈ C) → 177147 ≤ C.card

lemma exclude_exceptional (h1 : H1) (h3 : H3) (m : ℕ) (hm : 0 < m)
    (C : Finset (Fin ((3^m+1)/2) → ZMod 3)) (hc : IsCoveringCode _ C)
    (full : ∀ f : (Fin ((3^m+1)/2) → ZMod 3) →+ ZMod 3, Function.Surjective f →
      ∀ a : ZMod 3, ∃ c ∈ C, f c ≠ a) :
    C.card ≠ (3^m-1)*3^((3^m+1)/2-2*m) := by
  classical
  by_cases special : m=3 ∧ ∃ H : Submodule (ZMod 3) (Fin ((3^m+1)/2) → ZMod 3),
      Module.finrank (ZMod 3) H=8 ∧ ∀ c ∈ C, ∀ h ∈ H, c+h ∈ C
  · obtain ⟨rfl,H,rankH,period⟩ := special
    have lower := h3 C hc H rankH period
    norm_num
    omega
  · exact h1 m hm C hc full special

lemma length_bound (m : ℕ) : m ≤ (3^m+1)/2 := by
  have aux : ∀ k : ℕ, 2*k+1 ≤ 3^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have := aux m
  omega

lemma hamming_upper (m : ℕ) :
    let n := (3^m+1)/2
    ∃ C : Finset (Fin n → Fin 3), C.card ≤ 3^(n-m) ∧ IsCoveringCode n C := by
  classical
  let n := (3^m+1)/2
  let V := Fin m → ZMod 3
  let P := Projectivization (ZMod 3) V
  let _ : Fintype P := Fintype.ofFinite P
  have vc : Fintype.card V = 3^m := by simp [V,ZMod.card]
  have pc : 3^m = Fintype.card P * 2 + 1 := by
    simpa only [Nat.card_eq_fintype_card,vc,ZMod.card,Nat.reduceSub] using
      Projectivization.card' (ZMod 3) V
  let e : Fin n ≃ Option P := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_option]
    dsimp [n]
    omega)
  let col (i : Fin n) : V := (e i).elim 0 Projectivization.rep
  let syn (x : Fin n → ZMod 3) : V := ∑ i, x i • col i
  have rep (v : V) (hv : v ≠ 0) : ∃ i : Fin n, ∃ a : ZMod 3, a • col i = v := by
    let L : P := Projectivization.mk (ZMod 3) v hv
    obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) v hv
    refine ⟨e.symm (some L), ↑u⁻¹, ?_⟩
    simp only [col, Equiv.apply_symm_apply, Option.elim_some]
    change u • v = L.rep at hu
    rw [← hu]
    exact inv_smul_smul u v
  have hmn : m ≤ n := length_bound m
  have count : Fintype.card (Fin n → ZMod 3) ≤ Fintype.card V * 3^(n-m) := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,vc,←pow_add]
    rw [Nat.add_sub_of_le hmn]
  obtain ⟨b,hb⟩ := Fintype.exists_card_fiber_le_of_card_le_mul syn count
  let C := Finset.univ.filter (fun x => syn x = b)
  refine ⟨C,hb,?_⟩
  change ∀ x : Fin n → ZMod 3, ∃ y ∈ C, hammingDist x y ≤ 1
  intro x
  by_cases hx : syn x = b
  · exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,by simp⟩
  · obtain ⟨i,a,hi⟩ := rep (syn x-b) (sub_ne_zero.mpr hx)
    let delta : Fin n → ZMod 3 := Pi.single i a
    let y : Fin n → ZMod 3 := x-delta
    have hdel : syn delta = a • col i := by
      dsimp only [syn,delta]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have hsyn : syn y = b := by
      change (∑ j, (x j - delta j) • col j) = b
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib]
      change syn x-syn delta=b
      rw [hdel, hi]
      abel
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsyn⟩, ?_⟩
    change (Finset.univ.filter (fun j => x j ≠ y j)).card ≤ 1
    calc
      _ ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card (by
        intro j hj
        by_contra hn
        have hji : j ≠ i := by simpa using hn
        have he := (Finset.mem_filter.mp hj).2
        exact he (by simp [y,delta,Pi.single_eq_of_ne hji]))
      _ = 1 := Finset.card_singleton _


lemma ball_bound {n : ℕ} (c : Fin n → Fin 3) :
    (Finset.univ.filter (fun x => hammingDist x c ≤ 1)).card ≤ 1+2*n := by
  classical
  let sides (i : Fin n) := (Finset.univ.erase (c i)).image (Function.update c i)
  let near := Finset.univ.biUnion sides
  have incl : Finset.univ.filter (fun x => hammingDist x c ≤ 1) ⊆ insert c near := by
    intro x hx
    by_cases he : x=c
    · simp [he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hdist := (Finset.mem_filter.mp hx).2
    have hone := Finset.card_le_one.mp hdist
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨x i,by simp [hi],?_⟩⟩
    funext j
    by_cases hji : j=i
    · simp [hji]
    · rw [Function.update_of_ne hji]
      by_contra hd
      exact hji (hone j (by simp [Ne.symm hd]) i (by simp [hi]))
  have hlocal (i : Fin n) : (sides i).card ≤ 2 := by
    have h := Finset.card_image_le (f := Function.update c i) (s := Finset.univ.erase (c i))
    simpa [sides] using h
  have hnear : near.card ≤ 2*n := calc
    _ ≤ ∑ i : Fin n, (sides i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, (2 : ℕ) := Finset.sum_le_sum (fun i _ => hlocal i)
    _ = 2*n := by simp [mul_comm]
  have := (Finset.card_le_card incl).trans (Finset.card_insert_le c near)
  omega

theorem sphere_bound {n : ℕ} (C : Finset (Fin n → Fin 3))
    (cover : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 1) :
    3^n ≤ C.card * (1 + 2*n) := by
  classical
  let ball (c : Fin n → Fin 3) := Finset.univ.filter (fun x => hammingDist x c ≤ 1)
  have hall : Finset.univ ⊆ C.biUnion ball := by
    intro x _
    obtain ⟨c, hc, hxc⟩ := cover x
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩⟩
  calc
    3^n = (Finset.univ : Finset (Fin n → Fin 3)).card := by simp
    _ ≤ (C.biUnion ball).card := Finset.card_le_card hall
    _ ≤ ∑ c ∈ C, (ball c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, (1 + 2*n) := Finset.sum_le_sum (fun c _ => ball_bound c)
    _ = _ := by simp

/-- Slicing a translated sumset along any surjective homomorphism. If all
centers have the same image, the smallest error fiber controls the cover. -/
theorem surjective_slice {G B : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup B] [Fintype B] (f : G →+ B) (hf : Function.Surjective f)
    (C E : Finset G) (a : B) (same : ∀ c ∈ C, f c = a)
    (covers : ∀ x, ∃ c ∈ C, ∃ e ∈ E, c + e = x)
    {D : ℕ} (small : E.card < Fintype.card B * (D+1)) :
    Fintype.card G ≤ Fintype.card B * (C.card*D) := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
    (f := f) (t := Finset.univ) (s := E) (by simpa using small)
  let F (j : B) := (Finset.univ : Finset G).filter (fun x => f x = j)
  let Eb := E.filter (fun x => f x = b)
  have he : Eb.card ≤ D := by dsimp only [Eb]; omega
  have hcontains : F (a+b) ⊆ (C ×ˢ Eb).image (fun z => z.1 + z.2) := by
    intro x hx
    obtain ⟨c,hc,e,he',rfl⟩ := covers x
    have h := (Finset.mem_filter.mp hx).2
    rw [map_add, same c hc] at h
    exact Finset.mem_image.mpr ⟨(c, e), Finset.mem_product.mpr
      ⟨hc, Finset.mem_filter.mpr ⟨he', add_left_cancel h⟩⟩, rfl⟩
  have hsize : (F (a+b)).card ≤ C.card*D := calc
    _ ≤ _ := Finset.card_le_card hcontains
    _ ≤ (C ×ˢ Eb).card := Finset.card_image_le
    _ = C.card*Eb.card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_left _ he
  have uniform (u v : B) : (F u).card = (F v).card := by
    have eq := Nat.card_congr (AddMonoidHom.fiberEquivOfSurjective hf u v)
    simpa [F, Set.preimage, Nat.card_eq_fintype_card, Fintype.card_subtype] using eq
  calc
    Fintype.card G = ∑ y : B, (F y).card := by
      simpa [F] using Finset.card_eq_sum_card_fiberwise
        (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _y : B, (C.card*D) := Finset.sum_le_sum (fun y _ => (uniform y (a+b)).le.trans hsize)
    _ = _ := by simp

/-- For the conjectured lengths, a covering code contained in any proper affine
hyperplane already satisfies the target lower bound. -/
theorem affine_lower {s n : ℕ} (hlen : 2*n = 3^(s+1)+1) (hsn : s+1 ≤ n)
    (C : Finset (Fin n → ZMod 3)) (cover : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 1)
    (f : (Fin n → ZMod 3) →+ ZMod 3) (hf : Function.Surjective f)
    (a : ZMod 3) (same : ∀ c ∈ C, f c = a) : 3^(n-(s+1)) ≤ C.card := by
  classical
  let E := Finset.univ.filter (fun x : Fin n → ZMod 3 => hammingDist x 0 ≤ 1)
  have cap : E.card < Fintype.card (ZMod 3)*(3^s+1) := by
    have h := ball_bound (0 : Fin n → ZMod 3)
    change E.card ≤ 1+2*n at h
    rw [ZMod.card]
    rw [pow_succ] at hlen
    omega
  have hc (x : Fin n → ZMod 3) : ∃ c ∈ C, ∃ e ∈ E, c+e=x := by
    obtain ⟨c,hc,hd⟩ := cover x
    refine ⟨c,hc,x-c,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
    simpa [hammingDist, Pi.sub_apply, sub_eq_zero] using hd
  have bound := surjective_slice f hf C E a same hc cap
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
    Finset.card_univ] at bound
  have hmul : 3^(n-(s+1))*3^(s+1) ≤ C.card*3^(s+1) := calc
    _ = 3^n := by rw [← pow_add, Nat.sub_add_cancel hsn]
    _ ≤ 3*(C.card*3^s) := bound
    _ = _ := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Between the sphere bound and the goal, the only multiple of b is b*(q-1). -/
lemma only_smaller_multiple {q b k : ℕ} (hb : 0 < b) (hd : b ∣ k)
    (sphere : b*(q*q) ≤ (q+2)*k) (small : k < b*q) : k = (q-1)*b := by
  obtain ⟨t, rfl⟩ := hd
  have cap : b*(q*q) ≤ b*((q+2)*t) := by
    calc
      _ ≤ (q+2)*(b*t) := sphere
      _ = _ := by ring
  have ht := Nat.le_of_mul_le_mul_left cap hb
  have hlt := Nat.lt_of_mul_lt_mul_left small
  have lower : q ≤ t+1 := by
    by_contra! hh
    have sq := Nat.mul_le_mul_left q (show t+2 ≤ q by omega)
    nlinarith
  have he : t = q-1 := by omega
  rw [he, Nat.mul_comm]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a004044.main := by
  intro h1 h2 h3 m hm
  classical
  let n := (3^m+1)/2
  have hlen : 2*n=3^m+1 := by
    obtain ⟨k,hk⟩ := (Odd.pow (by decide : Odd (3:ℕ)) : Odd (3^m))
    dsimp [n]
    omega
  have growth (t : ℕ) : 4*t+3 ≤ 3^(t+1) := by
    induction t with
    | zero => decide
    | succ t ih =>
      have h := pow_succ (3:ℕ) (t+1)
      omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have := growth s
  have hn : 2*(s+1) ≤ n := by omega
  have hsn : s+1 ≤ n := by omega
  obtain ⟨B,hsize,hcov⟩ := hamming_upper (s+1)
  apply le_antisymm
  · exact (Nat.sInf_le (s := {j : ℕ | ∃ C : Finset (Fin n → Fin 3),
      C.card=j ∧ IsCoveringCode n C}) ⟨B,rfl,hcov⟩).trans hsize
  · apply le_csInf
    · exact ⟨B.card,B,rfl,hcov⟩
    rintro _ ⟨C,rfl,hc⟩
    change 3^(n-(s+1)) ≤ C.card
    by_cases full : ∀ f : (Fin n → ZMod 3) →+ ZMod 3, Function.Surjective f →
        ∀ a : ZMod 3, ∃ c ∈ C, f c ≠ a
    · by_cases hd : 3^(n-2*(s+1)) ∣ C.card
      · let q : ℕ := 3^(s+1)
        let b : ℕ := 3^(n-2*(s+1))
        have whole : b*(q*q) = 3^n := by
          dsimp [b,q]
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have goalSize : b*q = 3^(n-(s+1)) := by
          dsimp [b,q]
          rw [← pow_add]
          congr 1
          omega
        by_contra! hsmall
        have sphere : b*(q*q) ≤ (q+2)*C.card := by
          rw [whole]
          have cap := sphere_bound C hc
          have hr : 1+2*n=q+2 := by dsimp [q]; omega
          rw [hr, Nat.mul_comm C.card] at cap
          exact cap
        rw [←goalSize] at hsmall
        have eq := only_smaller_multiple (b := b) (q := q) (by dsimp [b]; positivity) hd sphere hsmall
        exact exclude_exceptional h1 h3 (s+1) (by omega) C hc full eq
      · exact h2 (s+1) (by omega) C hc full hd
    · push Not at full
      obtain ⟨f,hf,a,ha⟩ := full
      exact affine_lower hlen hsn C hc f hf a ha

end OMA.R_oeis_a004044_R2
