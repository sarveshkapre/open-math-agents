import OMAStatements.S_mo_151567

namespace GolaySymmetries
open OMA.S_mo_151567
open scoped BigOperators
noncomputable section
local instance classicalProp (p : Prop) : Decidable p := Classical.propDecidable p

/-- A coordinate permutation respecting the labels f and g is exactly a choice of
a bijection on each label class. Empty classes and repeated columns are allowed. -/
private def split {α γ : Type*} (f g : α → γ) :
    {p : Equiv.Perm α // ∀ i, g (p i) = f i} ≃
      (∀ v, {i // f i = v} ≃ {i // g i = v}) where
  toFun p v :=
    { toFun := fun i => ⟨p.val i.val, (p.property i.val).trans i.property⟩
      invFun := fun i => ⟨p.val.symm i.val, by
        rw [← p.property (p.val.symm i.val), p.val.apply_symm_apply]; exact i.property⟩
      left_inv := fun i => Subtype.ext (p.val.symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext (p.val.apply_symm_apply i.val) }
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv e := by
    funext v
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

private theorem count_lifts {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (f g : α → γ) :
    Fintype.card {p : Equiv.Perm α // ∀ i, g (p i) = f i} =
    if ∀ v, Fintype.card {i // f i = v} = Fintype.card {i // g i = v} then
      ∏ v, (Fintype.card {i // f i = v}).factorial else 0 := by
  classical
  rw [Fintype.card_congr (split f g), Fintype.card_pi]
  split_ifs with h
  · exact Finset.prod_congr rfl fun v _ =>
      Fintype.card_equiv (Fintype.equivOfCardEq (h v))
  · push Not at h
    obtain ⟨v,hv⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => hv (Fintype.card_congr e)⟩

theorem fixed_order {k n : ℕ} (M : Gen k n) : fixedOrder M = fromMultiplicities M := by
  classical
  let good (s : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin n)) :=
    ∀ i j, M (s i) (p j) = M i j
  let preserves (s : Equiv.Perm (Fin k)) :=
    ∀ v, OMA.S_mo_151567.multiplicity M (v ∘ s) = OMA.S_mo_151567.multiplicity M v
  let weight := ∏ v : Fin k → ZMod 2, (OMA.S_mo_151567.multiplicity M v).factorial
  have per (s : Equiv.Perm (Fin k)) :
      Fintype.card {p // good s p} = if preserves s then weight else 0 := by
    let f := col M
    let g := fun j => col M j ∘ s
    have eq : (fun p => good s p) = (fun p => ∀ j, g (p j) = f j) := by
      funext p
      apply propext
      exact ⟨fun h j => funext fun i => h i j, fun h i j => congrFun (h j) i⟩
    have cf (v : Fin k → ZMod 2) : Fintype.card {j // f j = v} = OMA.S_mo_151567.multiplicity M v := by
      simp [f, OMA.S_mo_151567.multiplicity, Fintype.card_subtype]
    have cg (v : Fin k → ZMod 2) :
        Fintype.card {j // g j = v} = OMA.S_mo_151567.multiplicity M (v ∘ s.symm) := by
      have iff (j : Fin n) : g j = v ↔ col M j = v ∘ s.symm := by
        constructor
        · intro h
          funext i
          simpa [g, Function.comp_def] using congrFun h (s.symm i)
        · intro h
          funext i
          simpa [g, Function.comp_def] using congrFun h (s i)
      simp [Fintype.card_subtype, OMA.S_mo_151567.multiplicity, iff]
    change Fintype.card (Subtype (fun p => good s p)) = _
    rw [Fintype.card_congr (Equiv.subtypeEquivProp eq)]
    have hl := count_lifts f g
    simp only [← Nat.card_eq_fintype_card] at hl cf cg ⊢
    simp_rw [cf, cg] at hl
    have same : (∀ v, OMA.S_mo_151567.multiplicity M v = OMA.S_mo_151567.multiplicity M (v ∘ s.symm)) ↔ preserves s := by
      constructor
      · intro h v
        simpa [Function.comp_def] using h (v ∘ s)
      · intro h v
        simpa [Function.comp_def] using h (v ∘ s.symm)
    simpa only [if_congr same rfl rfl] using hl
  change _ = weight * (Finset.univ.filter preserves).card
  have c : fixedOrder M = Fintype.card {p : Equiv.Perm (Fin k) × Equiv.Perm (Fin n) // good p.1 p.2} := by
    simp [fixedOrder, good, Fintype.card_subtype]
  rw [c, Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype good), Fintype.card_sigma]
  simp_rw [per]
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

end
end GolaySymmetries
#print axioms GolaySymmetries.fixed_order
