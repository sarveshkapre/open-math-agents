import FiniteCheck

namespace GolayFinite
/-- A function satisfies the uniform-next-pivot equations on the represented states. -/
def obeys (f : Nat → ℚ) : Prop := ∀ m es, (m,es) ∈ graph →
  f m * (es.length : ℚ) = (es.map fun e => f e.dest).sum

/-- Terminal values and the next-pivot equations determine every recorded state value. -/
theorem uniqueness {f g : Nat → ℚ} (hf : obeys f) (hg : obeys g)
    (leaves : ∀ m ∈ terminalMasks, f m = g m) : ∀ m ∈ allMasks, f m = g m := by
  have hdata := closedGraph.2.2.1
  have every := List.all_eq_true.mp hdata
  have step : ∀ r m, m ∈ allMasks → 12 - markedCount m = r → f m = g m := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro m hm hr
      by_cases last : m ∈ terminalMasks
      · exact leaves m last
      have hn : m ∈ graph.map Prod.fst := by
        simpa [allMasks, last] using hm
      obtain ⟨⟨z, es⟩, hrow, rfl⟩ := List.mem_map.mp hn
      have rowInfo := every (z,es) hrow
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at rowInfo
      have hne : es ≠ [] := by
        intro he
        subst es
        simp at rowInfo
      have hlen : (es.length : ℚ) ≠ 0 := by exact_mod_cast List.length_pos_iff.mpr hne |>.ne'
      apply mul_right_cancel₀ hlen
      rw [hf z es hrow, hg z es hrow]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      have hnext := List.all_eq_true.mp rowInfo.2 e he
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hnext
      have hbound : markedCount z < 12 := rowInfo.1.2
      have rankEq : markedCount e.dest = markedCount z + 1 := hnext.2
      change 12 - markedCount z = r at hr
      exact ih (12 - markedCount e.dest) (by omega) e.dest hnext.1 rfl
  exact fun m hm => step _ m hm rfl

/-- Exact averages on every internal state; the boundary lemmas fix the three absorptions. -/
theorem candidateEquations : obeys prob0 ∧ obeys prob1 ∧ obeys prob2 := by
  have h0 : graph.all (fun (m,es) => decide (prob0 m * (es.length : ℚ) =
    (es.map fun e => prob0 e.dest).sum)) = true := by decide +kernel
  have h1 : graph.all (fun (m,es) => decide (prob1 m * (es.length : ℚ) =
    (es.map fun e => prob1 e.dest).sum)) = true := by decide +kernel
  have h2 : graph.all (fun (m,es) => decide (prob2 m * (es.length : ℚ) =
    (es.map fun e => prob2 e.dest).sum)) = true := by decide +kernel
  exact ⟨fun m es hm => of_decide_eq_true (List.all_eq_true.mp h0 (m,es) hm),
         fun m es hm => of_decide_eq_true (List.all_eq_true.mp h1 (m,es) hm),
         fun m es hm => of_decide_eq_true (List.all_eq_true.mp h2 (m,es) hm)⟩

theorem root_probability {f : Nat → ℚ} (hf : obeys f) {t : Fin 3}
    (hleaf : ∀ m ∈ terminalMasks, f m = (![prob0, prob1, prob2] t) m) :
    f 0 = (![957/1292, 2137/9044, 52/2261] : Fin 3 → ℚ) t := by
  have hz : 0 ∈ allMasks := by decide +kernel
  fin_cases t
  · exact (uniqueness hf candidateEquations.1 hleaf 0 hz).trans boundary0.2.2.2
  · exact (uniqueness hf candidateEquations.2.1 hleaf 0 hz).trans boundary1.2.2.2
  · exact (uniqueness hf candidateEquations.2.2 hleaf 0 hz).trans boundary2.2.2.2

end GolayFinite
#print axioms GolayFinite.uniqueness
#print axioms GolayFinite.root_probability
