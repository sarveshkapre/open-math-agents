import OMAStatements.S_mo_151567

namespace GolayProgress
open OMA.S_mo_151567

/-- At every scan position, the pivot columns already encountered span all the columns
already encountered. This applies to every binary matrix, including deficient ones. -/
theorem prefix_span {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) (s : ℕ) :
    colSpan M {i | (π.symm i).val < s} =
    colSpan M {i | i ∈ pivots M π ∧ (π.symm i).val < s} := by
  classical
  let V := colSpan M {i | i ∈ pivots M π ∧ (π.symm i).val < s}
  have covers : ∀ (t : ℕ) (i : Fin n), (π.symm i).val = t → t < s → col M i ∈ V := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i hi hts
      by_cases hp : i ∈ pivots M π
      · exact Submodule.subset_span ⟨i, ⟨hp, hi ▸ hts⟩, rfl⟩
      · have hc : col M i ∈ colSpan M {j | π.symm j < π.symm i} := by
          simpa [pivots] using hp
        have le : colSpan M {j | π.symm j < π.symm i} ≤ V := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          have hjt : (π.symm j).val < t := hi ▸ (show (π.symm j).val < (π.symm i).val from hj)
          exact ih _ hjt j rfl (lt_trans hjt hts)
        exact le hc
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact covers _ i rfl hi
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨i, hi.2, rfl⟩


/-- The fundamental-circuit order constraints at a proposed basis. -/
def precedes {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∀ j ∉ B, ∀ b ∈ B, col M j ∉ colSpan M (↑(B.erase b) : Set (Fin n)) →
    π.symm b < π.symm j

theorem pivots_precede {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) :
    precedes M π (pivots M π) := by
  classical
  intro j hj b hb essential
  by_contra! hlate
  have dep : col M j ∈ colSpan M {i | π.symm i < π.symm j} := by simpa [pivots] using hj
  rw [show colSpan M {i | π.symm i < π.symm j} =
      colSpan M {i | i ∈ pivots M π ∧ (π.symm i).val < (π.symm j).val} from
      prefix_span M π (π.symm j).val] at dep
  apply essential
  apply Submodule.span_mono (Set.image_mono ?_) dep
  intro i hi
  exact Finset.mem_erase.mpr ⟨fun h => (not_lt_of_ge hlate) (h ▸ hi.2), hi.1⟩

/-- Testing dependence on a subset of an information set amounts to testing which
coordinates of the representation in that basis can be nonzero. -/
theorem mem_basis_span {k n : ℕ} (M : Gen k n) (B : Finset (Fin n))
    (e : Module.Basis B (ZMod 2) (Fin k → ZMod 2))
    (he : ∀ b : B, e b = col M b) (S : Set (Fin n)) (hS : S ⊆ (B : Set (Fin n)))
    (v : Fin k → ZMod 2) :
    v ∈ colSpan M S ↔ ∀ b ∈ (e.repr v).support, (b : Fin n) ∈ S := by
  have eq : col M '' S = e '' {b : B | (b : Fin n) ∈ S} := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hS hj⟩, hj, he _⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (he _).symm⟩
  unfold colSpan
  rw [eq, e.mem_span_image]
  rfl

theorem chosen_iff_precedes {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n))
    (B : Finset (Fin n)) (hB : B ∈ infoSets M) :
    pivots M π = B ↔ precedes M π B := by
  classical
  constructor
  · rintro rfl
    exact pivots_precede M π
  intro h
  obtain ⟨hc, hs⟩ : B.card = k ∧ colSpan M (B : Set (Fin n)) = ⊤ := by
    simpa [infoSets] using hB
  let f : B → Fin k → ZMod 2 := fun b => col M b
  have hr : Set.range f = col M '' (B : Set (Fin n)) := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.property, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  have hs' : ⊤ ≤ Submodule.span (ZMod 2) (Set.range f) := by rw [hr]; exact hs.ge
  have hc' : Fintype.card B = Module.finrank (ZMod 2) (Fin k → ZMod 2) := by simpa using hc
  let e := basisOfTopLeSpanOfCardEqFinrank f hs' hc'
  have he (b : B) : e b = col M b := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank f hs' hc') b
  have dep (j : Fin n) (hj : j ∉ B) :
      col M j ∈ colSpan M {i | i ∈ B ∧ π.symm i < π.symm j} := by
    apply (mem_basis_span M B e he _ (fun _ hi => hi.1) _).mpr
    intro b hb
    refine ⟨b.property, h j hj b b.property ?_⟩
    intro hin
    have hb' := (mem_basis_span M B e he (↑(B.erase (b : Fin n)) : Set (Fin n))
      (Finset.erase_subset _ _) _).mp hin b hb
    exact (Finset.notMem_erase _ _) hb'
  ext j
  by_cases hj : j ∈ B
  · have hx : col M j ∉ colSpan M (↑(B.erase j) : Set (Fin n)) := by
      let b : B := ⟨j, hj⟩
      intro hin
      have hb : b ∈ (e.repr (col M j)).support := by
        rw [← show e b = col M j from he b, e.repr_self]
        simp
      exact (Finset.notMem_erase _ _) ((mem_basis_span M B e he _ (Finset.erase_subset _ _) _).mp hin b hb)
    have le : colSpan M {i | π.symm i < π.symm j} ≤ colSpan M (↑(B.erase j) : Set (Fin n)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      by_cases hbi : i ∈ B
      · exact Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt (show π.symm i < π.symm j from hi)) (congrArg π.symm eq), hbi⟩, rfl⟩
      · apply Submodule.span_mono (Set.image_mono ?_) (dep i hbi)
        intro b hb
        exact Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt (lt_trans hb.2 hi)) (congrArg π.symm eq), hb.1⟩
    simpa [pivots, hj] using (show col M j ∉ colSpan M {i | π.symm i < π.symm j} from fun hin => hx (le hin))
  · have hin : col M j ∈ colSpan M {i | π.symm i < π.symm j} := by
      apply Submodule.span_mono (Set.image_mono ?_) (dep j hj)
      exact fun _ hi => hi.2
    simp [pivots, hj, hin]


theorem pivot_independent {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n)) :
    LinearIndepOn (ZMod 2) (col M) (↑(pivots M π) : Set (Fin n)) := by
  classical
  let S (t : ℕ) : Set (Fin n) := {j | j ∈ pivots M π ∧ (π.symm j).val < t}
  have step : ∀ t, LinearIndepOn (ZMod 2) (col M) (S t) := by
    intro t
    induction t with
    | zero => simp [S]
    | succ t ih =>
      by_cases ht : t < n
      · let j := π ⟨t, ht⟩
        have hj : (π.symm j).val = t := by simp [j]
        have unique : ∀ i : Fin n, (π.symm i).val = t → i = j := by
          intro i hi
          exact π.symm.injective (Fin.ext (hi.trans hj.symm))
        by_cases hp : j ∈ pivots M π
        · have eq : S (t+1) = insert j (S t) := by
            ext i
            simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff]
            constructor
            · rintro ⟨hi, hr⟩
              by_cases hl : (π.symm i).val < t
              · exact Or.inr ⟨hi, hl⟩
              · exact Or.inl (unique i (by omega))
            · rintro (rfl | ⟨hi, hr⟩)
              · exact ⟨hp, by omega⟩
              · exact ⟨hi, by omega⟩
          rw [eq, linearIndepOn_insert (show j ∉ S t from fun h => (Nat.lt_irrefl t) (hj ▸ h.2))]
          refine ⟨ih, ?_⟩
          have hn : col M j ∉ colSpan M {i | π.symm i < π.symm j} := by simpa [pivots] using hp
          intro hm
          apply hn
          apply Submodule.span_mono (Set.image_mono ?_) hm
          exact fun i hi => (show (π.symm i).val < (π.symm j).val from hj ▸ hi.2)
        · have eq : S (t+1) = S t := by
            ext i
            simp only [S, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hi, hr⟩
              exact ⟨hi, by
                by_contra! he
                exact hp ((unique i (by omega)) ▸ hi)⟩
            · exact fun hi => ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩
          rwa [eq]
      · have eq : S (t+1) = S t := by
          ext i
          have hi := (π.symm i).isLt
          exact ⟨fun a => ⟨a.1, lt_of_lt_of_le hi (Nat.le_of_not_gt ht)⟩,
            fun a => ⟨a.1, Nat.lt_succ_of_lt a.2⟩⟩
        rwa [eq]
  exact (step n).mono (fun i hi => ⟨hi, (π.symm i).isLt⟩)

theorem pivots_info {k n : ℕ} (M : Gen k n) (π : Equiv.Perm (Fin n))
    (hM : LinearIndependent (ZMod 2) M) : pivots M π ∈ infoSets M := by
  classical
  let B := pivots M π
  have hr : M.rank = k := by simpa using (LinearIndependent.rank_matrix (M := M) hM)
  have allSpan : colSpan M Set.univ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    unfold colSpan
    rw [Set.image_univ]
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.col)) = _
    rw [← M.rank_eq_finrank_span_cols, hr]
    simp
  have hs : colSpan M (B : Set (Fin n)) = ⊤ := by
    have hall : {i : Fin n | (π.symm i).val < n} = Set.univ :=
      Set.eq_univ_of_forall fun i => (π.symm i).isLt
    have hB : {i : Fin n | i ∈ pivots M π ∧ (π.symm i).val < n} = (B : Set (Fin n)) := by
      ext i
      simp [B]
    simpa only [hall, hB, allSpan] using (prefix_span M π n).symm
  let f : B → Fin k → ZMod 2 := fun b => col M b
  have hi : LinearIndependent (ZMod 2) f := pivot_independent M π
  have hf : Set.range f = col M '' (B : Set (Fin n)) := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.property, rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b,hb⟩,rfl⟩
  have hsf : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by rw [hf]; exact hs
  have hc : B.card = k := by
    have hcard := linearIndependent_iff_card_eq_finrank_span.mp hi
    change Fintype.card B = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) at hcard
    rw [hsf] at hcard
    simpa using hcard
  simpa [infoSets, B] using And.intro hc hs

/-- The full random-RREF histogram, for every rank-full binary generator. -/
theorem frequency_eq {k n : ℕ} (M : Gen k n) (hM : LinearIndependent (ZMod 2) M) (t : ℕ) :
    frequency M t =
      ∑ B ∈ (infoSets M).filter (fun B => basisOrder M B = t), extensionCount M B := by
  classical
  let T := (infoSets M).filter (fun B => basisOrder M B = t)
  have extCount (B : Finset (Fin n)) (hB : B ∈ T) :
      extensionCount M B = (Finset.univ.filter (fun π => pivots M π = B)).card := by
    apply congrArg Finset.card
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (chosen_iff_precedes M π B (Finset.mem_filter.mp hB).1).symm
  change _ = ∑ B ∈ T, _
  rw [Finset.sum_congr rfl extCount, Finset.sum_card_fiberwise_eq_card_filter]
  unfold frequency
  apply congrArg Finset.card
  ext π
  simp [T, pivots_info M π hM]

end GolayProgress
#print axioms GolayProgress.chosen_iff_precedes
#print axioms GolayProgress.frequency_eq
