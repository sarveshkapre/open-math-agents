import GreedyPivots
import RowSymmetries

namespace GolayProgress
open OMA.S_mo_151567

/-- The full general-matrix clause is closed. The premise is exactly the remaining
numerical law for the punctured Golay code. -/
theorem suffice_golay
    (numeric : ∀ t, (frequency golay t : ℚ) / (Nat.factorial 23 : ℚ) =
      if t = 20 then 957 / 1292 else if t = 60 then 2137 / 9044 else
      if t = 660 then 52 / 2261 else 0) : type_of% @OMA.S_mo_151567.main :=
  ⟨fun M hM => ⟨GolaySymmetries.fixed_order M, frequency_eq M hM⟩, numeric⟩

end GolayProgress
#print axioms GolayProgress.suffice_golay
