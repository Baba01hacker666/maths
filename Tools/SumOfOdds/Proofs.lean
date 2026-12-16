import Mathlib
import Tools.SumOfOdds.Defs

namespace Tools.SumOfOdds

/-- The sum of the first n odd numbers (1 + 3 + ... + (2n-1)) equals n². -/
theorem sum_of_odds : SumOfOddsStatement := by
  intro n
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms sum_of_odds

end Tools.SumOfOdds
