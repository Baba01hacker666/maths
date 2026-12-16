import Mathlib

namespace Tools.SumOfOdds

/-- Claim: for every natural number n, the sum of the first n odd numbers is n². -/
def SumOfOddsStatement : Prop :=
  ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2

end Tools.SumOfOdds
