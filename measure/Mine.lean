import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Organum.Trial_1234567890
/-- the log of a product, for three positive numbers. -/
theorem logs (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Real.log (a * b * c) = Real.log a + Real.log b + Real.log c := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
/-- log grows more slowly than the number. -/
theorem slow (x : ℝ) (h : 0 < x) : Real.log x < x := by linarith [Real.log_le_sub_one_of_pos h]
end Organum.Trial_1234567890
