import EntropyRich
namespace KleinSwap.Entropy
open Real Finset
theorem scoreGap {s n k W u m : ℝ} (sp : 0 ≤ s) (np : 0 < n) (bp : 1 ≤ log n) (klt : k < s)
    (wp : 0 < W) (ks : k*log n ≤ 1000*s)
    (pay : s*(main n-u) + m*log 2 ≤ (s-k)*log (W/(s-k))) :
    m*log 2 + log n*k ≤ s*(u+maskError (log n)) + log n*(2*W/n) := by
  have bp' : 0 < log n := by linarith
  have a := tangentScore np bp' klt wp
  have kt := mul_le_mul_of_nonneg_right ((le_div_iff₀ bp').mpr ks)
    (show 0 ≤ log (log n)+log 2+1 by have := log_nonneg bp;have := log_nonneg (by norm_num : (1:ℝ)≤2);positivity)
  rw [show 1000*s/log n = s*(1000/log n) by ring] at kt
  have rest : 0 ≤ log n*deviationCost (log n)+1/log n+2*maskCharge (log n) := by
    have z := log_nonneg bp
    unfold deviationCost maskCharge;positivity
  unfold maskError error
  linarith only [kt,pay,a,mul_nonneg sp rest]
#print axioms scoreGap
end KleinSwap.Entropy
