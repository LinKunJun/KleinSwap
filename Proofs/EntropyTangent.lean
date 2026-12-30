import EntropyTruncBoth
namespace KleinSwap.Entropy
open Real Finset
theorem tangentScore {s n k W : ℝ} (np : 0 < n) (bp : 0 < log n) (klt : k < s)
    (wp : 0 < W) :
    (s-k)*log (W/(s-k)) ≤ s*main n + k*(log (log n)+log 2+1) +
      log n*(2*W/n-k) := by
  have h := sub_pos.mpr klt
  have a := log_le_sub_one_of_pos (show 0 < W/(s-k)*(2*log n)/n by positivity)
  rw [log_div (by positivity) np.ne',log_mul (by positivity) (by positivity),
    log_mul (by norm_num : (2:ℝ) ≠ 0) bp.ne'] at a
  have t := mul_le_mul_of_nonneg_left a h.le
  have e : (s-k)*(W/(s-k)*(2*log n)/n) = log n*(2*W/n) := by field_simp
  unfold main
  linarith only [t,e]

theorem smallTrunc {s n k f t u : ℝ} (np : 0 < n) (bp : 2000 ≤ log n)
    (sp : 0 < s) (sn : s ≤ n^2) (kp : 0 < k) (ku : k < s) (fp : 0 ≤ f)
    (ks : k*log n ≤ 1000*s) (fs : f*log n ≤ 1000*s)
    (tp : 0 ≤ t) (round : f ≤ 54*(t+2))
    (low : s*(main n-u) ≤
      (s-k)*log ((n*(k+(2*k/(n/√(√(log n))) )^2)/2 + 2*(n/√(√(log n)))*(k+f) +
        (s-k)*(5*n/(log n)^2))/(s-k)) - t*(log n-6*log (log n))) :
    f*log n ≤ 108*s*(u+error (log n) (deviationCost (log n))+10/log n)+108*log n := by
  let b := log n
  have b0 : 0 < b := by unfold b;linarith
  have b1 : 1 ≤ b := by unfold b;linarith
  have bl : 6*log b ≤ b/2 := by
    have h := logRoot b0
    have s1 := sq_sqrt b0.le
    change 2000 ≤ b at bp
    nlinarith [sq_nonneg (√b-24)]
  let τ := n/√(√b)
  let W := n*(k+(2*k/τ)^2)/2+2*τ*(k+f)
  let U := W + (s-k)*(5*n/b^2)
  have pos : 0 < U := by unfold U W τ;have := sub_pos.mpr ku;positivity
  have z := tangentScore np b0 ku pos
  have cap : W ≤ n*(k+deviationCost b*s)/2 := totalControl n b s k f np b1 sp sn kp.le ks fs
  have lim : b*(2*U/n-k) ≤ s*(b*deviationCost b+10/b) := by
    have c := mul_le_mul_of_nonneg_left cap (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) b0.le)
    unfold U
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left c b0.le,mul_pos kp np]
  have kt := mul_le_mul_of_nonneg_right ((le_div_iff₀ b0).mpr ks)
    (show 0 ≤ log b+log 2+1 by have := log_nonneg b1;have := log_nonneg (by norm_num : (1:ℝ)≤2);positivity)
  change s*(main n-u) ≤ (s-k)*log (U/(s-k))-t*(b-6*log b) at low
  change f*b ≤ 108*s*(u+error b (deviationCost b)+10/b)+108*b
  change (s-k)*log (U/(s-k)) ≤ s*main n + k*(log b+log 2+1) + b*(2*U/n-k) at z
  unfold error
  rw [show 1000*s/b = s*(1000/b) by ring] at kt
  linarith only [low,z,kt,lim,mul_le_mul_of_nonneg_left bl tp,mul_le_mul_of_nonneg_right round b0.le,
    show 0 ≤ s*(1/b) by positivity]
#print axioms smallTrunc
end KleinSwap.Entropy
