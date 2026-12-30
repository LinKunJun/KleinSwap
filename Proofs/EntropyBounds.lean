import EntropyCore
namespace KleinSwap.Entropy
open Real Finset

noncomputable def main (n : ℝ) := log n - log (log n) - 1 - log 2
noncomputable def price (n u e : ℝ) :=
  (1-u) * log (n * (u+e) / (2*(1-u)))
noncomputable def error (b e : ℝ) :=
  b*e + (1000/b)*(log b + log 2 + 1) + 1/b

theorem gap {x : ℝ} (xp : 0 < x) :
    log x - x ≤ -1 - (√x-1)^2 := by
  have p := sqrt_pos_of_pos xp
  have e := log_pow (√x) 2
  rw [sq_sqrt xp.le] at e
  norm_num at e
  linarith only [e,sq_sqrt xp.le,log_le_sub_one_of_pos p]

theorem scaledLog {b u e : ℝ} (bpos : 0 < b) (u0 : 0 ≤ u) (ep : 0 ≤ e)
    (p : 0 < u+e) : -u*log (u+e) ≤ u*log b + 1/b := by
  by_cases hu : u = 0
  · rw [hu]; simp [bpos.le]
  have up := lt_of_le_of_ne u0 (Ne.symm hu)
  have h := log_le_sub_one_of_pos (by positivity : 0 < (b*u)⁻¹)
  rw [log_inv,log_mul bpos.ne' up.ne'] at h
  have id : u*(b*u)⁻¹ = 1/b := by field_simp
  linarith only [id,mul_le_mul_of_nonneg_left h u0,
    mul_le_mul_of_nonneg_left (log_le_log up (show u ≤ u+e by linarith)) u0,u0]

theorem smallRemainder {u : ℝ} (hu : u < 1) : -(1-u)*log (1-u) ≤ u := by
  have p : 0 < 1-u := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at h
  have m := mul_le_mul_of_nonneg_left h p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne'] at m
  linarith

theorem entropyUpper {n u e : ℝ} (np : 0 < n) (b : 1 ≤ log n)
    (u0 : 0 ≤ u) (hu : u < 1) (mask : u ≤ 1000/log n)
    (ep : 0 ≤ e) (p : 0 < u+e) :
    price n u e ≤ main n + error (log n) e -
      (√(log n * (u+e))-1)^2 := by
  have bp : 0 < log n := by linarith
  have t : 0 < 1-u := by linarith
  have g := gap (mul_pos bp p)
  rw [log_mul bp.ne' p.ne'] at g
  unfold price main error
  rw [log_div (mul_pos np p).ne' (by positivity),log_mul np.ne' p.ne',
      log_mul (by norm_num : (2:ℝ) ≠ 0) t.ne']
  have z : 0 ≤ log (log n) + log 2 + 1 :=
    add_nonneg (add_nonneg (log_nonneg b) (log_nonneg (by norm_num))) zero_le_one
  linarith only [g,scaledLog bp u0 ep p,smallRemainder hu,mul_le_mul_of_nonneg_right mask z]

theorem hubFraction {n h : ℝ} (hn : 1 < n) (hh : 1 ≤ h) (bound : h ≤ n/(2*log n)) :
    1-1/log n ≤ (n-h)*(n-h-1)/(n*(n-1)) := by
  have np : 0 < n := by linarith
  have p := log_pos hn
  have le := (le_div_iff₀ (by positivity : 0 < 2*log n)).mp bound
  have c : 2*h ≤ n/log n := (le_div_iff₀ p).mpr (by linarith)
  apply (le_div_iff₀ (by nlinarith : 0 < n*(n-1))).mpr
  have e : (1/log n)*(n*(n-1)) = (n/log n)*(n-1) := by ring
  rw [sub_mul,e]
  linarith only [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hn.le), mul_nonneg
    (show 0 ≤ h by linarith) (sub_nonneg.mpr hh)]

theorem entropyLower {n h : ℝ} (hn : 1 < n) (b : 1 ≤ log n) (hh : 1 ≤ h)
    (upper : h ≤ n/(2*log n)) (lower : n/(2*log n) < h+1) :
    main n - 1/h ≤ ((n-h)*(n-h-1)/(n*(n-1)))*log h := by
  have np : 0 < n := by linarith
  have hp : 0 < h := by linarith
  have bp := log_pos hn
  have p : 0 < n/(2*log n) := by positivity
  have a := log_le_sub_one_of_pos (div_pos p hp)
  rw [log_div p.ne' hp.ne', log_div np.ne' (by positivity),
    log_mul (by norm_num : (2:ℝ) ≠ 0) bp.ne'] at a
  have er := (div_lt_div_of_pos_right lower hp)
  rw [add_div,div_self hp.ne'] at er
  have lh := log_le_log hp upper
  rw [log_div np.ne' (by positivity),log_mul (by norm_num : (2:ℝ) ≠ 0) bp.ne'] at lh
  have g : log h ≤ log n := by linarith [log_nonneg b,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have loss : (1/log n)*log h ≤ 1 := by
    rw [one_div,inv_mul_le_iff₀ bp];simpa
  unfold main
  linarith only [a,er,loss,mul_le_mul_of_nonneg_right (hubFraction hn hh upper) (log_nonneg hh)]

theorem omissionLoss {N W r : ℝ} (hr : 0 ≤ r) (g : r < N) (w : 0 < W) :
    (N-r)*log (W/(N-r)) - N*log (W/N) ≤ -r * log (W/N) + r := by
  have pn : 0 < N := by linarith
  have pr : 0 < N-r := by linarith
  have h := log_le_sub_one_of_pos (div_pos pn pr)
  rw [log_div pn.ne' pr.ne'] at h
  have m := mul_le_mul_of_nonneg_left h pr.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ pr.ne'] at m
  rw [log_div w.ne' pr.ne',log_div w.ne' pn.ne']
  linarith only [m]
#print axioms gap
#print axioms entropyUpper
#print axioms entropyLower
#print axioms omissionLoss
end KleinSwap.Entropy
