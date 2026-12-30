import MaskOrdered
namespace KleinSwap.Entropy
open Real Filter Topology

theorem maskNonneg {b : ℝ} (h : 1 ≤ b) : 0 ≤ maskError b := by
  have e := log_nonneg h
  have b0 : 0 < b := by linarith
  have d := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold maskError maskCharge error deviationCost
  positivity

theorem logRoot {b : ℝ} (h : 0 < b) : log b ≤ 2*√b := by
  have e := log_le_sub_one_of_pos (sqrt_pos_of_pos h)
  rw [log_sqrt h.le] at e
  linarith

theorem maskVanish : Tendsto maskError atTop (𝓝 0) := by
  have hl : Tendsto (fun b : ℝ => log b / b) atTop (𝓝 0) := by
    have hh : Tendsto (fun b : ℝ => 2 * (√b)⁻¹) atTop (𝓝 0) := by
      simpa using (Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul 2)
    refine squeeze_zero' ?_ ?_ hh
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with b h
      exact div_nonneg (log_nonneg h) (by linarith)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with b h
      apply (div_le_iff₀ h).mpr
      have e : 2 * (√b)⁻¹ * b = 2*√b := by
        rw [mul_assoc,inv_mul_eq_div,div_eq_iff (sqrt_pos_of_pos h).ne' |>.mpr (mul_self_sqrt h.le).symm]
      rw [e];exact logRoot h
  have r : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have q : Tendsto (fun b : ℝ => (√(√b))⁻¹) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop |>.inv_tendsto_atTop
  have joint := (q.const_mul 4008000).add ((hl.const_mul 3000).add (r.const_mul (1000*log 2+1005)))
  simp only [mul_zero,zero_add] at joint
  apply joint.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b h
  unfold maskError maskCharge error deviationCost
  field_simp
  ring

noncomputable def hubs (n : ℕ) := ⌊(n:ℝ)/(2*log n)⌋₊
theorem hubsGrow : Tendsto hubs atTop atTop := by
  have root : Tendsto (fun n : ℕ => √(n:ℝ)/4) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have h : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (eventually_ge_atTop (4*b))] with n hn
    linarith
  apply tendsto_nat_floor_atTop.comp (tendsto_atTop_mono' atTop _ root)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have np : (1:ℝ) < n := by exact_mod_cast hn
  have d := log_pos np
  apply (le_div_iff₀ (by positivity : 0 < 2*log n)).mpr
  linarith only [sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    mul_le_mul_of_nonneg_left (logRoot (by linarith : 0 < (n:ℝ))) (sqrt_nonneg (n:ℝ))]

noncomputable def slots (n : ℕ) := (n:ℝ)*(n-1)
theorem slotsGrow : Tendsto slots atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n h
  have l : (2:ℝ) ≤ n := by exact_mod_cast h
  unfold slots
  nlinarith

theorem trap (X : ℕ → ℝ)
    (low : ∀ᶠ n : ℕ in atTop, main n - 1/(hubs n:ℝ) ≤ X n)
    (high : ∀ᶠ n : ℕ in atTop, X n ≤ main n + maskError (log n) + log 2 / slots n) :
    Tendsto (fun n => X n - main n) atTop (𝓝 0) := by
  have lower : Tendsto (fun n : ℕ => -(1/(hubs n:ℝ))) atTop (𝓝 0) := by
    simpa [one_div] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hubsGrow).inv_tendsto_atTop.neg
  have upper : Tendsto (fun n : ℕ => maskError (log n) + log 2 / slots n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (maskVanish.comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).add
        (slotsGrow.inv_tendsto_atTop.const_mul (log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [low] with n h;linarith
  · filter_upwards [high] with n h;linarith
#print axioms trap
end KleinSwap.Entropy
