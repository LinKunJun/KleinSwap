import GrowthBound

namespace KleinSwap.Growth
set_option maxRecDepth 8192

set_option maxHeartbeats 1600000 in
theorem closedForm (D C ρ : ℝ) (hd : 0 < D) (hc : 0 < C) (hp : 0 < ρ) :
    let T := 8*(D*C)*C^2/ρ^2
    let a := ρ^2/(4*T^2)
    let b := (ρ^2/(4*T))^2 / (4*C^2/a)
    let u := ρ^2/C^2
    b^4*u^5*(a/2)^16 = 1 / (2^224 * D^48) * (ρ/C)^162 := by
  dsimp only
  field_simp
  ring

noncomputable def threshold (D C ρ : ℝ) :=
  1 / (2^224 * D^48) * (ρ/C)^162

theorem threshold_pos {D C ρ : ℝ} (hd : 0 < D) (hc : 0 < C) (hp : 0 < ρ) :
    0 < threshold D C ρ := by unfold threshold; positivity

theorem factorBound {x : ℝ} {u r : ℕ} (hu : 0 < u) (hx : 1 ≤ x) (hr : x ≤ r) :
    24 * (2^224 * (u:ℝ)^48) * x^162 ≤ (budget r u : ℝ) := by
  have p : (1:ℝ) ≤ u := by exact_mod_cast hu
  have pos : 0 < x := by linarith
  have pr := hx.trans hr
  have e : (24:ℝ) * 2^224 ≤ 2^256 := by norm_num
  have a := pow_le_pow_right₀ p (by decide : 48 ≤ 256)
  have b := (pow_le_pow_left₀ pos.le hr 162).trans (pow_le_pow_right₀ pr (by decide : 162 ≤ 256))
  rw [budget,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_pow,←mul_assoc 24]
  exact mul_le_mul (mul_le_mul e a (by positivity) (by positivity)) b (by positivity) (by positivity)

theorem ceil_pos {C ρ : ℝ} (hc : 1 ≤ C) (hp : 0 < ρ) (h1 : ρ ≤ 1) :
    0 < ⌈C/ρ⌉₊ := Nat.ceil_pos.mpr (div_pos (by linarith) hp)

theorem thresholdBudget {C ρ : ℝ} (hc : 1 ≤ C) (hp : 0 < ρ) (h1 : ρ ≤ 1) (i : ℕ) :
    24 ≤ (B ⌈C/ρ⌉₊ i:ℝ) * threshold (d ⌈C/ρ⌉₊ i) C ρ := by
  have pc : 0 < C := by linarith
  have hx := (one_le_div hp).mpr (h1.trans hc)
  have hd := d_pos (ceil_pos hc hp h1) i
  have e := factorBound hd hx (Nat.le_ceil (C/ρ))
  let D := d ⌈C/ρ⌉₊ i
  have pt := threshold_pos (D := (D:ℝ)) (Nat.cast_pos.mpr hd) pc hp
  have id : (24 * (2^224 * (D:ℝ)^48) * (C/ρ)^162) * threshold D C ρ = 24 := by
    have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
    unfold threshold
    field_simp
  exact id.ge.trans (mul_le_mul_of_nonneg_right e pt.le)

theorem etaBound {C ρ : ℝ} (hc : 1 ≤ C) (hp : 0 < ρ) (h1 : ρ ≤ 1) (i : ℕ) :
    2 * eta ⌈C/ρ⌉₊ i ≤ threshold (d ⌈C/ρ⌉₊ i) C ρ / 12 := by
  have bp : 0 < (B ⌈C/ρ⌉₊ i:ℝ) := Nat.cast_pos.mpr (B_pos (ceil_pos hc hp h1) i)
  rw [eta,←mul_div_assoc]
  apply (div_le_iff₀ bp).mpr
  linarith only [thresholdBudget hc hp h1 i]

theorem endBound {C ρ : ℝ} (hc : 1 ≤ C) (hp : 0 < ρ) (h1 : ρ ≤ 1) {i s : ℕ}
    (hi : i ≤ 1 + ⌈8*(C/ρ)^2⌉₊)
    (hs : (s:ℝ)*threshold (d ⌈C/ρ⌉₊ i) C ρ ≤ 12) :
    (logStar s:ℝ) ≤ 1024*(C/ρ)^2 := by
  have hx := (one_le_div hp).mpr (h1.trans hc)
  have hd := d_pos (ceil_pos hc hp h1) i
  have pt := threshold_pos (D := (d ⌈C/ρ⌉₊ i:ℝ)) (Nat.cast_pos.mpr hd) (by linarith : 0 < C) hp
  have cmp := le_of_mul_le_mul_right (hs.trans ((by norm_num : (12:ℝ) ≤ 24).trans
    (thresholdBudget hc hp h1 i))) pt
  exact cost_real hx hi (Nat.cast_le.mp cmp)
#print axioms closedForm
#print axioms etaBound
#print axioms endBound
end KleinSwap.Growth
