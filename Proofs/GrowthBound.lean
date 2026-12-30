import TowerGrowth

namespace KleinSwap.Growth

theorem mul_cost {u v b : ℕ} (hu : logStar u ≤ b) (hv : logStar v ≤ b) :
    logStar (u*v) ≤ b+2 := by
  rcases le_total u v with h|h
  · have g := logStar_sq (n := u*v) (s:=v) (by rw [sq];exact Nat.mul_le_mul_right v h)
    exact g.trans (Nat.add_le_add_right hv _)
  · have g := logStar_sq (n := u*v) (s:=u) (by rw [sq];exact Nat.mul_le_mul_left u h)
    exact g.trans (Nat.add_le_add_right hu _)

theorem pow_cost {u v b : ℕ} (hu : logStar u ≤ b) (hv : logStar v ≤ b) :
    logStar (u^v) ≤ b+3 := by
  have g : u^v ≤ 2^(u*v) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  exact (logStar_mono g).trans ((logStar_pow2 _).trans
    (Nat.add_le_add_right (mul_cost hu hv) 1))

theorem budget_cost {r u b : ℕ} (hb : 256+r ≤ b) (hu : logStar u ≤ b) :
    logStar (budget r u) ≤ b+7 := by
  have two : logStar 2 ≤ b := (logStar_le _).trans (by omega)
  have rle : logStar r ≤ b+2 := (logStar_le _).trans (by omega)
  have e : logStar 256 ≤ b+4 := (logStar_le _).trans (by omega)
  exact pow_cost (mul_cost (mul_cost two hu) rle) e

theorem step_cost {r u b : ℕ} (hb : 256+r ≤ b) (hu : logStar u ≤ b) :
    logStar (step r u) ≤ b+32 := by
  let q := budget r u
  have h : logStar q ≤ b+7 := budget_cost hb hu
  have h2 : logStar 2 ≤ b+7 := (logStar_le _).trans (by omega)
  have h4 : logStar 4 ≤ b+7 := (logStar_le _).trans (by omega)
  have h13 : logStar 13 ≤ b+10 := (logStar_le _).trans (by omega)
  have h2' : logStar 2 ≤ b+12 := h2.trans (by omega)
  have base : logStar (4*q) ≤ b+14 := (mul_cost h4 h).trans (by omega)
  have exponent : logStar (2*(13*q^2)) ≤ b+14 :=
    mul_cost h2' (mul_cost h13 (pow_cost h h2))
  exact (mul_cost (hu.trans (show b ≤ b+17 by omega)) (pow_cost base exponent)).trans
    (by omega)

theorem stage_cost (r i : ℕ) : logStar (d r i) ≤ 256+r+32*i := by
  induction i with
  | zero =>
    rw [d_zero]
    exact (logStar_le _).trans (by omega)
  | succ i ih =>
    rw [d]
    exact (step_cost (r:=r) (by omega) ih).trans (by omega)

theorem count_cost {s r i : ℕ} (h : s ≤ B r i) :
    logStar s ≤ 256+r+32*i+7 :=
  (logStar_mono h).trans (budget_cost (by omega) (stage_cost r i))

theorem cost_real {s i : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hi : i ≤ 1 + ⌈8*x^2⌉₊) (hs : s ≤ B ⌈x⌉₊ i) :
    (logStar s:ℝ) ≤ 1024*x^2 := by
  have c := count_cost hs
  have g : (logStar s:ℝ) ≤ 256 + (⌈x⌉₊:ℝ) + 32*(i:ℝ) + 7 := by exact_mod_cast c
  have t : (i:ℝ) ≤ 1 + (⌈8*x^2⌉₊:ℝ) := by exact_mod_cast hi
  have k := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have l := Nat.ceil_lt_add_one (show 0 ≤ 8*x^2 by positivity)
  nlinarith
#print axioms cost_real
end KleinSwap.Growth
