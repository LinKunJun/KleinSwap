import AnalysisBounds

namespace KleinSwap

def tower : ℕ → ℕ
  | 0 => 1
  | n+1 => 2^(tower n)

theorem tower_ge (n : ℕ) : n ≤ tower n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [tower]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih Nat.lt_two_pow_self)

def logStar (n : ℕ) : ℕ :=
  Nat.find (show ∃ i, n ≤ tower i from ⟨n,tower_ge n⟩)

theorem le_tower_logStar (n : ℕ) : n ≤ tower (logStar n) :=
  Nat.find_spec (show ∃ i, n ≤ tower i from ⟨n,tower_ge n⟩)

theorem logStar_le_of_le_tower {n i : ℕ} (h : n ≤ tower i) : logStar n ≤ i :=
  Nat.find_min' (show ∃ j, n ≤ tower j from ⟨n,tower_ge n⟩) h

theorem logStar_le (n : ℕ) : logStar n ≤ n :=
  logStar_le_of_le_tower (tower_ge _)

theorem logStar_mono {n s : ℕ} (h : n ≤ s) : logStar n ≤ logStar s :=
  logStar_le_of_le_tower (h.trans (le_tower_logStar _))

theorem logStar_pow2 (n : ℕ) : logStar (2^n) ≤ logStar n + 1 := by
  apply logStar_le_of_le_tower
  rw [tower]
  exact Nat.pow_le_pow_right (by decide) (le_tower_logStar _)

theorem double_le_pow (n : ℕ) : n+n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    have g : i < 2^i := Nat.lt_two_pow_self
    omega

theorem logStar_sq {n s : ℕ} (h : n ≤ s^2) : logStar n ≤ logStar s + 2 := by
  have z : s^2 ≤ 2^(2^s) := by
    calc
      s^2 ≤ (2^s)^2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2^(s+s) := by rw [sq,pow_add]
      _ ≤ 2^(2^s) := Nat.pow_le_pow_right (by decide) (double_le_pow _)
  have g := logStar_mono (h.trans z)
  have u := logStar_pow2 (2^s)
  have v := logStar_pow2 s
  omega
#print axioms logStar_sq
end KleinSwap
