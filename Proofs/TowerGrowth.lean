import KleinTower

namespace KleinSwap.Growth

def budget (r u : ℕ) : ℕ := (2 * u * r)^256

def step (r u : ℕ) : ℕ :=
  u * (4 * budget r u) ^ (2 * (13 * budget r u ^ 2))

def d (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => step r (d r i)

def B (r i : ℕ) := budget r (d r i)
def L (r i : ℕ) := 4 * B r i
def m (r i : ℕ) := 13 * B r i ^ 2
noncomputable def eta (r i : ℕ) : ℝ := 1 / (B r i : ℝ)
def k (r s N i : ℕ) := s * (d r N / d r (min i N))

theorem d_zero (r : ℕ) : d r 0 = 1 := rfl

theorem d_succ (r i : ℕ) :
    d r (i+1) = d r i * L r i ^ (2*m r i) := rfl

theorem d_pos {r : ℕ} (hr : 0 < r) (i : ℕ) : 0 < d r i := by
  induction i with
  | zero => rw [d_zero]; decide
  | succ i hi =>
    rw [d_succ]
    apply Nat.mul_pos hi
    unfold L B budget
    positivity

theorem B_pos {r : ℕ} (hr : 0 < r) (i : ℕ) : 0 < B r i := by
  have h := d_pos hr i
  unfold B budget
  positivity

theorem L_pos {r : ℕ} (hr : 0 < r) (i : ℕ) : 0 < L r i :=
  Nat.mul_pos (by decide) (B_pos hr i)

theorem eta_pos {r : ℕ} (hr : 0 < r) (i : ℕ) : 0 < eta r i :=
  one_div_pos.mpr (Nat.cast_pos.mpr (B_pos hr i))

theorem L_ok {r : ℕ} (hr : 0 < r) (i : ℕ) : 4 ≤ eta r i * L r i := by
  have h : (0:ℝ) < B r i := Nat.cast_pos.mpr (B_pos hr i)
  unfold eta L
  push_cast
  apply le_of_eq
  field_simp

theorem m_ok {r : ℕ} (hr : 0 < r) (i : ℕ) : 12 < (m r i:ℝ) * eta r i ^ 2 := by
  have h : (0:ℝ) < B r i := Nat.cast_pos.mpr (B_pos hr i)
  unfold eta m
  push_cast
  field_simp
  norm_num

theorem d_dvd {r i j : ℕ} (h : i ≤ j) : d r i ∣ d r j := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih =>
    rw [d_succ]
    exact dvd_mul_of_dvd_left ih _

theorem k_zero (r s N : ℕ) : k r s N 0 = s * d r N := by
  simp [k,d_zero]

theorem k_pos {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (N i : ℕ) :
    0 < k r s N i := by
  apply Nat.mul_pos hs
  exact Nat.div_pos (Nat.le_of_dvd (d_pos hr N) (d_dvd (min_le_right _ _))) (d_pos hr _)

theorem k_prod {r : ℕ} (hr : 0 < r) (s : ℕ) {i N : ℕ} (hi : i ≤ N) :
    d r i * k r s N i = s * d r N := by
  rw [k,min_eq_left hi,mul_left_comm,Nat.mul_div_cancel' (d_dvd hi)]

theorem k_step {r : ℕ} (hr : 0 < r) (s : ℕ) {i N : ℕ} (hi : i < N) :
    k r s N i = k r s N (i+1) * L r i ^ (2*m r i) := by
  apply Nat.eq_of_mul_eq_mul_left (d_pos hr i)
  rw [k_prod hr s hi.le, mul_comm (k _ _ _ _),←mul_assoc,←d_succ,k_prod hr s hi]

#print axioms k_step
#print axioms m_ok
end KleinSwap.Growth
