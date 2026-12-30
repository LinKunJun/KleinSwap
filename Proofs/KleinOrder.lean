import KleinCount

namespace KleinSwap.Count
open KleinSwap.Support Finset
variable {I : Type} [Fintype I]

theorem reorder (m : I → ℝ) (F X Y Z : I → I → ℝ) (a b u : ℝ)
    (pos : ∀ i, 0 ≤ m i) (pa : 0 ≤ a) (pb : 0 ≤ b) (pu : 0 ≤ u)
    (bin : ∀ x y, F x y = 0 ∨ F x y = 1) (area : a/2 ≤ pair m F)
    (px : ∀ x y, 0 ≤ X x y) (py : ∀ x y, 0 ≤ Y x y) (pz : ∀ x y, 0 ≤ Z x y)
    (sx : ∀ x y, X x y = X y x) (sy : ∀ x y, Y x y = Y y x)
    (floor : ∀ x y, F x y = 1 → b ≤ X x y ∧ b ≤ Y x y)
    (tests : u^5 * (pair m F)^16 ≤
      pair m (fun x z => Z x z * pair m (fun y t => Z y t *
        ((F x y * F z y) * (F x t * F z t))))) :
    b^4 * u^5 * (a/2)^16 ≤ Density m X X Y Y Z Z := by
  have pf (x y : I) : 0 ≤ F x y := by rcases bin x y with e|e <;> simp [e]
  have fx (x y : I) : b * F x y ≤ X x y := by
    rcases bin x y with e|e
    · rw [e,mul_zero]; exact px x y
    · rw [e,mul_one]; exact (floor x y e).1
  have fy (x y : I) : b * F x y ≤ Y x y := by
    rcases bin x y with e|e
    · rw [e,mul_zero]; exact py x y
    · rw [e,mul_one]; exact (floor x y e).2
  have cell (x z y t : I) :
      b^4 * (Z x z * (Z y t * ((F x y * F z y) * (F x t * F z t)))) ≤
      X x y * X t z * Y x t * Y y z * Z x z * Z y t := by
    rw [sx t z, sy y z]
    have step : (b*F x y) * (b*F z t) * (b*F x t) * (b*F z y) ≤
        X x y * X z t * Y x t * Y z y := by
      have left := mul_le_mul (fx x y) (fx z t) (mul_nonneg pb (pf z t)) (px x y)
      have mid := mul_le_mul left (fy x t) (mul_nonneg pb (pf x t))
        (mul_nonneg (px x y) (px z t))
      exact mul_le_mul mid (fy z y) (mul_nonneg pb (pf z y))
        (mul_nonneg (mul_nonneg (px x y) (px z t)) (py x t))
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step (pz x z)) (pz y t)]
  have lo := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ a/2) area 16) (pow_nonneg pu 5)).trans tests
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left lo (pow_nonneg pb 4)).trans
  have bound := mono pos (fun x => mono pos (fun z => mono pos (fun y => mono pos (cell x z y))))
  unfold Density
  rw [quad34,quad23]
  simp only [quad,pair,scale] at bound ⊢
  exact bound
#print axioms reorder
end KleinSwap.Count
