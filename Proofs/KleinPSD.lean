import SchurProof
import KleinSupport

namespace KleinSwap.Support
open ClassicalInputs Finset
variable {I : Type} [Fintype I]

theorem coarseOverlap (m : I → ℝ) (unit : ∑ i, m i = 1) (A B : I → I → ℝ) (ρ : ℝ)
    (hp : 0 ≤ ρ) (ha : PSD (fun i j => A i j - ρ))
    (hb : PSD (fun i j => B i j - ρ)) :
    ρ^2 ≤ pair m (fun i j => A i j * B i j) := by
  have x := ha.2 m
  have y := hb.2 m
  have z := (schurProved _ _ ha hb).2 m
  have mass : ∑ i, ∑ j, m i * m j * ρ^2 = ρ^2 := by
    simp only [← sum_mul, ← mul_sum, unit, mul_one, one_mul]
  have e :
      pair m (fun i j => A i j * B i j) =
      (∑ i, ∑ j, m i * m j * ρ^2) +
      ρ * (∑ i, ∑ j, m i * m j * (A i j - ρ)) +
      ρ * (∑ i, ∑ j, m i * m j * (B i j - ρ)) +
      ∑ i, ∑ j, m i * m j * ((A i j - ρ) * (B i j - ρ)) := by
    simp only [pair,mean,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => sum_congr rfl fun j _ => by ring)
  rw [e,mass]
  linarith only [mul_nonneg hp x,mul_nonneg hp y,z]

#print axioms coarseOverlap
end KleinSwap.Support
