import KleinPSD
import RegDefs

namespace KleinSwap.Support
open ClassicalInputs Finset
variable {I : Type} [Fintype I]

structure Projected (m : I → ℝ) (B D Q V : Fin 3 → I → I → ℝ) (ρ C H : ℝ) : Prop where
  pm : ∀ x, 0 ≤ m x
  unit : ∑ x, m x = 1
  pb : ∀ j x y, 0 ≤ B j x y
  upper : ∀ j x y, B j x y ≤ H
  coarse : ∀ j, PSD (fun x y => B j x y - ρ)
  fine : ∀ j, PSD (fun x y => D j x y - ρ)
  pd : ∀ j x y, 0 ≤ D j x y
  pq : ∀ j x y, 0 ≤ Q j x y
  pv : ∀ j x y, 0 ≤ V j x y ∧ V j x y ≤ 1
  sym : ∀ j x y, V j x y = V j y x
  ort : ∀ j k, pair m (fun x y => B j x y*D k x y) = pair m (fun x y => B j x y * B k x y)
  cs : ∀ j x y, (D j x y)^2 ≤ Q j x y * V j x y
  budget : ∀ j, pair m (Q j) ≤ C^2
  err : pair m (fun x y => (D 0 x y-B 0 x y)^2+(D 1 x y-B 1 x y)^2) ≤ ρ^2/4
end KleinSwap.Support
