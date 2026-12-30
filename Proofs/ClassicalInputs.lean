import AnalysisBounds

namespace ClassicalInputs

def PSD {I : Type} [Fintype I] (A : I → I → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧
  ∀ f : I → ℝ, 0 ≤ ∑ i, ∑ j, f i * f j * A i j

end ClassicalInputs
