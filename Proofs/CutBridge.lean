import Regularity
import KleinCount

namespace KleinSwap.Regularity
open KleinSwap.Support Finset
variable {α : Type} [DecidableEq α] [Fintype α]

theorem cutBridge {P : α → Finset α} {w : α → α → ℝ} {η : ℝ}
    (hn : 0 < (Fintype.card α : ℝ)) (h : CutOk P w η) :
    Count.Cut (fun _ : α => (Fintype.card α:ℝ)⁻¹) (proj P w) w η := by
  classical
  intro S T
  let A := S.toFinset
  let B := T.toFinset
  let n := (Fintype.card α:ℝ)
  have e (x y : α) :
      n⁻¹ * (n⁻¹ * (Count.event S x * Count.event T y * (proj P w x y - w x y))) =
      -(diff P w x y * mask A B x y) / n^2 := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;>
      simp [A,B,mask,Count.event,diff,hx,hy] <;> ring
  change pair (fun _ => n⁻¹) _ ≤ η
  simp only [pair,mean,mul_sum,e]
  have cl : (∑ x, ∑ y, -(diff P w x y * mask A B x y) / n^2) =
      -(dot (diff P w) (mask A B)) / n^2 := by
    simp only [dot,div_eq_mul_inv,←sum_mul,sum_neg_distrib]
  rw [cl]
  apply (div_le_iff₀ (pow_pos hn 2)).mpr
  exact (neg_le_abs _).trans (h A B)

omit [DecidableEq α] [Fintype α] in
theorem cloneFibers {I : Type} [DecidableEq I] [Fintype I] {b : ℕ}
    (hi : 0 < (Fintype.card I : ℝ)) (hb : 0 < b) (x : I × Fin b) :
    mean (fun _ : I × Fin b => (Fintype.card (I × Fin b) : ℝ)⁻¹)
      (Count.collide Prod.fst x) = 1 / (Fintype.card I : ℝ) := by
  classical
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [mean,Fintype.sum_prod_type]
  simp [Count.collide, Fintype.card_prod, mul_ite,←ite_mul]
  <;> field_simp
#print axioms cutBridge
#print axioms cloneFibers
end KleinSwap.Regularity
