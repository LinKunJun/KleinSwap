import EntropyBounds
namespace KleinSwap.Entropy
open Finset Real
variable {I X : Type} [Fintype I] [DecidableEq I]

noncomputable def maskCharge (b : ℝ) := (1000*log b + 2) / b

/-- Sparse mask counting by the weighted power set rather than binomial tails.
Ambient universe allowed to include all diagonal pairs. -/
theorem maskCountSmall (s b : ℝ) (sz : (Fintype.card I:ℝ) ≤ 2*s) (bp : 1 ≤ b) :
    (((univ : Finset I).powerset.filter fun t => (t.card:ℝ) ≤ 1000*s/b).card:ℝ)
      ≤ exp (s*maskCharge b) := by
  classical
  let F := (univ : Finset I).powerset.filter fun t => (t.card:ℝ) ≤ 1000*s/b
  have pos : 0 < b := by linarith
  have pay (t : Finset I) (ht : t ∈ F) :
      exp (-(1000*s/b)*log b) ≤ b⁻¹^t.card := by
    have h := mul_le_mul_of_nonneg_right (mem_filter.mp ht).2 (log_nonneg bp)
    apply (le_trans (b:=exp (t.card * log (b⁻¹))))
    · rw [log_inv,exp_le_exp]; linarith
    · rw [exp_natCast_mul,exp_log (inv_pos.mpr pos)]
  have low := sum_le_sum pay
  rw [sum_const,nsmul_eq_mul] at low
  have bound : ∑ t ∈ F, b⁻¹^t.card ≤ (1+b⁻¹)^(Fintype.card I) := by
    have h := prod_one_add (s:=(univ : Finset I)) (f:=fun _ => b⁻¹)
    simp only [Finset.prod_const,card_univ] at h
    rw [h]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have a : 1+b⁻¹ ≤ exp b⁻¹ := by linarith [add_one_le_exp b⁻¹]
  have h := (low.trans bound).trans (pow_le_pow_left₀ (by positivity) a _)
  rw [← exp_natCast_mul] at h
  apply le_of_mul_le_mul_right _ (exp_pos (-(1000*s/b)*log b))
  rw [←exp_add]
  apply h.trans
  rw [exp_le_exp]
  unfold maskCharge
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right sz (inv_pos.mpr pos).le]

theorem across (A : Finset X) (M N : X → Finset I) (s b cost : ℝ)
    (sz : (Fintype.card I:ℝ) ≤ 2*s) (bp : 1 ≤ b)
    (small : ∀ x ∈ A, ((M x).card:ℝ) ≤ 1000*s/b ∧ ((N x).card:ℝ) ≤ 1000*s/b)
    (fixed : ∀ E F, let B := A.filter (fun x => (M x,N x)=(E,F))
      B.Nonempty → log (B.card:ℝ) ≤ cost) :
    (A.card:ℝ) ≤ exp (cost + 2*s*maskCharge b) := by
  classical
  let D := (univ : Finset I).powerset.filter fun t => (t.card:ℝ) ≤ 1000*s/b
  let tag := fun x => (M x,N x)
  have ht : Set.MapsTo tag ↑A ↑(D ×ˢ D) := by
    intro x hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(small x hx).1⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(small x hx).2⟩⟩
  have one (k : Finset I × Finset I) (_ : k ∈ D ×ˢ D) :
      ((A.filter (fun x => tag x = k)).card:ℝ) ≤ exp cost := by
    by_cases ne : (A.filter (fun x => tag x = k)).Nonempty
    · exact (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr ne))).mp (fixed k.1 k.2 ne)
    · simp [not_nonempty_iff_eq_empty.mp ne,exp_pos,exp_pos cost |>.le]
  have h := sum_le_sum one
  rw [←Nat.cast_sum,←card_eq_sum_card_fiberwise ht,sum_const,card_product,nsmul_eq_mul,
    Nat.cast_mul] at h
  have d := maskCountSmall s b sz bp
  apply h.trans
  rw [exp_add,show 2*s*maskCharge b = s*maskCharge b+s*maskCharge b by ring,exp_add,mul_comm _ (exp cost)]
  exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) d) (exp_pos _).le
#print axioms across
end KleinSwap.Entropy
