import KleinProjection
import BridgeDefs

namespace KleinSwap.Regularity
open Finset ClassicalInputs KleinSwap.Support
variable {α : Type} [DecidableEq α] [Fintype α]
variable {P Q : α → Finset α} {k l : ℕ}

omit [DecidableEq α] [Fintype α] in
theorem denom (ep : Equi P k) (x y : α) :
    (0:ℝ) < (P x).card * ((P y).card : ℝ) := by
  have px : (0:ℝ) < (P x).card := by exact_mod_cast card_pos.mpr ⟨x,(ep x).1⟩
  have py : (0:ℝ) < (P y).card := by exact_mod_cast card_pos.mpr ⟨y,(ep y).1⟩
  exact mul_pos px py

omit [DecidableEq α] [Fintype α] in
theorem nonneg_proj {P : α → Finset α} {f : α → α → ℝ}
    (hf : ∀ x y, 0 ≤ f x y) (x y : α) : 0 ≤ proj P f x y :=
  div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => hf u v) (by positivity)

omit [DecidableEq α] [Fintype α] in
theorem unit_proj (ep : Equi P k) {f : α → α → ℝ}
    (hf : ∀ x y, f x y ≤ 1) (x y : α) : proj P f x y ≤ 1 := by
  apply (div_le_iff₀ (denom ep x y)).mpr
  have h : (∑ u ∈ P x, ∑ v ∈ P y, f u v) ≤ ∑ _u ∈ P x, ∑ _v ∈ P y, (1:ℝ) :=
    sum_le_sum (fun u _ => sum_le_sum fun v _ => hf u v)
  simpa [sum_const,nsmul_eq_mul] using h

omit [DecidableEq α] [Fintype α] in
theorem sym_proj (P : α → Finset α) {f : α → α → ℝ}
    (hf : ∀ x y, f x y = f y x) (x y : α) : proj P f x y = proj P f y x := by
  unfold proj
  rw [sum_comm,mul_comm ((P x).card:ℝ)]
  congr 1
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hf v u

theorem adjoint (ep : Equi P k) (w f : α → α → ℝ) :
    (∑ x, ∑ y, f x y * proj P w x y) = ∑ x, ∑ y, proj P f x y * w x y := by
  rw [test_proj ep f (box_proj ep w)]
  have h := test_proj ep w (box_proj ep f)
  simpa only [mul_comm] using h.symm

theorem psd_proj (ep : Equi P k) {w : α → α → ℝ} {ρ : ℝ}
    (ps : PSD (fun x y => w x y - ρ)) : PSD (fun x y => proj P w x y - ρ) := by
  let z := fun x y => w x y - ρ
  have eq (x y) : proj P w x y - ρ = proj P z x y := by
    unfold proj z
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div]
    rw [← mul_assoc,mul_div_cancel_left₀ _ (denom ep x y).ne']
  simp_rw [eq]
  refine ⟨sym_proj P ps.1,?_⟩
  intro f
  let g := fun x => (∑ i ∈ P x, f i) / ((P x).card:ℝ)
  have row (x y) : proj P (fun i j => f i * f j) x y = g x * g y := by
    unfold proj g
    rw [div_mul_div_comm]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
  rw [adjoint ep z (fun i j => f i * f j)]
  simp_rw [row]
  exact ps.2 g

theorem proj_bound (ep : Equi P k) {C : ℝ} (pc : 0 ≤ C) {f : α → α → ℝ}
    (size : normSq f ≤ (Fintype.card α:ℝ)^2*C^2) (x y : α) :
    proj P f x y ≤ ((blocks P).card:ℝ) * C := by
  have pos : 0 < (k:ℝ) := by
    exact_mod_cast ((ep x).2.1 ▸ card_pos.mpr (show (P x).Nonempty from ⟨x,(ep x).1⟩) : 0 < k)
  have lower : (∑ u ∈ P x, ∑ v ∈ P y, (proj P f u v)^2) ≤ normSq (proj P f) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (P x))
      (f:=fun u => ∑ v, (proj P f u v)^2) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ (P y))
      (fun _ _ _ => sq_nonneg _)
  have cell : (∑ u ∈ P x, ∑ v ∈ P y, (proj P f u v)^2) =
      ∑ _u ∈ P x, ∑ _v ∈ P y, (proj P f x y)^2 := by
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [box_proj ep f x y u v hu hv]
  have est := lower.trans ((norm_proj_le ep f).trans size)
  rw [cell,←cardBlocks ep] at est
  simp only [sum_const,nsmul_eq_mul,(ep x).2.1,(ep y).2.1,Nat.cast_mul] at est
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  linarith only [est]

#print axioms psd_proj
#print axioms proj_bound
end KleinSwap.Regularity

namespace KleinSwap.Regularity
open Finset ClassicalInputs KleinSwap.Support
variable {α : Type} [DecidableEq α] [Fintype α]
variable {P Q : α → Finset α} {k l : ℕ}

omit [DecidableEq α] [Fintype α] in
theorem cell_cs (P : α → Finset α) {G : α → α → ℝ} (nn : ∀ x y, 0 ≤ G x y) (x y : α) :
    proj P G x y ^ 2 ≤ proj P (fun u v => (G u v)^2) x y *
      proj P (fun u v => if 0 < G u v then 1 else 0) x y := by
  let W := fun i j => if 0 < G i j then (1:ℝ) else 0
  have sq (u v) : (W u v)^2 = W u v := by unfold W; split <;> norm_num
  have id (u v) : G u v * W u v = G u v := by
    unfold W
    split
    · rw [mul_one]
    · rename_i h
      rw [le_antisymm (le_of_not_gt h) (nn u v),zero_mul]
  have cs := sum_mul_sq_le_sq_mul_sq (P x ×ˢ P y)
    (fun a => G a.1 a.2) (fun a => W a.1 a.2)
  simp only [sum_product,id,sq] at cs
  unfold proj
  rw [div_pow,div_mul_div_comm,pow_two ((#(P x):ℝ)*#(P y))]
  exact div_le_div_of_nonneg_right cs (by positivity)

omit [DecidableEq α] in
theorem pairUniform (_np : 0 < (Fintype.card α:ℝ)) (w : α → α → ℝ) :
    pair (fun _ : α => (Fintype.card α:ℝ)⁻¹) w =
    (∑ x, ∑ y, w x y) / (Fintype.card α:ℝ)^2 := by
  unfold pair mean
  simp only [←mul_sum, ←mul_assoc,div_eq_mul_inv,pow_two]
  ring

theorem orth_proj (ep : Equi P k) (eq : Equi Q l) (ref : Refines Q P)
    (w v : α → α → ℝ) :
    (∑ x, ∑ y, proj P w x y*proj Q v x y) =
       ∑ x, ∑ y, proj P w x y * proj P v x y := by
  have b := box_proj ep w
  have f : Box Q (proj P w) := fun x y u z hu hz => b x y u z (ref x hu) (ref y hz)
  simpa only [mul_comm] using (test_proj eq v f).symm.trans (test_proj ep v b)

theorem projected (G : Fin 3 → α → α → ℝ) (ρ C : ℝ)
    (ep : Equi P k) (eq : Equi Q l) (ref : Refines Q P)
    (np : 0 < (Fintype.card α:ℝ)) (pc : 0 ≤ C) (pos : ∀ j x y, 0 ≤ G j x y)
    (psd : ∀ j, PSD (fun x y => G j x y - ρ))
    (size : ∀ j, normSq (G j) ≤ (Fintype.card α:ℝ)^2*C^2)
    (err : normSq (fun x y => proj Q (G 0) x y - proj P (G 0) x y) +
      normSq (fun x y => proj Q (G 1) x y - proj P (G 1) x y) ≤
      (Fintype.card α:ℝ)^2*(ρ^2/4)) :
    Projected (fun _ : α => (Fintype.card α:ℝ)⁻¹)
      (fun j => proj P (G j)) (fun j => proj Q (G j))
      (fun j => proj Q (fun x y => (G j x y)^2))
      (fun j => proj Q (fun x y => if 0 < G j x y then 1 else 0))
      ρ C ((blocks P).card * C) := by
  constructor
  · intro i; positivity
  · rw [sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel₀ np.ne']
  · intro j; exact nonneg_proj (pos j)
  · intro j; exact proj_bound ep pc (size j)
  · intro j; exact psd_proj ep (psd j)
  · intro j; exact psd_proj eq (psd j)
  · intro j; exact nonneg_proj (pos j)
  · intro j; exact nonneg_proj (fun x y => sq_nonneg (G j x y))
  · intro j x y
    exact ⟨nonneg_proj (P:=Q) (f:=fun x y => if 0 < G j x y then 1 else 0)
      (fun x y => by split <;> norm_num) x y,
      unit_proj eq (fun x y => by split <;> norm_num) x y⟩
  · intro j
    apply sym_proj
    intro x y
    have h : G j x y = G j y x := by linarith only [(psd j).1 x y]
    rw [h]
  · intro j k
    rw [pairUniform np,pairUniform np,orth_proj ep eq ref]
  · intro j; exact cell_cs Q (pos j)
  · intro j
    have h := test_proj eq (fun x y => (G j x y)^2) (f:=fun _ _ => 1) (by
      intro _ _ _ _ _ _; rfl)
    simp only [mul_one] at h
    rw [pairUniform np,←h]
    apply (div_le_iff₀ (pow_pos np 2)).mpr
    rw [mul_comm]
    exact size j
  · rw [pairUniform np]
    apply (div_le_iff₀ (pow_pos np 2)).mpr
    rw [mul_comm]
    simp only [sum_add_distrib]
    exact err

#print axioms projected
end KleinSwap.Regularity
