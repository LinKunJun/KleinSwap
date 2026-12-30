import RegDefs
import KleinPSD

namespace KleinSwap.Regularity
open Finset ClassicalInputs
variable {α : Type} [DecidableEq α] [Fintype α]
variable {P Q : α → Finset α} {k l : ℕ}

theorem box_proj (eq : Equi P k) (w : α → α → ℝ) : Box P (proj P w) := by
  intro x y u v hu hv
  simp only [proj,(eq x).2.2 u hu,(eq y).2.2 v hv]

theorem blockSum (eq : Equi P k) (f : α → ℝ) :
    ∑ x, f x = ∑ s ∈ blocks P, ∑ x ∈ s, f x := by
  have h := sum_fiberwise_of_maps_to (s:=univ) (t:=blocks P) (g:=P)
    (fun x hx => mem_image_of_mem P hx) f
  rw [←h]
  apply sum_congr rfl
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  rw [fiber eq]

theorem doubleBlock (eq : Equi P k) (f : α → α → ℝ) :
    (∑ x, ∑ y, f x y) =
     ∑ s ∈ blocks P, ∑ t ∈ blocks P, ∑ x ∈ s, ∑ y ∈ t, f x y := by
  rw [blockSum eq]
  apply sum_congr rfl
  intro s _
  rw [sum_comm (s:=blocks P) (t:=s)]
  exact sum_congr rfl fun x _ => blockSum eq (f x)

theorem cellIntegral (eq : Equi P k) (w : α → α → ℝ) (x y : α) :
    (∑ u ∈ P x, ∑ v ∈ P y, w u v) =
      ((P x).card:ℝ) * (P y).card * proj P w x y := by
  have px : (0:ℝ) < (P x).card := by exact_mod_cast card_pos.mpr ⟨x,(eq x).1⟩
  have py : (0:ℝ) < (P y).card := by exact_mod_cast card_pos.mpr ⟨y,(eq y).1⟩
  unfold proj
  rw [mul_div_cancel₀ _ (mul_pos px py).ne']

theorem test_proj (eq : Equi P k) (w : α → α → ℝ) {f : α → α → ℝ} (box : Box P f) :
    (∑ x, ∑ y, w x y * f x y) = ∑ x, ∑ y, proj P w x y * f x y := by
  rw [doubleBlock eq (fun x y => w x y*f x y),doubleBlock eq (fun x y => proj P w x y*f x y)]
  refine sum_congr rfl ?_
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  refine sum_congr rfl ?_
  intro t ht
  obtain ⟨y,_,rfl⟩ := mem_image.mp ht
  have a : (∑ u ∈ P x, ∑ v ∈ P y, w u v * f u v) =
      (∑ u ∈ P x, ∑ v ∈ P y, w u v) * f x y := by
    simp only [sum_mul]
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [box x y u v hu hv]
  have b : (∑ u ∈ P x, ∑ v ∈ P y, proj P w u v * f u v) =
      ∑ _u ∈ P x, ∑ _v ∈ P y, proj P w x y * f x y := by
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by
      rw [box x y u v hu hv,box_proj eq w x y u v hu hv]
  rw [a,b,cellIntegral eq]
  simp only [sum_const,nsmul_eq_mul]
  ring

theorem perpendicular (a b : α → α → ℝ) (h :
    (∑ x, ∑ y, a x y*b x y) = ∑ x, ∑ y, b x y * b x y) :
    normSq a = normSq b + normSq (fun x y => a x y - b x y) := by
  have e : normSq (fun x y => a x y - b x y) =
      normSq a + normSq b - 2 * (∑ x, ∑ y, a x y*b x y) := by
    simp only [normSq,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e,h]
  simp only [normSq,pow_two]
  ring

theorem pythagoras (ep : Equi P k) (eq : Equi Q l) (ref : Refines Q P)
    (w : α → α → ℝ) :
    normSq (proj Q w) = normSq (proj P w) + normSq (fun x y => proj Q w x y - proj P w x y) := by
  have b := box_proj ep w
  have f : Box Q (proj P w) := fun x y u v hu hv => b x y u v (ref x hu) (ref y hv)
  exact perpendicular _ _ ((test_proj eq w f).symm.trans (test_proj ep w b))

theorem norm_proj_le (ep : Equi P k) (w : α → α → ℝ) : normSq (proj P w) ≤ normSq w := by
  rw [perpendicular w (proj P w) (test_proj ep w (box_proj ep w))]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

#print axioms pythagoras
end KleinSwap.Regularity
