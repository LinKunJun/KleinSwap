import CutBridge
import KleinProjection

namespace KleinSwap.Regularity
open Finset KleinSwap.Support
variable {α : Type} [DecidableEq α] [Fintype α]
variable {P Q : α → Finset α} {k l : ℕ}

theorem dotComm (w f : α → α → ℝ) : dot w f = dot f w := by
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _)

theorem productTest {w : α → α → ℝ} {ε : ℝ}
    (h : ∀ s t, dot w (mask s t) ≤ ε)
    {f g : α → ℝ} (pf : Count.Box f) (pg : Count.Box g) :
    dot w (fun i j => f i*g j) ≤ ε := by
  classical
  have test : Count.Cut (fun _ : α => 1) w (fun _ _ => 0) ε := by
    intro s t
    simp only [pair,mean,one_mul,sub_zero]
    apply le_trans _ (h s.toFinset t.toFinset)
    apply le_of_eq
    unfold dot
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [Count.event,mask,hx,hy]
  have z := Count.cutFunctions (fun _ => zero_le_one) test pf pg
  rw [dotComm]
  simpa only [pair,mean,one_mul,sub_zero,dot] using z

noncomputable def portion (Q : α → Finset α) (s : Finset α) (i : α) : ℝ :=
  (∑ x ∈ Q i, if x ∈ s then (1:ℝ) else 0) / (Q i).card

theorem portionBox (eq : Equi Q l) (s : Finset α) : Count.Box (portion Q s) := by
  intro i
  have h : 0 < ((Q i).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,(eq i).1⟩
  unfold portion
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) h.le
  · rw [div_le_iff₀ h,one_mul]
    have t := sum_le_sum (s:=Q i) (fun x _ =>
      (show (if x ∈ s then (1:ℝ) else 0) ≤ 1 from by split <;> norm_num))
    simpa using t

theorem factored (Q : α → Finset α) (s t : Finset α) :
    proj Q (mask s t) = fun i j => portion Q s i * portion Q t j := by
  funext i j
  unfold proj portion
  rw [div_mul_div_comm]
  apply congrArg (fun z : ℝ => z / ((Q i).card * (Q j).card : ℝ))
  rw [sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [mask,hx,hy]

theorem dotSelfAdj (eq : Equi Q l) (f w : α → α → ℝ) :
    dot (proj Q w) f = dot w (proj Q f) := by
  calc
    _ = dot f (proj Q w) := dotComm _ _
    _ = dot (proj Q f) (proj Q w) := test_proj eq f (box_proj eq w)
    _ = dot (proj Q w) (proj Q f) := dotComm _ _
    _ = dot w (proj Q f) := (test_proj eq w (box_proj eq f)).symm

theorem dotSplit (ep : Equi P k) (eq : Equi Q l) (sub : Refines Q P)
    (w f : α → α → ℝ) :
    dot (diff Q w) f = dot (diff P w) f - dot (diff P w) (proj Q f) := by
  have b : Box Q (proj P w) :=
    fun x y u v hu hv => box_proj ep w x y u v (sub x hu) (sub y hv)
  have e : dot (proj P w) f = dot (proj P w) (proj Q f) := by
    rw [dotComm (proj P w) f,dotComm (proj P w) (proj Q f)]
    exact test_proj eq f b
  have expand (A : α → Finset α) (F : α → α → ℝ) :
      dot (diff A w) F = dot w F - dot (proj A w) F := by
    simp only [dot,diff,sub_mul,sum_sub_distrib]
  rw [expand,expand,expand,dotSelfAdj eq f w,e]
  ring

theorem cutRefine {w : α → α → ℝ} {η : ℝ}
    (ep : Equi P k) (eq : Equi Q l) (sub : Refines Q P)
    (h : CutOk P w η) : CutOk Q w (2*η) := by
  intro s t
  have bound : |dot (diff P w) (proj Q (mask s t))| ≤ η*(Fintype.card α:ℝ)^2 := by
    rw [factored]
    have pos := portionBox eq s
    have pos' := portionBox eq t
    apply abs_le.mpr
    constructor
    · have g (a b : Finset α) : dot (fun i j => -diff P w i j) (mask a b) ≤
          η*(Fintype.card α:ℝ)^2 := by
        have z := (neg_le_abs _).trans (h a b)
        simpa only [dot,neg_mul,sum_neg_distrib] using z
      have z := productTest g pos pos'
      rw [neg_le]
      simpa only [dot,neg_mul,sum_neg_distrib] using z
    · exact productTest (fun a b => (le_abs_self _).trans (h a b)) pos pos'
  rw [dotSplit ep eq sub]
  apply (abs_sub _ _).trans
  linarith only [bound,h s t]
#print axioms cutRefine
end KleinSwap.Regularity
