import EntropyTangent
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]

theorem turnsLimit (D : V → V → ℝ) (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (ε : ℝ) (pe : 0 < ε) (small : ε ≤ 1/2)
    (pn : 0 < (Fintype.card V:ℝ))
    (sparse : vol D ≤ ε^6*(Fintype.card V:ℝ)^2) :
    turns D ≤ (1/2+ε)*(Fintype.card V:ℝ)*vol D := by
  classical
  let n := (Fintype.card V:ℝ)
  let k := vol D
  have pk : 0 ≤ k := sum_nonneg fun i _ => sum_nonneg fun j _ => (d i j).1
  let m := fun i => if ε^2*n ≤ degree D i then (1:ℝ) else 0
  have bm : ∀ i, m i = 0 ∨ m i = 1 := by intro i;unfold m;split <;> simp
  have pos : 0 < ε^2*n := by unfold n;positivity
  have ms := markedSize D m (ε^2*n) d bm (by intro i; simp [m])
  have mg : (∑ i,m i)^2 ≤ ε^2*k := by
    apply le_of_mul_le_mul_left _ (pow_pos pos 2)
    have mm : 0 ≤ ∑ i,m i := sum_nonneg fun i _ => by unfold m;split <;> norm_num
    have u := pow_le_pow_left₀ (mul_nonneg pos.le mm) ms 2
    rw [mul_pow] at u
    apply u.trans
    change k^2 ≤ _
    change k ≤ ε^6*n^2 at sparse
    linarith only [mul_le_mul_of_nonneg_left sparse pk]
  obtain ⟨a,b⟩ := hubGap D m (ε^2*n) d bm (by
    intro i h;by_contra! z; simp [m,z.le] at h) pos.le
  have e2 := mul_le_mul_of_nonneg_right (show ε^2 ≤ ε/2 by nlinarith) pk
  have np : 0 < n := pn
  have df : 0 ≤ defect D m := sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by unfold m;split <;> norm_num) (degreeBox D d i).1)
      (sub_nonneg.mpr (degreeBox D d i).2)
  have z := mul_le_mul_of_nonneg_left mg np.le
  have h := mul_le_mul_of_nonneg_left e2 np.le
  have p := mul_nonneg pe.le (mul_nonneg np.le pk)
  unfold n k at *
  linarith only [z,h,p,b,df]

theorem richMask (E : Finset (V × V)) (ε : ℝ) (pe : 0 < ε) (small : ε ≤ 1/2)
    (pn : 0 < (Fintype.card V:ℝ))
    (sparse : (E.card:ℝ) ≤ ε^6*(Fintype.card V:ℝ)^2)
    (rich : (1/2-ε^2)*(Fintype.card V:ℝ)*E.card ≤ turns (arcVal E)) :
    ∃ H : Finset V,
      (∀ i ∈ H, (1-2*ε)*(Fintype.card V:ℝ) ≤ incoming (arcVal E) i ∧
        (1-2*ε)*(Fintype.card V:ℝ) ≤ outgoing (arcVal E) i) ∧
      (1/2-4*ε)*E.card ≤ (Fintype.card V:ℝ)*H.card ∧
      (Fintype.card V:ℝ)*H.card ≤ (1/2+2*ε)*E.card ∧
      ((outsideEdges E H).card:ℝ) ≤ 9*ε*E.card := by
  classical
  rw [←totalMask E] at sparse rich
  have d (i j) : 0 ≤ arcVal E i j ∧ arcVal E i j ≤ 1 := by unfold arcVal;split <;> norm_num
  obtain ⟨t,bt,hi,lo,up,out⟩ := stableMask _ d ε pe small pn sparse rich
  let H := univ.filter fun i => t i = 1
  have tv (i) : t i = if i ∈ H then 1 else 0 := by
    rcases bt i with e|e <;> simp [H,e]
  have card : ∑ i,t i = (H.card:ℝ) := by simp_rw [tv];simp
  have eq : (fun i j => (1-t i)*(1-t j)*arcVal E i j) = arcVal (outsideEdges E H) := by
    funext i j
    rw [tv i,tv j]
    by_cases a : i ∈ H <;> by_cases b : j ∈ H <;> simp [arcVal,outsideEdges,a,b]
  rw [eq,totalMask,totalMask] at out
  rw [totalMask,card] at lo up
  exact ⟨H,fun i h => hi i (mem_filter.mp h).2,lo,up,out⟩
#print axioms richMask
end KleinSwap.Entropy
