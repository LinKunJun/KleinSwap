import EntropyHubs
namespace KleinSwap.Entropy
open Finset
variable {V : Type} [Fintype V]
theorem stableMask (D : V → V → ℝ) (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (ε : ℝ) (pe : 0 < ε) (small : ε ≤ 1/2)
    (pn : 0 < (Fintype.card V:ℝ))
    (sparse : vol D ≤ ε^6*(Fintype.card V:ℝ)^2)
    (rich : (1/2-ε^2)*(Fintype.card V:ℝ)*vol D ≤ turns D) :
    ∃ t : V → ℝ, (∀ i, t i = 0 ∨ t i = 1) ∧
      (∀ i, t i = 1 → (1-2*ε)*(Fintype.card V:ℝ) ≤ incoming D i ∧
        (1-2*ε)*(Fintype.card V:ℝ) ≤ outgoing D i) ∧
      (1/2-4*ε)*vol D ≤ (Fintype.card V:ℝ)*(∑ i,t i) ∧
      (Fintype.card V:ℝ)*(∑ i,t i) ≤ (1/2+2*ε)*vol D ∧
      vol (fun i j => (1-t i)*(1-t j)*D i j) ≤ 9*ε*vol D := by
  classical
  let n := (Fintype.card V:ℝ)
  let k := vol D
  have pk : 0 ≤ k := sum_nonneg fun i _ => sum_nonneg fun j _ => (d i j).1
  let m := fun i => if ε^2*n ≤ degree D i then (1:ℝ) else 0
  let t := fun i => if m i = 1 ∧ (1-ε)*n ≤ degree D i then (1:ℝ) else 0
  have bm : ∀ i, m i = 0 ∨ m i = 1 := by intro i;unfold m;split <;> simp
  have bt : ∀ i, t i = 0 ∨ t i = 1 := by intro i;unfold t;split <;> simp
  have ch : ∀ i, t i = 1 ↔ m i = 1 ∧ (1-ε)*n ≤ degree D i := by intro i;simp [t]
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
  obtain ⟨u,v,w⟩ := almostFull D m t ε d bm bt ch
  have e2 := mul_le_mul_of_nonneg_right (show ε^2 ≤ ε/2 by nlinarith) pk
  have np : 0 < n := pn
  have df : 0 ≤ defect D m := sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by unfold m;split <;> norm_num) (degreeBox D d i).1)
      (sub_nonneg.mpr (degreeBox D d i).2)
  have mass : (1/2-2*ε^2)*k ≤ ∑ i,m i*degree D i := by
    apply le_of_mul_le_mul_left _ np
    unfold n k at *
    linarith only [a,rich,df]
  have loss : (∑ i,m i*degree D i) - (∑ i,t i*degree D i) ≤ 3*ε*k := by
    apply le_of_mul_le_mul_left _ (mul_pos pe np)
    have z := mul_le_mul_of_nonneg_left mg np.le
    have p := mul_nonneg (sq_nonneg ε) (mul_nonneg np.le pk)
    unfold n k at *
    linarith only [u,b,z,rich,p]
  have sub : ∀ i, t i ≤ m i := by
    intro i
    rcases bt i with e|e
    · rw [e];rcases bm i with f|f <;> linarith
    · rw [e,((ch i).mp e).1]
  have sq : (∑ i,t i)^2 ≤ ε^2*k :=
    (pow_le_pow_left₀ (sum_nonneg fun i _ => by unfold t;split <;> norm_num)
      (sum_le_sum fun i _ => sub i) 2).trans mg
  have lower : (1/2-4*ε)*k ≤ ∑ i,t i*degree D i := by linarith only [mass,loss,e2]
  refine ⟨t,bt,?_,lower.trans w,?_,?_⟩
  · intro i hi
    have l := sum_le_sum (s:=univ) fun j _ => (d j i).2
    have r := sum_le_sum (s:=univ) fun j _ => (d i j).2
    simp only [sum_const,nsmul_eq_mul,card_univ,mul_one] at l r
    exact bothEnds l r ((ch i).mp hi).2
  · have up := markedBudget D t d bt
    apply le_of_mul_le_mul_left _ (show 0 < 1-ε by linarith)
    have z := mul_le_mul_of_nonneg_right pe.le pk
    unfold k at *
    linarith only [up,sq,v,e2,z]
  · apply (uncovered D t d bt).trans
    have z := mul_le_mul_of_nonneg_right pe.le pk
    unfold k at *
    linarith only [lower,sq,e2,z]
#print axioms stableMask
end KleinSwap.Entropy
