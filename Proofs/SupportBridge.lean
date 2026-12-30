import KleinOrder
import BridgeDefs

namespace KleinSwap.Support
open Finset ClassicalInputs
variable {I : Type} [Fintype I] {m : I → ℝ} {B D Q V : Fin 3 → I → I → ℝ} {ρ C H : ℝ}

noncomputable def productMass (m : I → ℝ) (i : I × I) := m i.1*m i.2
noncomputable def flatten (X : I → I → ℝ) (i : I × I) := X i.1 i.2

theorem flattenPair (m : I → ℝ) (X : I → I → ℝ) :
    mean (productMass m) (flatten X) = pair m X := by
  simp only [mean,productMass,flatten,pair,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem productTotal (unit : ∑ i, m i = 1) :
    ∑ i, productMass m i = 1 := by
  simp only [productMass,Fintype.sum_prod_type,←mul_sum,unit,mul_one]

theorem psdMean (m : I → ℝ) (A : I → I → ℝ) (ρ : ℝ)
    (lower : PSD (fun x y => A x y - ρ)) (g : I → ℝ) :
    ρ*(mean m g)^2 ≤ pair m (fun x y => A x y * (g x*g y)) := by
  have e : pair m (fun x y => A x y * (g x*g y)) - ρ*(mean m g)^2 =
      ∑ x, ∑ y, (m x*g x)*(m y*g y)*(A x y-ρ) := by
    unfold pair mean
    rw [pow_two,sum_mul]
    simp only [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  exact sub_nonneg.mp (e.symm ▸ (lower.2 (fun i => m i*g i)))

theorem thirdTest (proj : Projected m B D Q V ρ C H)
    (pc : 0 < C) (pr : 0 < ρ) (g : I → ℝ) (pg : ∀ i, 0 ≤ g i) (ug : ∀ i, g i ≤ 1) :
    (ρ^2/C^2) * (mean m g)^4 ≤ pair m (fun x y => V 2 x y * (g x * g y)) := by
  let M := productMass m
  let z := fun i : I × I => g i.1*g i.2
  have pm (i : I × I) : 0 ≤ M i := mul_nonneg (proj.pm _) (proj.pm _)
  have pz (i : I × I) : 0 ≤ z i := mul_nonneg (pg _) (pg _)
  have uz (i : I × I) : z i ≤ 1 :=
    (mul_le_of_le_one_right (pg _) (ug _)).trans (ug _)
  have pq (i : I × I) : 0 ≤ flatten (Q 2) i := proj.pq _ _ _
  have pv (i : I × I) : 0 ≤ flatten (V 2) i := (proj.pv _ _ _).1
  have budget : mean M (fun i => flatten (Q 2) i * z i) ≤ C^2 := by
    apply le_trans (mono pm (fun i => mul_le_of_le_one_right (pq i) (uz i)))
    rw [show M = productMass m from rfl,flattenPair]
    exact proj.budget _
  have bound (i : I × I) : (flatten (D 2) i*z i)^2 ≤
      (flatten (Q 2) i * z i)*(flatten (V 2) i*z i) := by
    have b : (flatten (D 2) i)^2 ≤ flatten (Q 2) i * flatten (V 2) i := proj.cs _ _ _
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (z i))]
  rw [←flattenPair]
  apply weightedTest M (fun i => flatten (D 2) i*z i) (fun i => flatten (Q 2) i*z i)
    (fun i => flatten (V 2) i*z i) C ρ _ pm (fun i => mul_nonneg (pv i) (pz i))
      (fun i => mul_nonneg (pq i) (pz i)) pc pr bound budget
  have h := psdMean m _ _ (proj.fine 2) g
  rw [←flattenPair] at h
  exact h

theorem momentBound (proj : Projected m B D Q V ρ C H) (j : Fin 3) :
    mean (productMass m) (fun i => (flatten (D j) i)^2) ≤ C^2 := by
  have pm (i : I × I) : 0 ≤ productMass m i := mul_nonneg (proj.pm _) (proj.pm _)
  have h (i : I × I) : (flatten (D j) i)^2 ≤ flatten (Q j) i :=
    (proj.cs j i.1 i.2).trans (mul_le_of_le_one_right (proj.pq _ _ _) (proj.pv _ _ _).2)
  exact (mono pm h).trans ((flattenPair _ _).le.trans (proj.budget j))

theorem clippedMean (proj : Projected m B D Q V ρ C H) (pr : 0 < ρ)
    (T : ℝ) (ht : H ≤ T) (hH : 0 < H) (level : 8*H*C^2 = T*ρ^2) :
    ρ^2/2 ≤ mean (productMass m) (fun i =>
      min (flatten (D 0) i) T * min (flatten (D 1) i) T) := by
  have pm (i : I × I) : 0 ≤ productMass m i := mul_nonneg (proj.pm _) (proj.pm _)
  apply overlap (productMass m) (flatten (B 0)) (flatten (B 1)) (flatten (D 0)) (flatten (D 1))
    ρ C H T pm (fun _ => proj.pb _ _ _) (fun _ => proj.pb _ _ _)
    (fun _ => proj.upper _ _ _) (fun _ => proj.upper _ _ _) ht hH.le (hH.trans_le ht) level _ _ _
    (momentBound proj 0) (momentBound proj 1)
  · exact (flattenPair _ _).le.trans proj.err
  · exact (coarseOverlap m proj.unit _ _ ρ pr.le (proj.coarse 0) (proj.coarse 1)).trans
      (flattenPair _ _).ge
  · have h := proj.ort 0 1
    rw [←flattenPair,←flattenPair] at h
    exact h
  · have h := proj.ort 1 0
    simp_rw [show ∀ x y, B 1 x y * B 0 x y = B 0 x y * B 1 x y from fun _ _ => mul_comm _ _] at h
    rw [←flattenPair,←flattenPair] at h
    exact h
end KleinSwap.Support

namespace KleinSwap.Support
open Finset ClassicalInputs
variable {I : Type} [Fintype I] {m : I → ℝ} {B D Q V : Fin 3 → I → I → ℝ} {ρ C d : ℝ}

theorem rawDensity (proj : Projected m B D Q V ρ C (d*C))
    (r : 0 < ρ) (small : ρ ≤ 1) (pc : 1 ≤ C) (pd : 1 ≤ d) :
    let T := 8*(d*C)*C^2/ρ^2
    let a := ρ^2/(4*T^2)
    let b := (ρ^2/(4*T))^2 / (4*C^2/a)
    let u := ρ^2/C^2
    b^4*u^5*(a/2)^16 ≤ Count.Density m (V 0) (V 0) (V 1) (V 1) (V 2) (V 2) := by
  let H := d*C
  let T := 8*(d*C)*C^2/ρ^2
  let a := ρ^2/(4*T^2)
  let l := ρ^2/(4*T)
  let K := 4*C^2/a
  let b := l^2/K
  let u := ρ^2/C^2
  have cp : 0 < C := zero_lt_one.trans_le pc
  have dp : 0 < d := zero_lt_one.trans_le pd
  have hp : 0 < H := mul_pos dp cp
  have tp : 0 < T := by unfold T; positivity
  have ap : 0 < a := by unfold a; positivity
  have lp : 0 < l := by unfold l; positivity
  have kp : 0 < K := by unfold K; positivity
  have bp : 0 < b := by unfold b; positivity
  have up : 0 < u := by unfold u; positivity
  have ht : H ≤ T := by
    apply (le_div_iff₀ (sq_pos_of_pos r)).mpr
    have h1 : ρ^2 ≤ 8*C^2 := by
      nlinarith [pow_le_pow_left₀ r.le (small.trans pc) 2,sq_nonneg C]
    exact (mul_le_mul_of_nonneg_left h1 hp.le).trans (by unfold H; apply le_of_eq; ring)
  have level : 8*H*C^2 = T*ρ^2 := (div_mul_cancel₀ _ (pow_ne_zero _ r.ne')).symm
  have la : 4*l*T = ρ^2 := by unfold l; field_simp
  have aa : 4*a*T^2 = ρ^2 := by unfold a; field_simp
  have ka : K*a = 4*C^2 := div_mul_cancel₀ _ ap.ne'
  have ov := clippedMean proj r T ht hp level
  have pm (i : I × I) : 0 ≤ productMass m i := mul_nonneg (proj.pm _) (proj.pm _)
  have mq (j : Fin 3) : mean (productMass m) (flatten (Q j)) ≤ C^2 :=
    (flattenPair m (Q j)).le.trans (proj.budget j)
  obtain ⟨F,bin,area,regionBound⟩ := region (productMass m) (flatten (D 0)) (flatten (D 1))
    (flatten (Q 0)) (flatten (Q 1)) ρ C T a l K pm (productTotal proj.unit)
    (fun _ => proj.pd _ _ _) (fun _ => proj.pd _ _ _)
    (fun _ => proj.pq _ _ _) (fun _ => proj.pq _ _ _) tp kp lp la aa ka (mq 0) (mq 1) ov
  let A := fun x y => F (x,y)
  have floor (x y : I) (h : A x y = 1) : b ≤ V 0 x y ∧ b ≤ V 1 x y := by
    obtain ⟨p,q,t,z⟩ := regionBound (x,y) h
    exact ⟨supportFloor _ _ _ _ _ (proj.pq 0 x y) (proj.pv 0 x y).1 lp.le kp p t (proj.cs 0 x y),
      supportFloor _ _ _ _ _ (proj.pq 1 x y) (proj.pv 1 x y).1 lp.le kp q z (proj.cs 1 x y)⟩
  have area' : a/2 ≤ pair m A := area.trans (flattenPair m A).le
  have range (x y : I) : 0 ≤ A x y ∧ A x y ≤ 1 := by
    unfold A
    rcases bin (x,y) with e|e <;> simp [e]
  have tests := twoTests m A (V 2) u proj.pm proj.unit.le up.le
    (fun x y => (proj.pv 2 x y).1) (fun x y => (proj.pv 2 x y).2)
    (fun x y => (range x y).1) (fun x y => (range x y).2)
    (thirdTest proj cp r)
  exact Count.reorder m A (V 0) (V 1) (V 2) a b u proj.pm ap.le bp.le up.le
    (fun x y => bin (x,y)) area' (fun x y => (proj.pv 0 x y).1)
    (fun x y => (proj.pv 1 x y).1) (fun x y => (proj.pv 2 x y).1)
    (proj.sym 0) (proj.sym 1) floor tests
#print axioms rawDensity
end KleinSwap.Support

namespace KleinSwap.Support
variable {I : Type} [Fintype I] {m : I → ℝ} {B D Q V : Fin 3 → I → I → ℝ} {ρ C d : ℝ}
set_option maxHeartbeats 1600000 in
theorem projectedDensity (proj : Projected m B D Q V ρ C (d*C))
    (r : 0 < ρ) (small : ρ ≤ 1) (pc : 1 ≤ C) (pd : 1 ≤ d) :
    1 / (2^224 * d^48) * (ρ/C)^162 ≤ Count.Density m (V 0) (V 0) (V 1) (V 1) (V 2) (V 2) := by
  have cp : 0 < C := zero_lt_one.trans_le pc
  have dp : 0 < d := zero_lt_one.trans_le pd
  apply le_trans _ (rawDensity proj r small pc pd)
  apply le_of_eq
  field_simp
  ring
#print axioms projectedDensity
end KleinSwap.Support
