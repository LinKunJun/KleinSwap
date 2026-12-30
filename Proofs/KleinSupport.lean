import AnalysisBounds

namespace KleinSwap.Support
open Finset
variable {I : Type} [Fintype I]

noncomputable def mean (m f : I → ℝ) := ∑ i, m i * f i

theorem mono {m f g : I → ℝ} (pos : ∀ i, 0 ≤ m i)
    (h : ∀ i, f i ≤ g i) : mean m f ≤ mean m g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (pos i))

theorem scale (m f : I → ℝ) (c : ℝ) :
    mean m (fun i => c * f i) = c * mean m f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem clipCell (T H b d : ℝ) (hb : 0 ≤ b) (he : b ≤ H) (ht : H ≤ T) :
    (min d T - b)^2 ≤ (d-b)^2 ∧ d-min d T ≥ 0 ∧
    T * (d-min d T) ≤ d^2 := by
  rcases le_total d T with h|h
  · rw [min_eq_left h]; simp [sq_nonneg]
  · rw [min_eq_right h]
    refine ⟨pow_le_pow_left₀ (by linarith) (by linarith) 2,by linarith,?_⟩
    nlinarith [sq_nonneg (d-T),sq_nonneg d,sq_nonneg T]

theorem clipProduct (T H a b x y : ℝ)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (ha : a ≤ H) (hb : b ≤ H) (ht : H ≤ T) :
    a*y + b*x - a*b ≤ min x T * min y T +
      H*((x-min x T)+(y-min y T)) + ((x-a)^2+(y-b)^2)/2 := by
  obtain ⟨vx,px,_⟩ := clipCell T H a x pa ha ht
  obtain ⟨vy,py,_⟩ := clipCell T H b y pb hb ht
  linarith only [sq_nonneg (min x T-a+(min y T-b)),vx,vy,
    mul_le_mul_of_nonneg_right ha py,mul_le_mul_of_nonneg_right hb px]

/-- Section 5.3. Variable m assigns area to each fine cell. Orthogonality
is given as two identities of inner products, not as a clipping conclusion. -/
theorem overlap (m a b x y : I → ℝ) (ρ C H T : ℝ)
    (pm : ∀ i, 0 ≤ m i) (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (ha : ∀ i, a i ≤ H) (hb : ∀ i, b i ≤ H) (ht : H ≤ T)
    (hH : 0 ≤ H) (pt : 0 < T) (level : 8*H*C^2 = T*ρ^2)
    (coarse : ρ^2 ≤ mean m (fun i => a i*b i))
    (ort1 : mean m (fun i => a i*y i) = mean m (fun i => a i*b i))
    (ort2 : mean m (fun i => b i*x i) = mean m (fun i => a i*b i))
    (ex : mean m (fun i => (x i)^2) ≤ C^2) (ey : mean m (fun i => (y i)^2) ≤ C^2)
    (err : mean m (fun i => (x i-a i)^2+(y i-b i)^2) ≤ ρ^2/4) :
    ρ^2/2 ≤ mean m (fun i => min (x i) T * min (y i) T) := by
  have cell (i : I) : a i*y i + b i*x i - a i*b i ≤
      min (x i) T * min (y i) T +
      H*((x i-min (x i) T)+(y i-min (y i) T)) +
      ((x i-a i)^2+(y i-b i)^2)/2 :=
    clipProduct _ _ _ _ _ _ (pa i) (pb i) (ha i) (hb i) ht
  have big := mono pm cell
  have bx := mono pm (fun i => (clipCell T H (a i) (x i) (pa i) (ha i) ht).2.2)
  have by' := mono pm (fun i => (clipCell T H (b i) (y i) (pb i) (hb i) ht).2.2)
  rw [scale] at bx by'
  have bound : H * (mean m (fun i => x i - min (x i) T) +
      mean m (fun i => y i - min (y i) T)) ≤ ρ^2/4 := by
    apply le_of_mul_le_mul_left _ pt
    linarith only [level, mul_le_mul_of_nonneg_left (bx.trans ex) hH,
      mul_le_mul_of_nonneg_left (by'.trans ey) hH]
  have split (f g : I → ℝ) :
      mean m (fun i => f i + g i) = mean m f + mean m g := by simp [mean,mul_add,sum_add_distrib]
  have sub (f g : I → ℝ) :
      mean m (fun i => f i - g i) = mean m f - mean m g := by simp [mean,mul_sub,sum_sub_distrib]
  have half (f : I → ℝ) :
      mean m (fun i => f i / 2) = mean m f / 2 := by simp only [mean, div_eq_mul_inv, ←mul_assoc,Finset.sum_mul]
  rw [sub,split,split,split,scale,split,half] at big
  linarith only [big,ort1,ort2,coarse,bound,err,sq_nonneg ρ]

#print axioms overlap
end KleinSwap.Support

namespace KleinSwap.Support
open Finset
variable {I : Type} [Fintype I]

/-- Quantitative threshold step. Off the good set, either a mean is small
or a second moment pays for the entire clipped product. -/
theorem region (m x y q r : I → ℝ) (ρ C T a l K : ℝ)
    (pm : ∀ i, 0 ≤ m i) (unit : ∑ i, m i = 1)
    (px : ∀ i, 0 ≤ x i) (py : ∀ i, 0 ≤ y i)
    (pq : ∀ i, 0 ≤ q i) (pr : ∀ i, 0 ≤ r i)
    (pt : 0 < T) (pk : 0 < K) (pl : 0 < l)
    (la : 4*l*T = ρ^2) (aa : 4*a*T^2 = ρ^2) (ka : K*a = 4*C^2)
    (mq : mean m q ≤ C^2) (mr : mean m r ≤ C^2)
    (ov : ρ^2/2 ≤ mean m (fun i => min (x i) T * min (y i) T)) :
    ∃ F : I → ℝ, (∀ i, F i = 0 ∨ F i = 1) ∧ a/2 ≤ mean m F ∧
      ∀ i, F i = 1 → l ≤ x i ∧ l ≤ y i ∧ q i ≤ K ∧ r i ≤ K := by
  classical
  let good := fun i => l ≤ x i ∧ l ≤ y i ∧ q i ≤ K ∧ r i ≤ K
  let F := fun i => if good i then (1:ℝ) else 0
  refine ⟨F,fun i => by unfold F; split <;> simp,?_,fun i h => by simpa [F] using h⟩
  have cell (i : I) : K*(min (x i) T * min (y i) T) ≤
      K*(l*T) + K*T^2*F i + T^2*(q i+r i) := by
    have xx := le_min (px i) pt.le
    have yy := le_min (py i) pt.le
    have sx := min_le_right (x i) T
    have sy := min_le_right (y i) T
    have bd := mul_le_mul_of_nonneg_left (mul_le_mul sx sy yy pt.le) pk.le
    have q0 := add_nonneg (pq i) (pr i)
    have neg := mul_nonneg (sq_nonneg T) q0
    have low := mul_pos pk (mul_pos pl pt)
    unfold F
    split
    · linarith
    · rename_i h
      unfold good at h
      by_cases u : l ≤ x i
      · by_cases v : l ≤ y i
        · have high : K ≤ q i + r i := by
            by_contra! bad
            exact h ⟨u,v,by linarith [pr i],by linarith [pq i]⟩
          linarith only [bd,low,mul_le_mul_of_nonneg_left high (sq_nonneg T)]
        · have small := (min_le_left (y i) T).trans (le_of_not_ge v)
          linarith only [neg,mul_le_mul_of_nonneg_left (mul_le_mul sx small yy pt.le) pk.le]
      · have small := (min_le_left (x i) T).trans (le_of_not_ge u)
        linarith only [neg,mul_le_mul_of_nonneg_left (mul_le_mul small sy yy pl.le) pk.le]
  have h := mono pm cell
  have split (f g : I → ℝ) :
      mean m (fun i => f i + g i) = mean m f + mean m g := by simp [mean,mul_add,sum_add_distrib]
  have const (c : ℝ) : mean m (fun _ => c) = c := by rw [mean,←sum_mul,unit,one_mul]
  rw [scale,split,split,const,scale,scale,split] at h
  apply le_of_mul_le_mul_left _ (mul_pos pk (pow_pos pt 2))
  linarith only [h,mul_le_mul_of_nonneg_left ov pk.le,
    mul_le_mul_of_nonneg_left mq (sq_nonneg T),mul_le_mul_of_nonneg_left mr (sq_nonneg T),
    congrArg (fun z : ℝ => z*K) la,congrArg (fun z : ℝ => z*K) aa,
    congrArg (fun z : ℝ => z*T^2) ka]

theorem supportFloor (d q v l K : ℝ) (pq : 0 ≤ q) (pv : 0 ≤ v)
    (pl : 0 ≤ l) (pk : 0 < K) (large : l ≤ d) (small : q ≤ K)
    (cs : d^2 ≤ q*v) : l^2/K ≤ v := by
  apply (div_le_iff₀ pk).mpr
  rw [mul_comm]
  exact (pow_le_pow_left₀ pl large 2).trans (cs.trans (mul_le_mul_of_nonneg_right small pv))
#print axioms region
#print axioms supportFloor
end KleinSwap.Support

namespace KleinSwap.Support
open Finset
variable {I : Type} [Fintype I]

theorem meanSq (m f : I → ℝ) (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i ≤ 1) :
    mean m f ^ 2 ≤ mean m (fun i => f i ^ 2) := by
  let c := mean m f
  have h (i : I) : 2*c*(m i*f i) ≤ m i*f i^2 + m i*c^2 := by
    linarith only [mul_nonneg (pos i) (sq_nonneg (f i-c))]
  have z := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [←mul_sum,sum_add_distrib,←sum_mul] at z
  change 2*c*c ≤ mean m (fun i => f i ^ 2) + (∑ i, m i)*c^2 at z
  change c^2 ≤ _
  linarith only [z,mul_le_mul_of_nonneg_right mass (sq_nonneg c)]

theorem meanFourth (m f : I → ℝ) (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i ≤ 1) :
    mean m f ^ 4 ≤ mean m (fun i => f i ^ 4) := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (meanSq m f pos mass) 2
  have e := meanSq m (fun i => f i ^ 2) pos mass
  simpa only [← pow_mul,show (2:ℕ)*2 = 4 by decide] using h.trans e

noncomputable def pair (m : I → ℝ) (f : I → I → ℝ) :=
  mean m (fun i => mean m (f i))

theorem commute (m : I → ℝ) (f : I → I → ℝ) :
    pair m f = pair m (fun y x => f x y) := by
  simp only [pair,mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem pairFourth (m : I → ℝ) (v f : I → I → ℝ)
    (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i ≤ 1)
    (pv : ∀ x y, 0 ≤ v x y) (uv : ∀ x y, v x y ≤ 1) :
    (pair m (fun x y => v x y * f x y))^4 ≤ pair m (fun x y => v x y*(f x y)^4) := by
  apply (meanFourth m _ pos mass).trans
  apply mono pos
  intro x
  have z : ∑ y, m y * v x y ≤ 1 :=
    (sum_le_sum (s:=univ) (fun y _ =>
      (mul_le_of_le_one_right (pos y) (uv x y)))).trans mass
  have g := meanFourth (fun y => m y*v x y) (f x)
    (fun y => mul_nonneg (pos y) (pv x y)) z
  simpa only [mean,mul_assoc] using g

/-- Two applications of the third-color test, with no independence
assumption between the first two colors. -/
theorem twoTests (m : I → ℝ) (F v : I → I → ℝ) (u : ℝ)
    (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i ≤ 1) (pu : 0 ≤ u)
    (pv : ∀ x y, 0 ≤ v x y) (uv : ∀ x y, v x y ≤ 1)
    (pf : ∀ x y, 0 ≤ F x y) (uf : ∀ x y, F x y ≤ 1)
    (test : ∀ g : I → ℝ, (∀ i, 0 ≤ g i) → (∀ i, g i ≤ 1) →
       u * (mean m g)^4 ≤ pair m (fun x y => v x y * (g x * g y))) :
    u^5 * (pair m F)^16 ≤
      pair m (fun x z => v x z * pair m (fun y t => v y t *
        ((F x y * F z y) * (F x t * F z t)))) := by
  let S := fun x z => mean m (fun y => F x y * F z y)
  let d := fun y => mean m (fun x => F x y)
  have first : u * (pair m F)^4 ≤ pair m (fun x z => v x z * S x z) := by
    have a := mul_le_mul_of_nonneg_left (meanFourth m d pos mass) pu
    have b := mono pos (fun y => test (fun x => F x y) (fun x => pf x y) (fun x => uf x y))
    rw [scale] at b
    rw [commute m F]
    apply (a.trans b).trans
    have swap : mean m (fun y => pair m (fun x z => v x z * (F x y * F z y))) =
        pair m (fun x z => v x z * S x z) := by
      rw [show mean m (fun y => pair m (fun x z => v x z * (F x y * F z y))) =
          pair m (fun y x => mean m (fun z => v x z * (F x y * F z y))) from rfl]
      rw [commute]
      unfold pair
      apply congrArg (mean m)
      funext x
      change pair m (fun y z => v x z * (F x y * F z y)) = _
      rw [commute]
      simp only [pair,scale,S]
    exact swap.le
  have raised := pow_le_pow_left₀ (mul_nonneg pu (by positivity)) first 4
  have j := pairFourth m v S pos mass pv uv
  have h := mul_le_mul_of_nonneg_left (raised.trans j) pu
  rw [mul_pow,←pow_mul,show (4:ℕ)*4=16 by decide,←mul_assoc,←pow_succ'] at h
  apply h.trans
  unfold pair
  rw [←scale]
  apply mono pos
  intro x
  rw [←scale]
  apply mono pos
  intro z
  rw [mul_left_comm u]
  apply mul_le_mul_of_nonneg_left _ (pv x z)
  exact test (fun y => F x y * F z y) (fun y => mul_nonneg (pf x y) (pf z y))
    (fun y => (mul_le_of_le_one_right (pf x y) (uf z y)).trans (uf x y))
#print axioms twoTests
end KleinSwap.Support

namespace KleinSwap.Support
open Finset
variable {I : Type} [Fintype I]

/-- Weighted cellwise Cauchy-Schwarz, with a second-moment budget.
No division by individual supports or kernel entries. -/
theorem weightedTest (m d q v : I → ℝ) (C ρ z : ℝ)
    (pm : ∀ i, 0 ≤ m i) (pv : ∀ i, 0 ≤ v i) (pq : ∀ i, 0 ≤ q i)
    (pc : 0 < C) (pr : 0 < ρ)
    (cs : ∀ i, (d i)^2 ≤ q i*v i)
    (budget : mean m q ≤ C^2) (psd : ρ*z^2 ≤ mean m d) :
    (ρ^2/C^2)*z^4 ≤ mean m v := by
  let b := ρ*z^2
  have pn : 0 ≤ b := by unfold b; positivity
  have cell (i : I) : 2*b*C^2*d i ≤ b^2*q i + C^4*v i := by
    by_cases u : q i = 0
    · have h := cs i
      rw [u,zero_mul] at h
      have eq : d i = 0 := by nlinarith
      rw [u,eq,mul_zero,mul_zero,zero_add]
      exact mul_nonneg (by positivity) (pv i)
    have pos := lt_of_le_of_ne (pq i) (Ne.symm u)
    apply le_of_mul_le_mul_left _ pos
    linarith only [sq_nonneg (b*q i - C^2*d i),
      mul_le_mul_of_nonneg_left (cs i) (by positivity : 0 ≤ C^4)]
  have h := mono pm cell
  have plus (f g : I → ℝ) :
      mean m (fun i => f i + g i) = mean m f + mean m g := by simp [mean,mul_add,sum_add_distrib]
  rw [scale,plus,scale,scale] at h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < C^2)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < C^2)
  have lo := mul_le_mul_of_nonneg_left psd (by positivity : 0 ≤ 2*b*C^2)
  have hi := mul_le_mul_of_nonneg_left budget (sq_nonneg b)
  unfold b at h lo hi
  linarith only [h,lo,hi]
#print axioms weightedTest
end KleinSwap.Support
