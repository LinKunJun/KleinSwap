import ClassicalInputs

namespace ClassicalInputs
open Finset
variable {I : Type} [Fintype I]

noncomputable def form (A : I → I → ℝ) (f g : I → ℝ) :=
  ∑ x, ∑ y, f x * g y * A x y

theorem plusLeft (A : I → I → ℝ) (f g h : I → ℝ) :
    form A (fun x => f x + h x) g = form A f g + form A h g := by
  simp only [form,add_mul,sum_add_distrib]
theorem plusRight (A : I → I → ℝ) (f g h : I → ℝ) :
    form A f (fun x => g x + h x) = form A f g + form A f h := by
  simp only [form,mul_add,add_mul,sum_add_distrib]

noncomputable def needle [DecidableEq I] (i : I) (t : ℝ) (j : I) := if i = j then t else 0

theorem perturbPSD [DecidableEq I] (A : I → I → ℝ) (h : PSD A) (f : I → ℝ) (i : I) (t : ℝ) :
    0 ≤ form A f f + 2*t*(∑ j, f j*A i j) + t^2*A i i := by
  have q : 0 ≤ form A (fun j => f j + needle i t j) (fun j => f j + needle i t j) := h.2 _
  rw [plusLeft,plusRight,plusRight] at q
  have a : form A (needle i t) (needle i t) = t^2*A i i := by
    simp [form,needle,ite_mul,mul_ite,pow_two]
  have b : form A (needle i t) f = t * ∑ j, f j * A i j := by
    simp [form,needle,ite_mul,sum_ite_irrel,mul_sum,mul_assoc]
  have c : form A f (needle i t) = t * ∑ j, f j * A i j := by
    simp only [form,needle,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,mul_sum]
    exact sum_congr rfl (fun j _ => by rw [h.1 j i]; ring)
  rw [a,b,c] at q
  linarith

theorem diagPSD [DecidableEq I] (A : I → I → ℝ) (h : PSD A) (i : I) : 0 ≤ A i i := by
  simpa [form] using perturbPSD A h (fun _ => 0) i 1

theorem zeroRow [DecidableEq I] (A : I → I → ℝ) (h : PSD A) (i : I)
    (hi : A i i = 0) (j : I) : A i j = 0 := by
  by_contra ne
  let f := needle j 1
  let t := (-(form A f f + 1))/(2*A i j)
  have a : ∑ k, f k * A i k = A i j := by simp [f,needle,ite_mul]
  have q := perturbPSD A h f i t
  rw [hi,a] at q
  have eq : t*(2*A i j) = -(form A f f + 1) := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ne)
  linarith

theorem residualPSD [DecidableEq I] (A : I → I → ℝ) (h : PSD A) (i : I)
    (hi : 0 < A i i) : PSD (fun x y => A i i * A x y - A i x * A i y) := by
  constructor
  · intro x y
    dsimp only
    rw [h.1 x y,mul_comm (A i x)]
  intro f
  let M := ∑ j, f j * A i j
  let t := -M / A i i
  have q := perturbPSD A h f i t
  have e : t * A i i = -M := div_mul_cancel₀ _ hi.ne'
  have b : 0 ≤ A i i * form A f f - M^2 := by
    change 0 ≤ form A f f + 2*t*M + t^2*A i i at q
    have one : 0 ≤ A i i * (form A f f + 2*t*M + t^2*A i i) := mul_nonneg hi.le q
    have two : A i i * (form A f f + 2*t*M + t^2*A i i) =
        A i i * form A f f + 2*(t*A i i)*M + (t*A i i)^2 := by ring
    rw [two,e] at one
    linarith
  have rewrite : (∑ x, ∑ y, f x * f y * (A i i * A x y - A i x * A i y)) =
      A i i * form A f f - M^2 := by
    unfold M form
    rw [pow_two,sum_mul]
    simp only [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  exact rewrite.symm ▸ b
end ClassicalInputs

namespace ClassicalInputs
open Finset
variable {I : Type} [Fintype I]

theorem schurAux (B : I → I → ℝ) (hb : PSD B) (s : Finset I) (A : I → I → ℝ)
    (ha : PSD A) (support : ∀ i ∉ s, ∀ j, A i j = 0) (f : I → ℝ) :
    0 ≤ ∑ x, ∑ y, f x * f y * (A x y * B x y) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have z (i j : I) := support i (by simp) j
    simp [z]
  | @insert i s out ih =>
    rcases (diagPSD A ha i).eq_or_lt with z|pos
    · apply ih A ha
      intro x hx y
      by_cases h : x = i
      · subst x; exact zeroRow A ha i z.symm y
      · exact support x (by simp [hx,h]) y
    · let R := fun x y => A i i * A x y - A i x * A i y
      have hr : PSD R := residualPSD A ha i pos
      have hs (x) (hx : x ∉ s) (y) : R x y = 0 := by
        by_cases h : x = i
        · subst x; simp [R]
        · have eq := support x (by simp [h,hx])
          have g : A i x = 0 := (ha.1 i x).trans (eq i)
          simp [R,eq,g]
      have u := ih R hr hs
      have v := hb.2 (fun x => f x * A i x)
      apply nonneg_of_mul_nonneg_right _ pos
      have e : A i i * (∑ x, ∑ y, f x * f y * (A x y * B x y)) =
          (∑ x, ∑ y, f x * f y * (R x y * B x y)) +
          (∑ x, ∑ y, f x * A i x * (f y * A i y) * B x y) := by
        simp only [mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold R; ring
      rw [e]
      exact add_nonneg u v

/-- Schur product theorem, via elimination of a positive pivot and
rank-one updates, with a direct zero-diagonal argument. -/
theorem schurProved (A B : I → I → ℝ) (ha : PSD A) (hb : PSD B) :
    PSD (fun i j => A i j * B i j) := by
  constructor
  · intro i j
    dsimp only; rw [ha.1 i j,hb.1 i j]
  · exact schurAux B hb univ A ha (by simp)

#print axioms schurProved
end ClassicalInputs
