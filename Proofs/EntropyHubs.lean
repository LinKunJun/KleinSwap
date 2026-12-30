import EntropyBounds
namespace KleinSwap.Entropy
open Finset
variable {V : Type} [Fintype V]

/-- Work with both orientations. In the symmetric model the budgets and the
number of pairs are both divided by two. -/
noncomputable def vol (D : V → V → ℝ) := ∑ x, ∑ y, D x y
noncomputable def incoming (D : V → V → ℝ) (v : V) := ∑ x, D x v
noncomputable def outgoing (D : V → V → ℝ) (v : V) := ∑ y, D v y
noncomputable def degree (D : V → V → ℝ) (v : V) := (incoming D v + outgoing D v)/2
noncomputable def costList (D F : V → V → ℝ) (m : V → ℝ) (x y : V) :=
  min (∑ v, D x v*m v) (∑ v, D v y*m v) +
    ∑ v, ((1-m v)*D x v*(D v y+F v y) + (1-m v)*D v y*(D x v+F x v))

theorem totalDegree (D : V → V → ℝ) : ∑ v, degree D v = vol D := by
  unfold degree incoming outgoing vol
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib]
  rw [sum_comm (f:=fun x y => D y x)]
  ring

theorem markedBudget (D : V → V → ℝ) (m : V → ℝ)
    (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (mark : ∀ i, m i = 0 ∨ m i = 1) :
    2 * ∑ v, m v * degree D v ≤ vol D + (∑ v, m v)^2 := by
  have cell (x y) : m x*D x y + m y*D x y ≤ D x y + m x*m y := by
    obtain ⟨a,b⟩ := d x y
    rcases mark x with h|h <;> rcases mark y with e|e <;> rw [h,e] <;> linarith
  have count := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => cell i j
  simp only [sum_add_distrib] at count
  rw [sum_comm (f:=fun x y => m y * D x y)] at count
  simp only [←mul_sum,←sum_mul] at count
  unfold degree incoming outgoing vol
  simp only [div_eq_mul_inv,←mul_assoc,mul_add,←sum_mul,sum_add_distrib]
  linarith only [count]

theorem listBudget (D F : V → V → ℝ) (m : V → ℝ) (τ : ℝ)
    (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (f : ∀ i j, 0 ≤ F i j)
    (mark : ∀ i, m i = 0 ∨ m i = 1)
    (light : ∀ i, m i = 0 → incoming D i ≤ τ ∧ outgoing D i ≤ τ)
    (pt : 0 ≤ τ) :
    vol (costList D F m) ≤ (Fintype.card V:ℝ)*(vol D+(∑ i, m i)^2)/2 +
      2*τ*(vol D+vol F) := by
  let first := fun x => ∑ v, D x v*m v
  let last := fun y => ∑ v, D v y*m v
  have small (x y) : min (first x) (last y) ≤ (first x+last y)/2 := by
    linarith [min_le_left (first x) (last y),min_le_right (first x) (last y)]
  have cheap := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => small i j
  have sumfirst : ∑ x, first x = ∑ v, incoming D v * m v := by
    unfold first incoming
    rw [sum_comm];simp only [sum_mul]
  have sumlast : ∑ y, last y = ∑ v, outgoing D v * m v := by
    unfold last outgoing
    rw [sum_comm];simp only [sum_mul]
  have am : (∑ v, incoming D v * m v) + ∑ v, outgoing D v * m v =
      2 * ∑ v, m v * degree D v := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl; intro i _; unfold degree;ring
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
             card_univ,←mul_sum,sumfirst,sumlast] at cheap
  let n := (Fintype.card V:ℝ)
  have firstBound : (∑ x, ∑ y, min (first x) (last y)) ≤ n*(vol D+(∑ i, m i)^2)/2 := by
    apply le_trans cheap
    have g := mul_le_mul_of_nonneg_left (markedBudget D m d mark) (show 0 ≤ n by unfold n;positivity)
    unfold n at *
    linarith only [g,congrArg (fun a : ℝ => a*(Fintype.card V:ℝ)) am]
  have heavy (i) : (1-m i)*incoming D i ≤ τ ∧ (1-m i)*outgoing D i ≤ τ := by
    rcases mark i with h|h
    · simpa [h] using light i h
    · simp [h,pt]
  let a := fun x y v => (1-m v)*D x v*(D v y+F v y)
  let b := fun x y v => (1-m v)*D v y*(D x v+F x v)
  have non (x y) := add_nonneg (d x y).1 (f x y)
  have left (v y) : ∑ x, a x y v ≤ τ*(D v y+F v y) := by
    unfold a
    rw [←sum_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_right (heavy v).1 (non v y)
  have right (x v) : ∑ y, b x y v ≤ τ*(D x v+F x v) := by
    unfold b
    rw [←sum_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_right (heavy v).2 (non x v)
  have lb : ∑ x, ∑ y, ∑ v, a x y v ≤ τ*(vol D+vol F) := by
    rw [sum_comm]
    have r := sum_le_sum (s:=univ) fun y _ => sum_le_sum (s:=univ) fun v _ => left v y
    simp only [←mul_sum,sum_add_distrib] at r
    simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun x v => a x _ v)]
    rw [sum_comm (f:=fun i j => D j i),sum_comm (f:=fun i j => F j i)] at r
    exact r
  have rb : ∑ x, ∑ y, ∑ v, b x y v ≤ τ*(vol D+vol F) := by
    have r := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun v _ => right x v
    simp only [←mul_sum,sum_add_distrib] at r
    simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun y v => b _ y v)]
    exact r
  change (∑ x, ∑ y, (min (first x) (last y) + ∑ v, (a x y v + b x y v))) ≤
    n*(vol D+(∑ i, m i)^2)/2 + 2*τ*(vol D+vol F)
  simp only [sum_add_distrib]
  linarith only [firstBound,lb,rb]
#print axioms listBudget
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset
variable {V : Type} [Fintype V]

noncomputable def turns (D : V → V → ℝ) := ∑ x, incoming D x * outgoing D x
noncomputable def defect (D : V → V → ℝ) (m : V → ℝ) :=
  ∑ x, m x * degree D x * ((Fintype.card V:ℝ)-degree D x)

theorem degreeBox (D : V → V → ℝ) (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (i : V) :
    0 ≤ degree D i ∧ degree D i ≤ Fintype.card V := by
  have a : 0 ≤ incoming D i := sum_nonneg (fun j _ => (d j i).1)
  have b : 0 ≤ outgoing D i := sum_nonneg (fun j _ => (d i j).1)
  have c := sum_le_sum (s:=univ) (fun j _ => (d j i).2)
  have e := sum_le_sum (s:=univ) (fun j _ => (d i j).2)
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one] at c e
  unfold degree
  unfold incoming outgoing at *
  constructor <;> linarith

theorem markedSize (D : V → V → ℝ) (m : V → ℝ) (t : ℝ)
    (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (mark : ∀ i, m i = 0 ∨ m i = 1)
    (high : ∀ i, m i = 1 → t ≤ degree D i) :
    t*(∑ i, m i) ≤ vol D := by
  rw [mul_sum,←totalDegree]; apply sum_le_sum
  intro i _
  rcases mark i with e|e
  · simpa [e] using (degreeBox _ d i).1
  · simpa [e] using high i e

theorem hubGap (D : V → V → ℝ) (m : V → ℝ) (τ : ℝ)
    (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (mark : ∀ i, m i = 0 ∨ m i = 1)
    (light : ∀ i, m i = 0 → degree D i ≤ τ)
    (pt : 0 ≤ τ) :
    turns D + defect D m ≤ (Fintype.card V:ℝ)*(∑ i, m i * degree D i)+τ*vol D ∧
    turns D + defect D m ≤ (Fintype.card V:ℝ)*(vol D+(∑ i, m i)^2)/2+τ*vol D := by
  let n := (Fintype.card V:ℝ)
  have cell (i) : incoming D i*outgoing D i + m i*degree D i*(n-degree D i) ≤
      n*(m i*degree D i)+τ*degree D i := by
    have a := (degreeBox D d i).1
    have z : incoming D i*outgoing D i ≤ degree D i ^ 2 := by
      unfold degree
      linarith only [sq_nonneg (incoming D i-outgoing D i)]
    rcases mark i with g|g
    · rw [g];linarith only [mul_le_mul_of_nonneg_right (light i g) a,z]
    · rw [g];linarith only [z,mul_nonneg pt a]
  have h := sum_le_sum (s:=univ) fun i _ => cell i
  simp only [sum_add_distrib,←mul_sum,totalDegree] at h
  refine ⟨h,h.trans ?_⟩
  apply add_le_add _ le_rfl
  linarith only [mul_le_mul_of_nonneg_left (markedBudget D m d mark)
    (show 0 ≤ (Fintype.card V:ℝ) by positivity)]

theorem almostFull (D : V → V → ℝ) (m t : V → ℝ) (ε : ℝ)
    (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (mark : ∀ i, m i = 0 ∨ m i = 1)
    (sel : ∀ i, t i = 0 ∨ t i = 1)
    (choose : ∀ i, t i = 1 ↔ m i = 1 ∧
      (1-ε)*(Fintype.card V:ℝ) ≤ degree D i) :
    ε*(Fintype.card V:ℝ)*((∑ i, m i*degree D i) - (∑ i, t i*degree D i)) ≤ defect D m ∧
    (1-ε)*(Fintype.card V:ℝ)*(∑ i, t i) ≤ ∑ i, t i*degree D i ∧
    (∑ i, t i*degree D i) ≤ (Fintype.card V:ℝ)*(∑ i, t i) := by
  let n := (Fintype.card V:ℝ)
  constructor
  · rw [←sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨lo,hi⟩ := degreeBox D d i
    have p := mul_nonneg lo (sub_nonneg.mpr hi)
    rcases sel i with e|e
    · rcases mark i with g|g
      · simp [e,g]
      · have h : degree D i < (1-ε)*n := lt_of_not_ge (fun le => by
          have c := (choose i).mpr ⟨g,le⟩;linarith)
        unfold n at h
        rw [e,g]
        linarith only [mul_le_mul_of_nonneg_left h.le lo]
    · simpa [e,((choose i).mp e).1] using p
  · constructor <;> rw [mul_sum] <;> apply sum_le_sum <;> intro i _
    · rcases sel i with e|e
      · simp [e]
      · simpa [e] using ((choose i).mp e).2
    · rcases sel i with e|e
      · simp [e]
      · simpa [e] using (degreeBox D d i).2

theorem bothEnds {i j n ε : ℝ} (a : i ≤ n) (b : j ≤ n)
    (g : (1-ε)*n ≤ (i+j)/2) : (1-2*ε)*n ≤ i ∧ (1-2*ε)*n ≤ j := by
  constructor <;> linarith

theorem uncovered (D : V → V → ℝ) (t : V → ℝ)
    (d : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (sel : ∀ i, t i = 0 ∨ t i = 1) :
    vol (fun i j => (1-t i)*(1-t j)*D i j) ≤
      vol D - 2*(∑ i, t i * degree D i)+(∑ i,t i)^2 := by
  have cell (i j) : (1-t i)*(1-t j)*D i j ≤ D i j - (t i*D i j + t j*D i j) + t i*t j := by
    obtain ⟨_,h⟩ := d i j
    rcases sel i with e|e <;> rcases sel j with f|f <;> rw [e,f] <;> linarith
  apply (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => cell i j))).trans
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f:=fun i j => t j * D i j)]
  simp only [←mul_sum,←sum_mul]
  unfold degree incoming outgoing vol
  simp only [div_eq_mul_inv,←mul_assoc,mul_add,←sum_mul,sum_add_distrib]
  linarith
#print axioms hubGap
#print axioms almostFull
#print axioms uncovered
end KleinSwap.Entropy
