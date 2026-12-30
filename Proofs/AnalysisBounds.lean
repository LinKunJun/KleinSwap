import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

namespace KleinSwap
open Real

theorem entropyBound {a δ : ℝ} (hδ : 0 < δ) (small : δ ≤ a) (ha : a < 1) :
    -a * log a - (1-a)*log (1-a) ≤ a * log (exp 1 / δ) := by
  have pos := hδ.trans_le small
  have rest : 0 < 1-a := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr rest)
  rw [log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h rest.le
  rw [mul_sub, mul_inv_cancel₀ rest.ne'] at h'
  rw [log_div (exp_pos _).ne' hδ.ne', log_exp]
  linarith only [h',mul_le_mul_of_nonneg_left (log_le_log hδ small) pos.le]

theorem potentialDrop {a δ b η U V S u v : ℝ}
    (hδ : 0 < δ) (small : δ ≤ a) (ha : a < 1)
    (hb : 0 < b) (he : 0 < η)
    (left : U + η * log (a*b) ≤ S + η * log b)
    (right : V + η * log ((1-a)*b) ≤ S + η * log b)
    (variance : a*u + (1-a)*v = a*U + (1-a)*V - S)
    (nonneg : 0 ≤ v) :
    u ≤ η * log (exp 1 / δ) := by
  have h := hδ.trans_le small
  have t : 0 < 1-a := by linarith
  rw [log_mul h.ne' hb.ne'] at left
  rw [log_mul t.ne' hb.ne'] at right
  apply le_of_mul_le_mul_left _ h
  linarith only [variance,mul_nonneg t.le nonneg,
    mul_le_mul_of_nonneg_left left h.le, mul_le_mul_of_nonneg_left right t.le,
    mul_le_mul_of_nonneg_left (entropyBound hδ small ha) he.le]

theorem retainedSize {s H b δ η S T : ℝ}
    (hb : 0 < b) (hH : 0 < H) (hδ : 0 < δ) (he : 0 < η)
    (large : H / δ * exp (7/η) ≤ s)
    (best : T + η*log s ≤ S + η*log b) (lower : 0 ≤ T) (upper : S ≤ 6) :
    H / δ ≤ b := by
  have pos := div_pos hH hδ
  have h := log_le_log (mul_pos pos (exp_pos _)) large
  rw [log_mul pos.ne' (exp_pos _).ne',log_exp] at h
  apply (log_le_log_iff pos hb).mp
  apply le_of_mul_le_mul_left _ he
  have t := mul_le_mul_of_nonneg_left h he.le
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at t
  linarith only [t,best,lower,upper]

#print axioms entropyBound
#print axioms potentialDrop
#print axioms retainedSize
end KleinSwap

namespace BitScale
open Matrix
theorem sparseDet (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (rows : ∀ i, ∑ j, |A i j| ≤ 5) : |A.det| ≤ (5:ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have minor (j : Fin (n+1)) :
        |(A.submatrix Fin.succ j.succAbove).det| ≤ (5:ℤ)^n := by
      apply ih
      intro i
      have h := rows i.succ
      rw [Fin.sum_univ_succAbove _ j] at h
      simp only [submatrix_apply]
      linarith [abs_nonneg (A i.succ j)]
    rw [det_succ_row_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, |A 0 j| * 5^n := by
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact mul_le_mul_of_nonneg_left (minor j) (abs_nonneg _)
      _ ≤ 5^(n+1) := by
        rw [← Finset.sum_mul,pow_succ,mul_comm ((5:ℤ)^n)]
        exact mul_le_mul_of_nonneg_right (rows 0) (by positivity)
#print axioms sparseDet
end BitScale


namespace BitScale
open Matrix
variable {n : ℕ}
theorem replaced (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (row : ∀ i, (∑ j, |A i j|) + |b i| ≤ 5) (j : Fin n) :
    |(A.updateCol j b).det| ≤ (5:ℤ)^n := by
  apply sparseDet
  intro i
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun k => |A.updateCol j b i k|)
    (g := fun k => |A i k| + (if j = k then |b i| else 0)) (by
      intro k _
      rw [updateCol_apply]
      by_cases e : k = j
      · subst k; simp
      · simp [e,Ne.symm e])
  rw [Finset.sum_add_distrib] at h
  simpa using h.trans (by simpa using row i :
    (∑ k, |A i k|) + (∑ k : Fin n, if j = k then |b i| else 0) ≤ 5)

theorem castDet (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.det : ℝ) = (A.map (fun a => (a:ℝ))).det := by
  exact (Int.castRingHom ℝ).map_det A

theorem cramerScale (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℝ)
    (nz : A.det ≠ 0)
    (row : ∀ i, (∑ j, |A i j|) + |b i| ≤ 5)
    (sol : ∀ i, ∑ j, x j * (A i j : ℝ) = (b i:ℝ)) :
    ∃ (z : Fin n → ℤ) (k : ℤ), 1 ≤ k ∧
      ∀ j, |z j| ≤ 5^n ∧ (z j : ℝ) = (k:ℝ) * x j := by
  have h (j : Fin n) : ((A.updateCol j b).det : ℝ) = x j * (A.det : ℝ) := by
    rw [castDet,castDet]
    let M := A.map (fun a => (a:ℝ))
    have e : (A.updateCol j b).map (fun a => (a:ℝ)) =
        M.updateCol j (fun i => ∑ l, x l • M i l) := by
      ext i l
      simp only [M,map_apply,updateCol_apply,smul_eq_mul,sol]
      split <;> rfl
    rw [e]
    exact det_updateCol_sum M j x
  by_cases pos : 0 < A.det
  · exact ⟨fun j => (A.updateCol j b).det,A.det,by omega,
      fun j => ⟨replaced A b row j,(h j).trans (mul_comm _ _)⟩⟩
  · refine ⟨fun j => -(A.updateCol j b).det,-A.det,by omega,fun j => ⟨?_,?_⟩⟩
    · rw [abs_neg]; exact replaced A b row j
    · simp only [Int.cast_neg,h,mul_neg,mul_comm]

theorem preserveRows (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℝ) (nz : A.det ≠ 0)
    (row : ∀ i, (∑ j, |A i j|) + |b i| ≤ 5)
    (sol : ∀ i, ∑ j, x j * (A i j : ℝ) = (b i:ℝ)) :
    ∃ z : Fin n → ℤ, (∀ j, |z j| ≤ 5^n) ∧
      ∀ c : Fin n → ℤ,
        ((∑ j, x j * (c j:ℝ)) = 0 → (∑ j, z j * c j) = 0) ∧
        (0 < (∑ j, x j * (c j:ℝ)) → 1 ≤ (∑ j, z j * c j)) := by
  obtain ⟨z,k,hk,h⟩ := cramerScale A b x nz row sol
  refine ⟨z,fun j => (h j).1,fun c => ?_⟩
  have eq : ((∑ j, z j * c j : ℤ):ℝ) = (k:ℝ) * ∑ j, x j * (c j:ℝ) := by
    rw [Int.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [Int.cast_mul,(h j).2,mul_assoc])
  constructor
  · intro e
    rw [e,mul_zero] at eq
    exact_mod_cast eq
  · intro e
    have pos : (0:ℝ) < ((∑ j, z j * c j : ℤ):ℝ) := by
      rw [eq]; exact mul_pos (by exact_mod_cast (show 0 < k by omega)) e
    have hp : 0 < (∑ j, z j * c j : ℤ) := by exact_mod_cast pos
    omega
#print axioms preserveRows
end BitScale



namespace BitScale
open Matrix
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Point (n : ℕ) := Fin n → ℝ
def eval (x : Point n) (r : Row n) : ℝ := ∑ i, x i * (r i : ℝ)

theorem direction (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    ∃ v : Point n, ∀ r : Row n, eval v r = ((A.updateRow i r).det : ℝ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let c := fun j : Fin (n+1) =>
      (-1:ℤ)^(i.val+j.val) * (A.submatrix i.succAbove j.succAbove).det
    refine ⟨fun j => (c j:ℝ),fun r => ?_⟩
    rw [det_succ_row _ i,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    have eq : (A.updateRow i r).submatrix i.succAbove j.succAbove =
        A.submatrix i.succAbove j.succAbove := by
      ext a b
      simp [updateRow_apply,Fin.succAbove_ne]
    rw [eq]
    simp only [c,updateRow_self,Int.cast_mul]
    ring

theorem line (x v : Point n) (t : ℝ) (r : Row n) :
    eval (fun j => x j + t * v j) r = eval x r + t * eval v r := by
  simp only [eval,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

def feasible {ι : Type} (a : ι → Row n) (b : ι → ℤ) (x : Point n) :=
  ∀ i, (b i : ℝ) ≤ eval x (a i)

theorem boundary {ι : Type} [Fintype ι] (a : ι → Row n) (b : ι → ℤ) (x v : Point n)
    (h : feasible a b x) (ex : ∃ i, eval v (a i) < 0) :
    ∃ t : ℝ, feasible a b (fun j => x j + t*v j) ∧
      ∃ i, eval v (a i) ≠ 0 ∧ eval (fun j => x j + t*v j) (a i) = b i := by
  classical
  let S := Finset.univ.filter (fun i => eval v (a i) < 0)
  let f := fun i => (eval x (a i) - b i) / (-eval v (a i))
  obtain ⟨i,hi⟩ := ex
  obtain ⟨k,hk,best⟩ := Finset.exists_min_image S f ⟨i,by simp [S,hi]⟩
  have neg : eval v (a k) < 0 := (Finset.mem_filter.mp hk).2
  have hp : 0 ≤ f k := div_nonneg (sub_nonneg.mpr (h k)) (neg_nonneg.mpr neg.le)
  refine ⟨f k,?_,k,neg.ne,?_⟩
  · intro l
    rw [line]
    by_cases g : eval v (a l) < 0
    · have le := (le_div_iff₀ (neg_pos.mpr g)).mp (best l (by simp [S,g]))
      linarith
    · linarith [h l,mul_nonneg hp (le_of_not_gt g)]
  · rw [line]
    have e : f k * -eval v (a k) = eval x (a k) - b k :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr neg.ne)
    linarith
end BitScale
namespace BitScale
open Matrix
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem move (a : ι → Row n) (b : ι → ℤ) (x v : Point n) (r : Row n)
    (h : feasible a b x) (nonzero : eval v r ≠ 0) :
    ∃ (t : ℝ) (u : Row n) (c : ℤ), feasible a b (fun j => x j + t*v j) ∧
      eval v u ≠ 0 ∧ eval (fun j => x j + t*v j) u = c ∧
      ((u = r ∧ c = 0) ∨ ∃ i, u = a i ∧ c = b i) := by
  classical
  by_cases neg : ∃ i, eval v (a i) < 0
  · obtain ⟨t,ok,i,nz,eq⟩ := boundary a b x v h neg
    exact ⟨t,a i,b i,ok,nz,eq,.inr ⟨i,rfl,rfl⟩⟩
  by_cases pos : ∃ i, 0 < eval v (a i)
  · have rev (u : Row n) : eval (-v) u = -eval v u := by
      simp [eval,Finset.sum_neg_distrib]
    obtain ⟨i,hi⟩ := pos
    obtain ⟨t,ok,k,nz,eq⟩ := boundary a b x (-v) h ⟨i,by rw [rev]; linarith⟩
    rw [rev] at nz
    refine ⟨-t,a k,b k,?_,neg_ne_zero.mp nz,?_,.inr ⟨k,rfl,rfl⟩⟩
    · simpa only [Pi.neg_apply,mul_neg,neg_mul] using ok
    · simpa only [Pi.neg_apply,mul_neg,neg_mul] using eq
  · let t := -eval x r / eval v r
    refine ⟨t,r,0,?_,nonzero,?_,.inl ⟨rfl,rfl⟩⟩
    · intro j
      have e := le_antisymm (le_of_not_gt (fun g => pos ⟨j,g⟩))
        (le_of_not_gt (fun g => neg ⟨j,g⟩))
      rw [line,e,mul_zero,add_zero]
      exact h j
    · rw [line,show t * eval v r = -eval x r from div_mul_cancel₀ _ nonzero]
      simp

theorem basisPoint (a : ι → Row n) (b : ι → ℤ)
    (sparse : ∀ i, (∑ j, |a i j|) + |b i| ≤ 5)
    (ex : ∃ x, feasible a b x) (k : ℕ) (hk : k ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (x : Point n),
      feasible a b x ∧ A.det ≠ 0 ∧
      (∀ i, (∑ j, |A i j|) + |d i| ≤ 5) ∧
      (∀ i : Fin n, i.val < k → eval x (A i) = d i) := by
  induction k with
  | zero =>
    obtain ⟨x,h⟩ := ex
    refine ⟨1,fun _ => 0,x,h,by simp,?_,by simp⟩
    intro i
    simp [Matrix.one_apply,apply_ite abs]
  | succ k ih =>
    obtain ⟨A,d,x,h,nz,size,fixed⟩ := ih (by omega)
    let i : Fin n := ⟨k,hk⟩
    obtain ⟨v,dir⟩ := direction A i
    have active : eval v (A i) ≠ 0 := by rw [dir,updateRow_eq_self]; exact_mod_cast nz
    obtain ⟨t,u,c,ok,nu,eq,kind⟩ := move a b x v (A i) h active
    refine ⟨A.updateRow i u, Function.update d i c,fun j => x j+t*v j,ok,?_,?_,?_⟩
    · rw [dir] at nu
      exact_mod_cast nu
    · intro j
      by_cases e : j = i
      · subst j
        rw [updateRow_self,Function.update_self]
        rcases kind with ⟨rfl,rfl⟩|⟨z,rfl,rfl⟩
        · have g := size i
          linarith [abs_nonneg (d i),abs_zero (α:=ℤ)]
        · exact sparse z
      · simp only [updateRow_ne e,Function.update_of_ne e]
        exact size j
    · intro j hj
      by_cases e : j = i
      · subst j; rw [updateRow_self,Function.update_self]; exact eq
      · have z : eval v (A j) = 0 := by
          rw [dir,det_updateRow_eq_zero e]; simp
        rw [updateRow_ne e,Function.update_of_ne e,line,z,mul_zero,add_zero]
        exact fixed j (by have ne : j.val ≠ k := fun he => e (Fin.ext he); omega)

theorem boundedSystem (a : ι → Row n) (b : ι → ℤ)
    (sparse : ∀ i, (∑ j, |a i j|) + |b i| ≤ 5)
    (positive : ∀ i, 0 ≤ b i)
    (ex : ∃ x, feasible a b x) :
    ∃ z : Row n, (∀ j, |z j| ≤ 5^n) ∧ ∀ i, b i ≤ ∑ j, z j * a i j := by
  obtain ⟨A,d,x,h,nz,size,fixed⟩ := basisPoint a b sparse ex n le_rfl
  obtain ⟨z,k,hk,eq⟩ := cramerScale A d x nz size (fun i => fixed i i.isLt)
  refine ⟨z,fun j => (eq j).1,fun i => ?_⟩
  have e : ((∑ j, z j * a i j : ℤ):ℝ) = (k:ℝ) * eval x (a i) := by
    rw [Int.cast_sum,eval,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [Int.cast_mul,(eq j).2,mul_assoc])
  have p : (1:ℝ) ≤ k := by exact_mod_cast hk
  have q : (0:ℝ) ≤ b i := by exact_mod_cast positive i
  have r := mul_le_mul_of_nonneg_right p (q.trans (h i))
  have win : (b i:ℝ) ≤ ((∑ j, z j * a i j : ℤ):ℝ) := by rw [e]; linarith [h i]
  exact_mod_cast win
#print axioms boundedSystem
end BitScale


namespace BitScale
variable {n : ℕ}

def unitRow (i : Fin n) : Row n := fun j => if i = j then 1 else 0
def cmpRow (a b c d : Fin n) : Row n :=
  fun j => unitRow a j - unitRow b j - (unitRow c j - unitRow d j)

theorem cmpSize (a b c d : Fin n) : ∑ j, |cmpRow a b c d j| ≤ 4 := by
  have one (i : Fin n) : ∑ j, |unitRow i j| = 1 := by simp [unitRow,apply_ite abs]
  have h : ∀ j, |cmpRow a b c d j| ≤ |unitRow a j| + |unitRow b j| +
      (|unitRow c j| + |unitRow d j|) := by
    intro j
    unfold cmpRow
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
  have t := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_add_distrib,one] at t
  omega

theorem cmpReal (x : Point n) (a b c d : Fin n) :
    eval x (cmpRow a b c d) = x a - x b - (x c - x d) := by
  simp [eval,cmpRow,unitRow,mul_sub,Finset.sum_sub_distrib,mul_ite]

theorem cmpInt (x : Row n) (a b c d : Fin n) :
    ∑ j, x j * cmpRow a b c d j = x a - x b - (x c - x d) := by
  simp [cmpRow,unitRow,mul_sub,Finset.sum_sub_distrib,mul_ite]

theorem normalize {ι : Type} [Fintype ι] (a : ι → Row n) (x : Point n)
    (nonneg : ∀ i, 0 ≤ eval x (a i)) :
    ∃ y, feasible a (fun i => if 0 < eval x (a i) then 1 else 0) y := by
  classical
  let S := Finset.univ.filter fun i => 0 < eval x (a i)
  by_cases ex : S.Nonempty
  · obtain ⟨k,hk,small⟩ := Finset.exists_min_image S (fun i => eval x (a i)) ex
    have hp := (Finset.mem_filter.mp hk).2
    refine ⟨fun j => (eval x (a k))⁻¹ * x j,?_⟩
    intro i
    have e : eval (fun j => (eval x (a k))⁻¹ * x j) (a i) =
        (eval x (a k))⁻¹ * eval x (a i) := by
      simp only [eval,Finset.mul_sum,mul_assoc]
    rw [e]
    dsimp only
    split
    · rename_i h
      rw [Int.cast_one]
      exact (inv_mul_cancel₀ hp.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (small i (by simp [S,h])) (inv_pos.mpr hp).le)
    · rw [Int.cast_zero]; exact mul_nonneg (inv_pos.mpr hp).le (nonneg i)
  · refine ⟨x,fun i => ?_⟩
    have h : ¬ 0 < eval x (a i) := fun g => ex ⟨i,by simp [S,g]⟩
    simpa [h] using nonneg i

theorem orderCompression (x : Point n) :
    ∃ z : Row n, (∀ j, |z j| ≤ 5^n) ∧
      ∀ a b c d, (x a - x b ≤ x c - x d ↔ z a - z b ≤ z c - z d) := by
  let I := {i : Fin n × Fin n × Fin n × Fin n //
    x i.2.2.1 - x i.2.2.2 ≤ x i.1 - x i.2.1}
  let A := fun i : I => cmpRow i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2
  let B := fun i : I => if 0 < eval x (A i) then (1:ℤ) else 0
  have nn (i : I) : 0 ≤ eval x (A i) := by
    unfold A; rw [cmpReal]; exact sub_nonneg.mpr i.property
  have sparse (i : I) : (∑ j, |A i j|) + |B i| ≤ 5 := by
    have g : (∑ j, |A i j|) ≤ 4 := cmpSize _ _ _ _
    unfold B; split <;> norm_num <;> omega
  obtain ⟨z,size,sol⟩ := boundedSystem A B sparse (by intro i; unfold B; split <;> norm_num <;> omega)
    (normalize A x nn)
  have keep (a b c d : Fin n) (h : x c - x d ≤ x a - x b) :
      (if 0 < x a - x b - (x c - x d) then (1:ℤ) else 0) ≤ z a - z b - (z c - z d) := by
    have g := sol ⟨(a,b,c,d),h⟩
    simpa only [A,B,cmpInt,cmpReal] using g
  refine ⟨z,size,fun a b c d => ?_⟩
  constructor
  · intro h
    have u := keep c d a b h
    split at u <;> omega
  · intro h
    by_contra! g
    have u := keep a b c d g.le
    rw [ite_eq_left (sub_pos.mpr g)] at u
    omega
#print axioms orderCompression
end BitScale
