import AffineCost
import AffineUpper

namespace KleinSwap.Affine
open Finset
variable {q k n : ℕ} [NeZero q]

theorem straightCost (k n d i : ℕ) (x b : ZMod q) (h : b.val ≤ d) (le : i+n ≤ k) :
    cost (price k d) (trip k n i x (fun _ => b)) =
      n * base k d + n * (b.val:ℝ)^2 := by
  induction n generalizing i x with
  | zero => simp [cost,trip]
  | succ n ih =>
    have e : (pt k (i+1) (x+b)).1.val = (pt k i x).1.val + 1 := by
      simp [pt, min_eq_left (by omega : i ≤ k),min_eq_left (by omega : i+1 ≤ k)]
    rw [trip]
    change price k d (pt k i x, pt k (i+1) (x+b)) +
      cost (price k d) (trip k n (i+1) (x+b) (fun _ => b)) = _
    rw [advance d e,ih _ _ (by omega)]
    simp only [pt,add_sub_cancel_left,fee,ite_eq_left h,Nat.cast_add,Nat.cast_one]
    ring

theorem noWrap (f : Fin k → ZMod q) (b : ZMod q) (d : ℕ) (bd : b.val ≤ d)
    (good : ∀ i, (f i).val ≤ d) (kd : k*d < q) (same : ∑ i, f i = (k:ZMod q)*b) :
    ∑ i, (f i).val = k*b.val := by
  have left : ∑ i, (f i).val < q := by
    apply lt_of_le_of_lt _ kd
    simpa using sum_le_sum (s:=univ) (fun i _ => good i)
  have right : k*b.val < q := lt_of_le_of_lt (Nat.mul_le_mul_left _ bd) kd
  have eq : ((∑ i, (f i).val : ℕ) : ZMod q) = ((k*b.val : ℕ):ZMod q) := by
    simpa only [Nat.cast_sum,ZMod.natCast_zmod_val,Nat.cast_mul] using
      (show ((∑ i, (f i).val : ℕ) : ZMod q) = ((k*b.val : ℕ):ZMod q) by
        rw [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val]; simp only [ZMod.natCast_zmod_val,same])
  have e := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt left,ZMod.val_natCast_of_lt right] at e

theorem equalSteps (f : Fin k → ZMod q) (b : ZMod q)
    (sum : ∑ i, (f i).val = k*b.val)
    (sq : (∑ i, ((f i).val:ℝ)^2) ≤ k * (b.val:ℝ)^2) :
    f = fun _ => b := by
  have sum' : (∑ i, ((f i).val:ℝ)) = k * (b.val:ℝ) := by exact_mod_cast sum
  have small : ∑ i, (((f i).val:ℝ) - b.val)^2 ≤ 0 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.sum_mul,←Finset.mul_sum,sum',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  have zero := (Finset.sum_eq_zero_iff_of_nonneg
    (s:=univ) (f:=fun i => (((f i).val:ℝ) - b.val)^2) (fun i _ => sq_nonneg _)).mp
      (le_antisymm small (sum_nonneg (fun _ _ => sq_nonneg _)))
  funext i
  have r : ((f i).val:ℝ) = b.val := by
    have := zero i (mem_univ _)
    nlinarith
  have rr : (f i).val = b.val := by exact_mod_cast r
  exact (ZMod.natCast_zmod_val (f i)).symm.trans
    ((congrArg (fun n : ℕ => (n:ZMod q)) rr).trans (ZMod.natCast_zmod_val b))

theorem realizeDir (und : Bool) (d : ℕ) (kd : k*d < q) (x b : ZMod q) (bd : b.val ≤ d) :
    Unique (graph und) (price k d) (pt k 0 x) (pt k k (x+k*b)) (affine k x b) := by
  constructor
  · simpa [affine,nsmul_eq_mul] using tripWalk und (fun _ : Fin k => b) 0 x (k:=k) (by simp)
  · intro p h ne
    rw [affine,straightCost _ _ _ _ _ _ bd (by simp)]
    apply lt_of_not_ge
    intro le
    have pb : 0 < base k d := by unfold base; positivity
    have b' : (b.val:ℝ) ≤ d := by exact_mod_cast bd
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) b' 2)
      (Nat.cast_nonneg (α:=ℝ) k)
    have cheap : cost (price k d) p < ((k:ℝ)+1)*base k d := by
      unfold base at *
      linarith
    have ll : p.length ≤ k := by
      by_contra! g
      have gt : (k:ℝ)+1 ≤ p.length := by exact_mod_cast g
      exact (not_le.mpr cheap) ((mul_le_mul_of_nonneg_right gt pb.le).trans (payAll d p))
    have lv := layers h
    simp [pt] at lv
    have eq : p.length = k := by omega
    have r := recover d h (by simp [pt,ll]) cheap
    rw [eq] at r
    obtain ⟨f,good,fin,same,bill⟩ := r
    have ef : (∑ i, f i) = (k:ZMod q)*b := (add_left_cancel (a:=x) fin).symm
    have steps := equalSteps f b (noWrap f b d bd good kd ef)
      (by linarith only [le,bill])
    apply ne
    rw [steps] at same
    exact same.symm

theorem lower (hp : q.Prime) (hk : 2 ≤ k) (und : Bool) :
    ∃ S : Finset (ZMod q), S.card = 1 + (q-1)/k ∧ Good k und S := by
  let d := (q-1)/k
  have kd : k*d < q := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by have := hp.pos;omega)
  have dq : d < q := by
    have t : 1*d ≤ k*d := Nat.mul_le_mul_right _ (by omega)
    omega
  let cv : ℕ → ZMod q := fun n => n
  let S := (range (d+1)).image cv
  have v (n) (h : n ∈ range (d+1)) : (cv n).val = n :=
    ZMod.val_natCast_of_lt (by have := mem_range.mp h; omega)
  have inj : Set.InjOn cv ↑(range (d+1)) := by
    intro i hi j hj e
    exact (v _ hi).symm.trans ((congrArg ZMod.val e).trans (v _ hj))
  refine ⟨S,?_,price k d,?_,fun _ => symm d,?_⟩
  · unfold S
    rw [card_image_of_injOn inj,card_range,add_comm]
  · intro x y _
    exact lt_of_lt_of_le (by unfold base;positivity) (pay d x y)
  · intro b hb x
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
    exact realizeDir und d kd x _ (by rw [v n hn];have := mem_range.mp hn;omega)

theorem theoremSeven (hp : q.Prime) (hk : 2 ≤ k) (_ : k < q) (und : Bool) :
    (∀ S : Finset (ZMod q), Good k und S → S.card ≤ 1 + (q-1)/k) ∧
    (∃ S : Finset (ZMod q), S.card = 1 + (q-1)/k ∧ Good k und S) :=
  ⟨fun _ => upper hp hk,lower hp hk und⟩

#print axioms theoremSeven
end KleinSwap.Affine
