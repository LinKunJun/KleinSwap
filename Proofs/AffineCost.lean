import Affine
namespace KleinSwap.Affine
open Finset
variable {q k n : ℕ} [NeZero q]
noncomputable def base (k d : ℕ) : ℝ := 1 + (k:ℝ)*(d:ℝ)^2

noncomputable def fee (k d : ℕ) (b : ZMod q) : ℝ :=
  if b.val ≤ d then base k d + (b.val:ℝ)^2 else ((k:ℝ)+1)*base k d

noncomputable def price (k d : ℕ) (e : Edge (V q k)) : ℝ :=
  if e.1.1 < e.2.1 then fee k d (e.2.2-e.1.2)
  else if e.2.1 < e.1.1 then fee k d (e.1.2-e.2.2) else base k d

theorem symm (d : ℕ) (x y : V q k) : price k d (x,y) = price k d (y,x) := by
  unfold price; dsimp
  rcases lt_trichotomy x.1 y.1 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h]
  · simp [h,not_lt.mpr h.le]

theorem lowerFee (k d : ℕ) (b : ZMod q) : base k d ≤ fee k d b := by
  have u : 0 < base k d := by unfold base; positivity
  unfold fee
  split
  · simp [sq_nonneg]
  · linarith [show 0 ≤ k*base k d by positivity]

theorem pay (d : ℕ) (x y : V q k) : base k d ≤ price k d (x,y) := by
  unfold price
  split
  · exact lowerFee _ _ _
  · split
    · exact lowerFee _ _ _
    · exact le_rfl

theorem advance (d : ℕ) {x y : V q k} (h : y.1.val = x.1.val+1) :
    price k d (x,y) = fee k d (y.2-x.2) := by
  have e : x.1 < y.1 := Fin.lt_def.mpr (by omega)
  simp [price,e]

theorem payAll (d : ℕ) (p : Route (V q k)) :
    (p.length:ℝ)*base k d ≤ cost (price k d) p := by
  induction p with
  | nil => simp [cost]
  | cons a p ih =>
    have f := pay d a.1 a.2
    change base k d ≤ price k d a at f
    change _ ≤ price k d a + cost (price k d) p
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem layers {und : Bool} {x y : V q k} {p}
    (h : Walk (graph und) x y p) : y.1.val ≤ x.1.val + p.length := by
  induction h with
  | nil => simp
  | step e _ ih =>
    rw [List.length_cons]
    rcases e with f|⟨_,f⟩ <;> omega

theorem recover (d : ℕ) {und : Bool} {x y : V q k} {p}
    (h : Walk (graph und) x y p)
    (eq : x.1.val+p.length ≤ y.1.val)
    (cheap : cost (price k d) p < ((k:ℝ)+1)*base k d) :
    ∃ f : Fin p.length → ZMod q, (∀ i, (f i).val ≤ d) ∧
      y.2 = x.2 + ∑ i, f i ∧ p = trip k p.length x.1.val x.2 f ∧
      cost (price k d) p = (p.length:ℝ)*base k d + ∑ i, ((f i).val:ℝ)^2 := by
  induction h with
  | nil => exact ⟨Fin.elim0,fun i => Fin.elim0 i, by simp, rfl, by simp [cost]⟩
  | @step x u y p e tail ih =>
    have ub := layers tail
    rw [List.length_cons] at eq
    have forward : u.1.val = x.1.val+1 := by rcases e with f|⟨_,f⟩ <;> omega
    have addCost : cost (price k d) ((x,u)::p) = fee k d (u.2-x.2) + cost (price k d) p := by
      change price k d (x,u) + cost (price k d) p = _
      rw [advance d forward]
    rw [addCost] at cheap
    have gt : 0 < base k d := by unfold base; positivity
    have low := lowerFee k d (u.2-x.2)
    have costNonneg := (show 0 ≤ (p.length:ℝ)*base k d by positivity).trans (payAll d p)
    have small : (u.2-x.2).val ≤ d := by
      by_contra bad
      rw [fee,ite_eq_right bad] at cheap
      linarith
    obtain ⟨f,hf,endp,same,sum⟩ := ih (by omega) (by linarith)
    let g : Fin (p.length+1) → ZMod q := Fin.cons (u.2-x.2) f
    have zz : ∀ j, g (Fin.succ j) = f j := by intro j; simp [g]
    have xeq : pt k x.1.val x.2 = x := by
      refine Prod.ext ?_ rfl
      exact Fin.ext (min_eq_left (by omega))
    have ueq : pt k u.1.val u.2 = u := by
      refine Prod.ext ?_ rfl
      exact Fin.ext (min_eq_left (by omega))
    simp only [List.length_cons]
    refine ⟨g,?_,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa [g] using small
      | succ j => rw [zz]; exact hf _
    · rw [Fin.sum_univ_succ]
      simp only [zz,show g 0 = u.2 - x.2 by simp [g]]
      rw [←add_assoc,add_sub_cancel,endp]
    · rw [trip,xeq,←forward]
      simp only [zz,show g 0 = u.2 - x.2 by simp [g],add_sub_cancel,ueq]
      exact congrArg (List.cons (x,u)) same
    · rw [addCost,fee,ite_eq_left small,sum,Fin.sum_univ_succ]
      simp only [zz,show g 0 = u.2 - x.2 by simp [g],Nat.cast_add,Nat.cast_one]
      ring

#print axioms recover
end KleinSwap.Affine
