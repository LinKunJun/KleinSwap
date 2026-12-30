import EntropyBalanced
import EntropyStability
namespace KleinSwap.Entropy
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
def choices (E F : Finset (V × V)) (i : V × V) :=
  univ.filter fun z => (i.1,z) ∈ E ∧ ((z,i.2) ∈ E ∨ (z,i.2) ∈ F)

theorem firstOption (P : Interior V) (ok : Proper P) (i : V × V) (ne : P i ≠ []) :
    neighbor P i false ∈ choices (directMask P) (smallMask P) i ∧
    ((neighbor P i false,i.2) ∈ smallMask P ∨ P i = [neighbor P i false]) := by
  obtain ⟨x,y⟩ := i
  cases g : P (x,y) with
  | nil => contradiction
  | cons u q =>
    obtain ⟨head,tail,xu⟩ := ok.first _ _ _ _ g
    have a : neighbor P (x,y) false = u := by simp [neighbor,g]
    rw [a]
    have ux : (x,u) ∈ directMask P := by simp [directMask,head,xu]
    by_cases h : q = []
    · rw [h] at g tail ⊢
      have yz := (ok.last x y u [] g).2.2
      exact ⟨mem_filter.mpr ⟨mem_univ _,ux,.inl (by simp [directMask,tail,Ne.symm yz])⟩,.inr rfl⟩
    have z : (u,y) ∈ smallMask P := by
      refine mem_filter.mpr ⟨mem_univ _,(x,y),true,?_,?_⟩
      · rw [g];have := List.length_pos_of_ne_nil h;simp;omega
      · simp [omitChild,rightTrunc,a]
    exact ⟨mem_filter.mpr ⟨mem_univ _,ux,.inr z⟩,.inl z⟩

theorem optionCost (E F : Finset (V × V)) (N : Finset (V × V)) :
    ∑ i ∈ N, ((choices E F i).card:ℝ) ≤ turns (arcVal E) + Fintype.card V*(F.card:ℝ) := by
  have one (x y z : V) :
      (if (x,z) ∈ E ∧ ((z,y) ∈ E ∨ (z,y) ∈ F) then (1:ℝ) else 0) ≤
        arcVal E x z*arcVal E z y + arcVal F z y := by
    unfold arcVal
    by_cases a : (x,z) ∈ E <;> by_cases b : (z,y) ∈ E <;>
      by_cases c : (z,y) ∈ F <;> norm_num [a,b,c]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ N) (fun _ _ _ => by positivity)).trans
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    show ((choices E F (x,y)).card:ℝ) ≤ ∑ z, (arcVal E x z*arcVal E z y + arcVal F z y) from by
      simpa [choices] using sum_le_sum (s:=univ) fun z _ => one x y z).trans
  simp only [sum_add_distrib]
  simp_rw [sum_comm (f:=fun y z => arcVal E _ z*arcVal E z y)]
  rw [sum_comm (f:=fun x z => ∑ y, arcVal E x z*arcVal E z y),
      sum_comm (f:=fun y z => arcVal F z y)]
  simp only [←mul_sum,←sum_mul,sum_const,card_univ,nsmul_eq_mul]
  rw [←totalMask F]
  exact le_rfl
#print axioms optionCost
end KleinSwap.Entropy
