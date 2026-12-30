import EntropyOptions
namespace KleinSwap.Entropy
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
def outsideEdges (E : Finset (V × V)) (H : Finset V) :=
  E.filter fun e => e.1 ∉ H ∧ e.2 ∉ H
def extraOptions (E F : Finset (V × V)) (H : Finset V) (i : V × V) :=
  univ.filter fun z => (i.1,z) ∈ outsideEdges E H ∨ (z,i.2) ∈ F

theorem extraRead (P : Interior V) (ok : Proper P) (i : V × V) (ne : P i ≠ [])
    (H : Finset V) (x : i.1 ∉ H) (bad : ¬∃ z ∈ H, P i = [z]) :
    neighbor P i false ∈ extraOptions (directMask P) (smallMask P) H i := by
  obtain ⟨a,h⟩ := firstOption P ok i ne
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases h with h|h
  · exact .inr h
  exact .inl (mem_filter.mpr ⟨(mem_filter.mp a).2.1,x,fun e => bad ⟨_,e,h⟩⟩)

theorem extraBudget (E F : Finset (V × V)) (H : Finset V) (N : Finset (V × V)) :
    ∑ i ∈ N, ((extraOptions E F H i).card:ℝ) ≤
      Fintype.card V*((outsideEdges E H).card+(F.card:ℝ)) := by
  let U := outsideEdges E H
  have one (x y z : V) :
      (if (x,z) ∈ U ∨ (z,y) ∈ F then (1:ℝ) else 0) ≤ arcVal U x z + arcVal F z y := by
    unfold arcVal
    by_cases a : (x,z) ∈ U <;> by_cases b : (z,y) ∈ F <;> norm_num [a,b]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ N) (fun _ _ _ => by positivity)).trans
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    show ((extraOptions E F H (x,y)).card:ℝ) ≤ ∑ z, (arcVal U x z + arcVal F z y) from by
      simpa [extraOptions,U] using sum_le_sum (s:=univ) fun z _ => one x y z).trans
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun y z => arcVal F z y)]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  rw [←totalMask F,←totalMask (outsideEdges E H),mul_add]
  exact le_rfl
#print axioms extraBudget
end KleinSwap.Entropy
