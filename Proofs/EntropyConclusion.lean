import EntropyJoint
namespace KleinSwap.Entropy
open Real Finset Filter Topology BitScale
theorem strictForEverySize (n : ℕ) (big : 6 ≤ n) :
    ∃ (V : Type) (_ : Fintype V), Fintype.card V = n ∧
      ∃ A : Finset (Family V), 2^((n/3)^2) ≤ A.card ∧
        ∀ P ∈ A, Reversible P ∧ ∃ w : Edge V → ℝ, (∀ e, 0 < w e) ∧
          (∀ x y, w (x,y)=w (y,x)) ∧ ∀ x y, Unique full w x y (P x y) := by
  let m := n/3
  obtain ⟨a,A,b,c⟩ := strictLower m (Fin (n-1-2*m))
  rw [Fintype.card_fin] at a
  refine ⟨StarV m (Fin (n-1-2*m)),inferInstance,?_,A,b.ge,c⟩
  rw [a];unfold m;omega
#print axioms strictForEverySize
#print axioms strictCount
#print axioms orderedAndUnordered
#print axioms typicalSystems

open scoped Classical
noncomputable section
private def tol (j : ℕ) := 1/((j:ℝ)+2)
private theorem tolPos (j : ℕ) : 0 < tol j := by unfold tol;positivity
private theorem tolSmall (j : ℕ) : tol j ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by simp)
private theorem tolZero : Tendsto tol atTop (𝓝 0) := by
  have g : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro j;linarith
  exact g.inv_tendsto_atTop.congr' (Eventually.of_forall (fun j => (one_div ((j:ℝ)+2)).symm))

theorem diagonalChoice (f : ℕ → ℕ → ℝ) (nn : ∀ j n, 0 ≤ f j n)
    (h : ∀ j, Tendsto (f j) atTop (𝓝 0)) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto (fun n => f (a n) n) atTop (𝓝 0) := by
  classical
  let S := fun n => (range (n+1)).filter (fun j => f j n ≤ tol j)
  let a := fun n => if e : (S n).Nonempty then (S n).max' e else 0
  have eventuallyMem (j) : ∀ᶠ n in atTop, j ∈ S n := by
    filter_upwards [eventually_ge_atTop j,(h j).eventually (gt_mem_nhds (tolPos j))] with n l b
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),b.le⟩
  have high : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventuallyMem j] with n m
    have e : (S n).Nonempty := ⟨j,m⟩
    unfold a;rw [dite_eq_left e]
    exact le_max' _ _ m
  refine ⟨a,high,squeeze_zero' (Eventually.of_forall (fun n => nn _ _)) ?_ (tolZero.comp high)⟩
  filter_upwards [eventuallyMem 0] with n m
  have e : (S n).Nonempty := ⟨0,m⟩
  have u : a n ∈ S n := by unfold a;rw [dite_eq_left e];exact max'_mem _ _
  exact (mem_filter.mp u).2

/-- Joint typical structure with one deterministic tolerance tending to zero. -/
theorem theorem12Structure (r t : Bool) :
    ∃ (ε : ℕ → ℝ) (B : ∀ n : ℕ, Finset (Family (Labels n))),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ((B n).card:ℝ)/(countAll r t n:ℝ)) atTop (𝓝 0) ∧
      ∀ n, letI := labelOrder n
        ∀ P ∈ validTable r t (Labels n) \ B n, let E := directMask (inside P)
          |log (Fintype.card (Labels n))*((E.card:ℝ)/pairsN (Labels n))-1| < (ε n) ∧
          ∃ H : Finset (Labels n),
          (∀ i ∈ H, (1-2*(ε n))*(Fintype.card (Labels n):ℝ) ≤ incoming (arcVal E) i ∧
           (1-2*(ε n))*(Fintype.card (Labels n):ℝ) ≤ outgoing (arcVal E) i) ∧
          (1/2-4*(ε n))*E.card ≤ (Fintype.card (Labels n):ℝ)*H.card ∧
          (Fintype.card (Labels n):ℝ)*H.card ≤ (1/2+2*(ε n))*E.card ∧
          ((outsideEdges E H).card:ℝ) ≤ 9*(ε n)*E.card ∧
          ∃ drop ⊆ demand (Labels n), (drop.card:ℝ) ≤ 4*E.card+200*(ε n)*pairsN (Labels n)+2 ∧
            ∃ w : Edge (Labels n) → ℝ, (∀ e, 1 ≤ w e) ∧
              (r=true → ∀ x y, w (x,y)=w (y,x)) ∧
              ∀ e ∈ demand (Labels n) \ drop, (∃ v ∈ H, inside P e = [v]) ∧
                Optimal full w e.1 e.2 (P e.1 e.2) := by
  choose B prob valid using fun j => typicalSystems r t (tolPos j) (tolSmall j)
  obtain ⟨a,g,z⟩ := diagonalChoice (fun j n => ((B j n).card:ℝ)/(countAll r t n:ℝ))
    (fun _ _ => by positivity) prob
  exact ⟨tol ∘ a,fun n => B (a n) n,tolZero.comp g,z,fun n => valid (a n) n⟩
#print axioms theorem12Structure
end
end KleinSwap.Entropy
