import EntropyLoss
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
theorem payLoss (A : Finset (Interior V)) (E F : Finset (V × V)) (H : Finset V)
    (r : Bool) (ok : ∀ P ∈ A, Proper P ∧ directMask P = E ∧ smallMask P = F)
    (diag : ∀ P ∈ A, ∀ i, P (i,i) = [])
    (rev : r = true → ∀ P ∈ A, ReverseOK P)
    (ha : A.Nonempty) (nk : E.card < pairsN V)
    (np : 0 < (Fintype.card V:ℝ)) (bp : 1 ≤ log (Fintype.card V))
    (ks : (E.card:ℝ)*log (Fintype.card V) ≤ 1000*pairsN V)
    (u : ℝ) (big : (pairsN V:ℝ)*(main (Fintype.card V)-u) ≤ (factor r:ℝ)*log A.card)
    (m : ℕ) (bad : ∀ P ∈ A, 2*m ≤ (away H P).card) :
    let n := (Fintype.card V:ℝ)
    m*log 2 + log n*E.card ≤ (pairsN V:ℝ)*(u+maskError (log n)) +
      log n*(2*turns (arcVal E)/n+2*(outsideEdges E H).card+4*F.card) := by
  classical
  let n := (Fintype.card V:ℝ)
  let W := turns (arcVal E)+n*((outsideEdges E H).card+2*(F.card:ℝ))
  have k : (E.card:ℝ) < pairsN V := by exact_mod_cast nk
  have wp : 0 < W := by
    have n0 : 0 < (activeMask E).card := by
      have eq : activeMask E = demand V \ E := by ext;simp [activeMask,demand]
      rw [eq];apply card_pos.mpr
      by_contra! h
      have z : demand V ⊆ E := by
        intro i hi;by_contra no;exact notMem_empty i (h ▸ mem_sdiff.mpr ⟨hi,no⟩)
      have := card_le_card z;rw [demandCard] at this;exact (not_le.mpr nk) this
    obtain ⟨P,h⟩ := ha
    apply lt_of_lt_of_le _ (listTotal E F H (activeMask E))
    apply sum_pos _ (card_pos.mp n0)
    intro i hi
    have ne : P i ≠ [] := by
      have z := (mem_filter.mp hi).2
      rw [←(ok P h).2.1] at z
      exact fun u => z.2 (mem_filter.mpr ⟨mem_univ _,z.1,u⟩)
    have v := (firstOption _ (ok P h).1 i ne).1
    rw [(ok P h).2.1,(ok P h).2.2] at v
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨.inl _,inl_mem_disjSum.mpr v⟩)
  have a := maskScore A E F H r ok diag rev ha nk m bad
  have z := scoreGap (by positivity) np bp k wp ks
    ((add_le_add_left big ((m:ℝ)*log 2)).trans a)
  have eq : 2*W/n = 2*turns (arcVal E)/n + 2*(outsideEdges E H).card + 4*F.card := by
    unfold W;have h : 0 < n := np;field_simp;ring
  rw [show 2*W/(Fintype.card V:ℝ) = _ from eq] at z
  exact z
#print axioms payLoss
end KleinSwap.Entropy
