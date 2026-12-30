import EntropyOutside
import UnorderedCount
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
def available (E F : Finset (V × V)) (H : Finset V) (i : V × V) :=
  (choices E F i).disjSum (extraOptions E F H i)

theorem listTotal (E F : Finset (V × V)) (H : Finset V) (N : Finset (V × V)) :
    ∑ i ∈ N, ((available E F H i).card:ℝ) ≤ turns (arcVal E) +
      Fintype.card V*((outsideEdges E H).card+2*(F.card:ℝ)) := by
  simp only [available,card_disjSum,Nat.cast_add,sum_add_distrib]
  linarith only [optionCost E F N,extraBudget E F H N]

theorem dupEntropy {I : Type} [DecidableEq I] (N : Finset I) (L : I → ℕ)
    (a m r : ℕ) (ap : 0 < a) (nn : N.Nonempty)
    (code : a^r*2^m ≤ ∏ i ∈ N,L i) (W : ℝ) (size : ∑ i ∈ N,(L i:ℝ) ≤ W) :
    (r:ℝ)*log a + m*log 2 ≤ N.card *log (W/N.card) := by
  have z : 0 < ∏ i ∈ N,L i := lt_of_lt_of_le (by positivity) code
  have u : (0:ℝ) < a := by positivity
  have pos (i : ↥N) : 0 < (L i:ℝ) := by
    by_contra! h
    have t : L i = 0 := by exact_mod_cast (le_antisymm h (by positivity))
    rw [prod_eq_zero i.property t] at z
    omega
  have v : (a:ℝ)^r*2^m ≤ ∏ i ∈ N,(L i:ℝ) := by exact_mod_cast code
  have lo := log_le_log (by positivity) v
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at lo
  have t := listCost (fun i : ↥N => (L i:ℝ)) W pos
    ((sum_attach N (fun i => (L i:ℝ))).le.trans size)
    (by rw [Fintype.card_coe];exact_mod_cast card_pos.mpr nn)
  have eq : (∏ i : ↥N,(L i:ℝ)) = ∏ i ∈ N,(L i:ℝ) := prod_attach N (fun i => (L i:ℝ))
  rw [Fintype.card_coe,eq] at t
  exact lo.trans t
#print axioms dupEntropy
end KleinSwap.Entropy
