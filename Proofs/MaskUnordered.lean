import MaskOrdered
import UnorderedCount
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
theorem unorderedSmall (A : Finset (Interior V))
    (ok : ∀ P ∈ A, Proper P ∧ ReverseOK P ∧ tiny P)
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ exp ((pairsN V:ℝ)/2 *
      (main (Fintype.card V) + (maskError (log (Fintype.card V))+2*maskCharge (log (Fintype.card V))))) := by
  let n := (Fintype.card V:ℝ)
  let s := (pairsN V:ℝ)
  let b := log n
  have n2 : 2 ≤ Fintype.card V := by
    by_contra! h
    rcases show Fintype.card V = 0 ∨ Fintype.card V = 1 by omega with t|t <;>
      norm_num [t] at hn
  have n2' : 2 ≤ n := by unfold n; exact_mod_cast n2
  have np : 0 < n := by linarith
  have eq : s = n*(n-1) := by
    unfold s pairsN n
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have sp : 0 < s := by rw [eq]; nlinarith
  have sn : s ≤ n^2 := by rw [eq]; nlinarith
  have sz : (Fintype.card (V × V):ℝ) ≤ 2*s := by
    rw [Fintype.card_prod,Nat.cast_mul,eq]
    change n*n ≤ 2*(n*(n-1));nlinarith
  change 2000 ≤ b at hn
  have bp : 1 ≤ b := by linarith
  have b0 : 0 < b := by linarith
  let τ := n/√(√b)
  have tp : 0 < τ := by unfold τ; positivity
  apply le_trans (b:=exp (s/2*(main n + error b (deviationCost b))+2*s*maskCharge b))
  · apply across A directMask smallMask _ _ _ sz bp
    · intro x m
      obtain ⟨d,f⟩ := (ok x m).2.2
      exact ⟨(le_div_iff₀ b0).mpr d.le,(le_div_iff₀ b0).mpr f.le⟩
    · intro E F B h
      have conditions (P) (m : P ∈ B) :
          Proper P ∧ ReverseOK P ∧ directMask P = E ∧ smallMask P = F := by
        obtain ⟨a,c⟩ := mem_filter.mp m
        exact ⟨(ok P a).1,(ok P a).2.1,Prod.mk.inj c⟩
      obtain ⟨P,m⟩ := id h
      obtain ⟨proper,_,d,f⟩ := conditions P m
      have k : 0 < E.card := d ▸ positiveMask P proper n2
      have sm := (ok P (mem_filter.mp m).1).2.2
      unfold tiny at sm
      rw [d,f] at sm
      have pk : (0:ℝ) < E.card := Nat.cast_pos.mpr k
      have lt : (E.card:ℝ) < s := by
        have cost : (E.card:ℝ)*b < 1000*s := sm.1
        linarith [mul_le_mul_of_nonneg_left hn pk.le]
      have small : E.card < pairsN V := by unfold s at lt; exact_mod_cast lt
      have a := fixedMaskUnordered B E F τ tp h conditions small
      dsimp only at a
      rw [Nat.cast_sub small.le] at a
      have high := a.trans (fixedUpper n s _ _ np bp sp sn pk lt (by positivity) sm.1.le sm.2.le)
      change 2*log (B.card:ℝ) ≤ s*(main n + error b (deviationCost b)) at high
      linarith only [high]
  · apply le_of_eq
    congr 1
    change _ = s/2*(main n + (maskError b+2*maskCharge b))
    unfold maskError
    ring
#print axioms unorderedSmall
end KleinSwap.Entropy
