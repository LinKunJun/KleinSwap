import EntropyFiber
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [Fintype V] [LinearOrder V]
theorem abundant (A : Finset (Interior V)) (E F : Finset (V × V))
    (r : Bool) (ok : ∀ P ∈ A, Proper P ∧ directMask P = E ∧ smallMask P = F)
    (diag : ∀ P ∈ A, ∀ i, P (i,i) = [])
    (rev : r = true → ∀ P ∈ A, ReverseOK P) (ha : A.Nonempty)
    (ε u : ℝ) (pe : 0 < ε) (es : ε ≤ 1/2)
    (big : (pairsN V:ℝ)*(main (Fintype.card V)-u) ≤ (factor r:ℝ)*log A.card)
    (n2 : 2 ≤ Fintype.card V) (bp : 2000 ≤ log (Fintype.card V))
    (tiny' : ∀ P ∈ A, tiny P) (close : ∀ P ∈ A, ¬Outlier (1/2) P)
    (hu : u ≤ ε^2/10000) (noise : maskError (log (Fintype.card V)) ≤ ε^2/10000)
    (large : 2 ≤ ε^6*log (Fintype.card V))
    (cost : 10/log (Fintype.card V) ≤ ε^2/10000)
    (cost' : log (Fintype.card V) ≤ (pairsN V:ℝ)*(ε^2/10000)) :
    ∃ P ∈ A, goodShape ε P := by
  let n := (Fintype.card V:ℝ)
  let b := log n
  let s := (pairsN V:ℝ)
  have n2' : 2 ≤ n := by unfold n;exact_mod_cast n2
  have np : 0 < n := by linarith
  have eq : s = n*(n-1) := by
    unfold s pairsN n;rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have sp : 0 < s := by rw [eq]; nlinarith
  have sn : s ≤ n^2 := by rw [eq]; nlinarith
  have p : 0 < b := by change 2000 ≤ b at bp;linarith
  obtain ⟨P,h⟩ := id ha
  obtain ⟨pr,e,f⟩ := ok P h
  have small := tiny' _ h
  unfold tiny at small;rw [e,f] at small
  have pk : (0:ℝ) < E.card := Nat.cast_pos.mpr (e ▸ positiveMask P pr n2)
  have near := close _ h
  unfold Outlier at near
  rw [e,←mul_div_assoc] at near
  have t := abs_lt.mp (lt_of_not_ge near)
  have lo : s/2 ≤ (E.card:ℝ)*b := by linarith only [(lt_div_iff₀ sp).mp (by linarith only [t.1] : 1/2 < b*E.card/s)]
  have up : (E.card:ℝ)*b ≤ 2*s := by linarith only [(div_lt_iff₀ sp).mp (by linarith only [t.2] : b*E.card/s < 2)]
  have ku : (E.card:ℝ) < s := by
    change 2000 ≤ b at bp
    nlinarith only [up,mul_le_mul_of_nonneg_right bp pk.le,pk]
  have nk : E.card < pairsN V := by unfold s at ku;exact_mod_cast ku
  have sparse : (E.card:ℝ) ≤ ε^6*n^2 := by
    apply le_of_mul_le_mul_right _ p
    change 2 ≤ ε^6*b at large
    linarith only [up,sn,mul_le_mul_of_nonneg_right large (sq_nonneg n)]
  have tpos : 0 < n/√(√b) := by positivity
  obtain ⟨m,round,pay⟩ := truncBoth A E F r ok diag rev ha nk b _ (by change 2000 ≤ b at bp;linarith) tpos np
  have fbound := smallTrunc (k:=(E.card:ℝ)) (s:=s) (f:=(F.card:ℝ)) (u:=u) (t:=(m:ℝ))
    np bp sp sn pk ku (by positivity) small.1.le small.2.le (by positivity)
    (by exact_mod_cast round) (le_sub_iff_add_le.mpr ((add_le_add_left big _).trans pay))
  have ml : error b (deviationCost b) ≤ ε^2/10000 := by
    have l := log_nonneg (by change 2000 ≤ b at bp;linarith : 1 ≤ b)
    have c : 0 ≤ maskCharge b := by unfold maskCharge;positivity
    change maskError b ≤ _ at noise;unfold maskError at noise;linarith
  refine fiberShape A E F r ok diag rev ha nk np (by linarith) ε u pe es big sparse up lo ?_
    (by linarith [sq_nonneg ε])
  change b ≤ s*(ε^2/10000) at cost'
  change 10/b ≤ _ at cost
  change (F.card:ℝ)*b ≤ ε^2*s/16
  change (F.card:ℝ)*b ≤ 108*s*(u+error b (deviationCost b)+10/b)+108*b at fbound
  linarith only [fbound,cost',mul_le_mul_of_nonneg_left hu sp.le,mul_le_mul_of_nonneg_left ml sp.le,
    mul_le_mul_of_nonneg_left cost sp.le,mul_nonneg (sq_nonneg ε) sp.le]
#print axioms abundant
end KleinSwap.Entropy
