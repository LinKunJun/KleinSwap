import MaskCount
import EntropyBalanced

namespace KleinSwap.Entropy
open Finset Real
noncomputable def deviationCost (b : ℝ) := 4008000 / (b * √(√b))
noncomputable def maskError (b : ℝ) := error b (deviationCost b) + 2 * maskCharge b

theorem totalControl (n b s k f : ℝ) (np : 0 < n) (bp : 1 ≤ b)
    (sp : 0 < s) (sn : s ≤ n^2) (kp : 0 ≤ k) (ks : k*b ≤ 1000*s)
    (fs : f*b ≤ 1000*s) :
    let τ := n/√(√b)
    n*(k+(2*k/τ)^2)/2+2*τ*(k+f) ≤ n*(k+deviationCost b*s)/2 := by
  let t := √(√b)
  have b0 : 0 < b := by linarith
  have tp : 0 < t := by unfold t; positivity
  have e : t^4 = b := by
    unfold t
    rw [show 4=2*2 from rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt b0.le]
  have t1 : 1 ≤ t := by
    unfold t
    apply le_sqrt_of_sq_le; rw [one_pow]
    apply le_sqrt_of_sq_le; rw [one_pow]; exact bp
  have t3 : t^3 ≤ b := e ▸ pow_le_pow_right₀ t1 (by decide : 3 ≤ 4)
  have k2 : k^2*b^2 ≤ 1000000*s^2 := by
    have l := pow_le_pow_left₀ (mul_nonneg kp b0.le) ks 2
    rw [mul_pow,mul_pow] at l
    linarith
  have h : k^2*t^3*b ≤ 1000000*s*n^2 := by
    linarith only [mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ k^2*b),k2,
      mul_le_mul_of_nonneg_left sn sp.le]
  have a : (2*k/(n/t))^2 ≤ 4000000*s/(b*t) := by
    field_simp
    linarith only [h]
  have c : 2*(n/t)*(k+f) ≤ n*(8000*s/(b*t))/2 := by
    field_simp
    linarith
  have d : deviationCost b*s = 4000000*s/(b*t) + 8000*s/(b*t) := by
    change 4008000/(b*t)*s = _
    ring
  dsimp only
  change n*(k+(2*k/(n/t))^2)/2 + 2*(n/t)*(k+f) ≤ _
  rw [d]
  linarith only [mul_le_mul_of_nonneg_left a np.le,c]

theorem fixedUpper (n s k f : ℝ) (np : 0 < n) (bp : 1 ≤ log n)
    (sp : 0 < s) (sn : s ≤ n^2) (kp : 0 < k) (ku : k < s) (fp : 0 ≤ f)
    (ks : k*log n ≤ 1000*s) (fs : f*log n ≤ 1000*s) :
    let τ := n/√(√(log n))
    (s-k)*log ((n*(k+(2*k/τ)^2)/2+2*τ*(k+f))/(s-k)) ≤
      s*(main n + error (log n) (deviationCost (log n))) := by
  have b : 0 < log n := by linarith
  have e : 0 < deviationCost (log n) := by unfold deviationCost; positivity
  have p := sub_pos.mpr ku
  have r := totalControl n _ s k f np bp sp sn kp.le ks fs
  have u : k/s < 1 := (div_lt_one sp).mpr ku
  have le : k/s ≤ 1000/log n := (div_le_div_iff₀ sp b).mpr ks
  have up := entropyUpper np bp (div_pos kp sp).le u le e.le (by positivity)
  have eq : (s-k)*log ((n*(k+deviationCost (log n)*s)/2)/(s-k)) =
      s*price n (k/s) (deviationCost (log n)) := by
    unfold price
    rw [←mul_assoc,show s*(1-k/s)=s-k by field_simp]
    congr 2
    field_simp
  dsimp only at r ⊢
  refine le_trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (div_le_div_of_nonneg_right r p.le)) p.le) ?_
  rw [eq]
  exact mul_le_mul_of_nonneg_left (up.trans (sub_le_self _ (sq_nonneg _))) sp.le
#print axioms fixedUpper
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [DecidableEq V] [Fintype V]
abbrev pairsN (V : Type) [Fintype V] := Fintype.card V * (Fintype.card V - 1)
def tiny (P : Interior V) : Prop :=
  ((directMask P).card:ℝ)*log (Fintype.card V) < 1000*(pairsN V:ℝ) ∧
  ((smallMask P).card:ℝ)*log (Fintype.card V) < 1000*(pairsN V:ℝ)

theorem positiveMask (P : Interior V) (ok : Proper P) (n2 : 2 ≤ Fintype.card V) :
    0 < (directMask P).card := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n2
  obtain ⟨x,y,ne⟩ := exists_pair_ne V
  apply card_pos.mpr
  cases h : P (x,y) with
  | nil => exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,ne,h⟩⟩
  | cons z l =>
    obtain ⟨a,_,g⟩ := ok.first x y z l h
    exact ⟨(x,z),mem_filter.mpr ⟨mem_univ _,g,a⟩⟩

theorem orderedSmall (A : Finset (Interior V))
    (ok : ∀ P ∈ A, Proper P ∧ (∀ x, P (x,x) = []) ∧ tiny P)
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ exp ((pairsN V:ℝ) *
      (main (Fintype.card V) + maskError (log (Fintype.card V)))) := by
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
  apply le_trans (b:=exp (s*(main n + error b (deviationCost b))+2*s*maskCharge b))
  · apply across A directMask smallMask _ _ _ sz bp
    · intro x m
      obtain ⟨d,f⟩ := (ok x m).2.2
      exact ⟨(le_div_iff₀ b0).mpr d.le,(le_div_iff₀ b0).mpr f.le⟩
    · intro E F B h
      have conditions (P) (m : P ∈ B) :
          Proper P ∧ (∀ x, P (x,x) = []) ∧ directMask P = E ∧ smallMask P = F := by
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
      have a := fixedMaskEntropy B E F τ tp h conditions small
      dsimp only at a
      rw [Nat.cast_sub small.le] at a
      exact a.trans (fixedUpper n s _ _ np bp sp sn pk lt (by positivity) sm.1.le sm.2.le)
  · apply le_of_eq
    congr 1
    change _ = s*(main n + maskError b)
    unfold maskError
    ring
#print axioms orderedSmall
end KleinSwap.Entropy
