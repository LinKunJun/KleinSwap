import MaskLimit
import MaskUnordered
import EntropyOrdered
import UnorderedLarge
namespace KleinSwap.Entropy
open Finset Filter Real Topology

def factor (r : Bool) : ℕ := if r then 2 else 1

theorem oddEven (r : Bool) (n : ℕ) :
    factor r ∣ n*(n-1) := by
  cases r
  · exact one_dvd _
  · exact Nat.two_dvd_mul_sub_one n

theorem upperFinite {V : Type} [Fintype V] [LinearOrder V] (rev : Bool)
    (A : Finset (Interior V)) (ok : ∀ P ∈ A,
      Proper P ∧ (∀ x, P (x,x) = []) ∧ (rev=true → ReverseOK P))
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ 2 * exp ((pairsN V:ℝ) / factor rev *
        (main (Fintype.card V) + 2*maskError (log (Fintype.card V)))) := by
  classical
  let B := A.filter tiny
  let D := A.filter (fun P => ¬ tiny P)
  have sz : A.card = B.card+D.card := (card_filter_add_card_filter_not tiny).symm
  rw [sz,Nat.cast_add,two_mul]
  have p := maskNonneg (by linarith : 1 ≤ log (Fintype.card V))
  apply add_le_add
  · cases rev
    · have b := orderedSmall B (by
        intro P h
        obtain ⟨m,t⟩ := mem_filter.mp h
        exact ⟨(ok P m).1,(ok P m).2.1,t⟩) hn
      simp only [factor,Bool.false_eq_true,↓reduceIte,Nat.cast_one,div_one]
      exact b.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    · have b := unorderedSmall B (by
        intro P h
        obtain ⟨m,t⟩ := mem_filter.mp h
        exact ⟨(ok P m).1,(ok P m).2.2 rfl,t⟩) hn
      have h : 0 ≤ error (log (Fintype.card V))
          (deviationCost (log (Fintype.card V))) := by
        have lb : 0 < log (Fintype.card V) := by linarith
        have l := log_nonneg (by linarith : 1 ≤ log (Fintype.card V))
        have z := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
        unfold error deviationCost
        positivity
      simp only [factor,↓reduceIte,Nat.cast_ofNat]
      apply b.trans
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by unfold maskError; linarith) (by positivity)
  · cases rev
    · have b := orderedLarge D (by
        intro P h
        obtain ⟨m,t⟩ := mem_filter.mp h
        exact ⟨(ok P m).1,(ok P m).2.1,t⟩) hn
      simp only [factor,Bool.false_eq_true,↓reduceIte,Nat.cast_one,div_one]
      exact b.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    · have b := unorderedLarge D (by
        intro P h
        obtain ⟨m,t⟩ := mem_filter.mp h
        exact ⟨(ok P m).1,(ok P m).2.2 rfl,t⟩) hn
      simp only [factor,↓reduceIte,Nat.cast_ofNat]
      exact b.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

theorem entropySqueeze (rev : Bool) (N : ℕ → ℕ)
    (low : ∀ᶠ n : ℕ in atTop, (hubs n)^((n-hubs n)*(n-hubs n-1)/factor rev) ≤ N n)
    (up : ∀ᶠ n : ℕ in atTop, ∃ V : Type, ∃ (_ : Fintype V) (_ : LinearOrder V),
      Fintype.card V = n ∧ ∃ D : Finset (Interior V), D.card = N n ∧
      ∀ P ∈ D, Proper P ∧ (∀ x, P (x,x)=[]) ∧ (rev=true → ReverseOK P)) :
    Tendsto (fun n => log (N n:ℝ)/(slots n / factor rev) - main n) atTop (𝓝 0) := by
  classical
  let d : ℝ := factor rev
  have dp : 0 < d := by unfold d factor; split <;> norm_num
  have lower : Tendsto (fun n : ℕ => -(1/(hubs n:ℝ))) atTop (𝓝 0) := by
    simpa [one_div] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hubsGrow).inv_tendsto_atTop.neg
  have upper : Tendsto (fun n : ℕ => 2*maskError (log n) + (d*log 2) / slots n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((maskVanish.comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul 2).add
        (slotsGrow.inv_tendsto_atTop.const_mul (d*log 2))
  have big := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 2000)
  have both : ∀ᶠ n : ℕ in atTop,
      -(1/(hubs n:ℝ)) ≤ log (N n:ℝ)/(slots n / d) - main n ∧
      log (N n:ℝ)/(slots n / d) - main n ≤ 2*maskError (log n) + (d*log 2) / slots n := by
    filter_upwards [low,up,big,hubsGrow.eventually (eventually_ge_atTop 1),
      eventually_ge_atTop (2:ℕ)] with n lo hi bn hn n2
    change 2000 ≤ log (n:ℝ) at bn
    have n1 : (1:ℝ) < n := by exact_mod_cast n2
    have np : (0:ℝ) < n := by linarith
    have bp : 0 < log (n:ℝ) := by linarith
    have hp : 1 ≤ (hubs n:ℝ) := by exact_mod_cast hn
    have hpos : 0 < (hubs n:ℝ) := by linarith
    have hle : (hubs n:ℝ) ≤ n/(2*log n) := Nat.floor_le (by positivity)
    have b := entropyLower n1 (by linarith) hp hle (Nat.lt_floor_add_one _)
    have strict : (hubs n:ℝ) < n :=
      hle.trans_lt ((div_lt_iff₀ (by positivity : 0 < 2*log (n:ℝ))).mpr
        (by nlinarith only [np,bn]))
    have small : hubs n < n := by exact_mod_cast strict
    have slotpos : 0 < slots n := mul_pos np (by linarith)
    let k := (n-hubs n)*(n-hubs n-1)/factor rev
    have a : d*(k:ℝ) = ((n:ℝ)-hubs n)*(n-hubs n-1:ℝ) := by
      have lt : 1 ≤ n-hubs n := by omega
      have e := Nat.mul_div_cancel' (oddEven rev (n-hubs n))
      have cast : d*(k:ℝ) = ((n-hubs n)*(n-hubs n-1):ℕ) := by
        unfold d k;exact_mod_cast e
      rw [cast,Nat.cast_mul,Nat.cast_sub lt,Nat.cast_sub small.le,Nat.cast_one]
    have p : (0:ℝ) < (hubs n:ℝ)^k := by positivity
    have h : (hubs n:ℝ)^k ≤ N n := by unfold k;exact_mod_cast lo
    have z := log_le_log p h
    rw [log_pow] at z
    constructor
    · have bound : main n - 1/(hubs n:ℝ) ≤ log (N n:ℝ)/(slots n / d) := by
        apply b.trans
        change _ / slots n * _ ≤ _
        rw [←a]
        have eq : d*(k:ℝ)/slots n*log (hubs n) = (k*log (hubs n))/(slots n/d) := by
          field_simp
        rw [eq]
        exact div_le_div_of_nonneg_right z (by positivity)
      linarith
    · obtain ⟨V,fin,ord,card,A,ca,ok⟩ := hi
      have v := upperFinite rev A ok (by rwa [card])
      rw [ca] at v
      unfold pairsN at v
      rw [card,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at v
      have e := log_le_log (p.trans_le h) v
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at e
      have one := div_le_div_of_nonneg_right e (div_pos slotpos dp).le
      apply (sub_le_iff_le_add).mpr
      apply one.trans
      change (log 2 + slots n/d*(main n + 2*maskError (log n)))/(slots n/d) ≤ _
      apply le_of_eq
      field_simp
      ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
#print axioms upperFinite
#print axioms entropySqueeze
end KleinSwap.Entropy
