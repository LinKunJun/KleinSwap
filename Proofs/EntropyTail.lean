import EntropyExceptionalShape
namespace KleinSwap.Entropy
open Real Finset Filter Topology
open scoped Classical
noncomputable section
def labelOrder (n : ℕ) : LinearOrder (Labels n) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

def atypical (r t : Bool) (n : ℕ) (ε : ℝ) :=
  letI := labelOrder n
  (imageAll (Labels n) r t).filter (fun P => ¬ goodShape ε P ∧ ¬ Outlier (1/2) P)

theorem tailScore (r t : Bool) {ε : ℝ} (pe : 0 < ε) (es : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ((atypical r t n ε).card:ℝ) ≤
      2*exp (volume r n*(main n-penalty ε/2)) := by
  have pp : 0 < penalty ε := by unfold penalty;positivity
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1+1/penalty ε))
  have z := (maskVanish.comp l).eventually (gt_mem_nhds (by positivity : 0 < penalty ε/4))
  filter_upwards [labelSize,eventually_ge_atTop 2,g,z,l.eventually (eventually_ge_atTop 2000),
    l.eventually (eventually_ge_atTop (2/ε^6)),l.eventually (eventually_ge_atTop (10/penalty ε))]
    with n card n2 gn noise hn big pay
  change 2000 ≤ log (n:ℝ) at hn
  change maskError (log n) < penalty ε/4 at noise
  change 2/ε^6 ≤ log n at big
  change 10/penalty ε ≤ log n at pay
  have p : (0:ℝ) < n := by positivity
  have large : 2 ≤ ε^6*log n := by rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp big
  have cost : 10/log n ≤ penalty ε := (div_le_iff₀ (by linarith)).mpr
    (by rw [mul_comm];exact (div_le_iff₀ pp).mp pay)
  let d : DecidableEq (Labels n) := inferInstance
  letI := labelOrder n
  have v : (pairsN (Labels n):ℝ) = slots n := by
    unfold pairsN slots
    rw [card,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have c : log n ≤ slots n * penalty ε := by
    have f := (div_le_iff₀ pp).mp (show 1/penalty ε ≤ n-1 by linarith)
    unfold slots;linarith only [log_le_sub_one_of_pos p,p,mul_le_mul_of_nonneg_left f p.le]
  have eq : (labelOrder n).toDecidableEq = d := Subsingleton.elim _ _
  have u := shapeUpper (atypical r t n ε) r
    (fun P h => (imageBound r t (Labels n)).2 P (mem_filter.mp h).1)
    ε pe es (fun P h => (mem_filter.mp h).2.1) (fun P h => by rw [eq];exact (mem_filter.mp h).2.2)
    (by rw [card];exact n2) (by rw [card];exact hn) (by rw [card];exact noise.le)
    (by rw [card];exact large) (by rw [card];exact cost) (by rw [card,v];exact c)
  rw [card,v] at u
  exact u

theorem tailProbability (r t : Bool) {ε : ℝ} (pe : 0 < ε) (es : ε ≤ 1/2) :
    Tendsto (fun n => ((atypical r t n ε).card:ℝ)/(countAll r t n:ℝ)) atTop (𝓝 0) := by
  let a := penalty ε/4
  have pa : 0 < a := by unfold a penalty;positivity
  have dec := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((volumeGrow r).const_mul_atTop pa))
  have vanish : Tendsto (fun n => 2 * exp (-(a * volume r n))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using dec.const_mul (2:ℝ)
  have good := (orderedAndUnordered r t).eventually (lt_mem_nhds (neg_lt_zero.mpr pa))
  apply squeeze_zero' _ _ vanish
  · exact Eventually.of_forall (fun n => by positivity)
  filter_upwards [good,tailScore r t pe es,(volumeGrow r).eventually (eventually_gt_atTop 0)]
    with n low h vn
  change -a < log (countAll r t n:ℝ) / volume r n - main n at low
  by_cases nz : countAll r t n = 0
  · simp [nz];positivity
  have np : 0 < (countAll r t n:ℝ) := by positivity
  have b := (lt_div_iff₀ vn).mp (lt_sub_iff_add_lt.mp low)
  apply (div_le_iff₀ np).mpr
  apply h.trans
  rw [mul_assoc,←exp_log np,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  unfold a at *
  linarith only [b]
#print axioms tailProbability
end
end KleinSwap.Entropy
