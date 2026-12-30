import EntropyFinal
namespace KleinSwap.Entropy
open Real Finset Filter Topology BitScale
open scoped Classical
noncomputable section

def imageAll (V : Type) [Fintype V] (r t : Bool) := (validTable r t V).image inside

def farTables (rev tie : Bool) (n : ℕ) (ε : ℝ) :=
  (imageAll (Labels n) rev tie).filter (Outlier ε)

def volume (r : Bool) (n : ℕ) := slots n / (factor r:ℝ)
theorem volumeGrow (r : Bool) : Tendsto (volume r) atTop atTop :=
  slotsGrow.atTop_div_const (by unfold factor;split <;> norm_num)

theorem genericFar (r t : Bool) (V : Type) [Fintype V] [LinearOrder V] {ε : ℝ}
    (hp : 0 < ε) (hu : ε ≤ 1)
    (err : log (Fintype.card V)*deviationCost (log (Fintype.card V)) ≤ ε/2)
    (big : 2000 ≤ log (Fintype.card V)) :
    (((imageAll V r t).filter (Outlier ε)).card:ℝ) ≤
       2 * exp ((pairsN V:ℝ)/factor r *
        (main (Fintype.card V) + 2*maskError (log (Fintype.card V)) - (ε/6)^2)) := by
  apply upperFar r _ _ hp hu err _ big
  · intro P h
    exact (imageBound r t V).2 P (mem_filter.mp h).1
  · intro P h
    exact (mem_filter.mp h).2

theorem farBound (r t : Bool) {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ((farTables r t n ε).card:ℝ) ≤ 2 * exp (volume r n *
       (main n + 2*maskError (log n) - (ε/6)^2)) := by
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have dev := (devVanish.comp l).eventually (gt_mem_nhds (by positivity : 0 < ε/2))
  filter_upwards [labelSize,l.eventually (eventually_ge_atTop 2000),dev,
    eventually_ge_atTop 2] with n card big err n2
  change 2000 ≤ log (n:ℝ) at big
  change log (n:ℝ)*deviationCost (log n) < ε/2 at err
  let d : DecidableEq (Labels n) := inferInstance
  let inst : LinearOrder (Labels n) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI := inst
  have z := genericFar r t (Labels n) hp hu (by rw [card];exact err.le) (by rw [card];exact big)
  rw [card] at z
  have v : (pairsN (Labels n):ℝ) = slots n := by
    unfold pairsN slots
    rw [card,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  rw [v] at z
  unfold farTables
  have eq : inst.toDecidableEq = d := Subsingleton.elim _ _
  rw [eq] at z
  exact z

theorem concentration (r t : Bool) {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1) :
    Tendsto (fun n : ℕ => ((farTables r t n ε).card:ℝ) / (countAll r t n:ℝ))
      atTop (𝓝 0) := by
  let a := (ε/6)^2 / 4
  have pa : 0 < a := by unfold a; positivity
  have dec := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((volumeGrow r).const_mul_atTop pa))
  have vanish : Tendsto (fun n => 2 * exp (-(a * volume r n))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using dec.const_mul (2:ℝ)
  have good := (orderedAndUnordered r t).eventually (lt_mem_nhds (neg_lt_zero.mpr pa))
  have noise := (maskVanish.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually (gt_mem_nhds pa)
  apply squeeze_zero' _ _ vanish
  · exact Eventually.of_forall (fun n => by positivity)
  filter_upwards [good,noise,farBound r t hp hu,(volumeGrow r).eventually
    (eventually_gt_atTop 0)] with n low err h vn
  change -a < log (countAll r t n:ℝ) / volume r n - main n at low
  change maskError (log n) < a at err
  by_cases nz : countAll r t n = 0
  · simp [nz];positivity
  have np : 0 < (countAll r t n:ℝ) := by positivity
  have b := (lt_div_iff₀ vn).mp (lt_sub_iff_add_lt.mp low)
  apply (div_le_iff₀ np).mpr
  apply h.trans
  rw [mul_assoc,←exp_log np,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have g := mul_lt_mul_of_pos_left err vn
  unfold a at *
  linarith only [g,b]
#print axioms concentration
end
end KleinSwap.Entropy
