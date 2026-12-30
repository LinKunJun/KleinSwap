import EntropyWrite
namespace KleinSwap.Entropy
open Real Finset
variable {I V X : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {L : Layout I V}
theorem truncScore (A : Finset X) (tab : X → Table I V L) (R F : Finset I)
    (inj : ∀ x ∈ A, ∀ y ∈ A, (tab x).path = (tab y).path → x=y)
    (tr : ∀ x ∈ A, Nonempty (Truncations (tab x) F))
    (live : ∀ x ∈ A, ∀ i, (tab x).path i ≠ [] ↔ i ∈ R)
    (lists : I → Finset (Bool × V))
    (cover : ∀ x ∈ A, ∀ i ∈ R, ∃ d, (d,(tab x).nbr i d) ∈ lists i)
    (b : ℝ) (bp : 1 ≤ b) (np : 0 < (Fintype.card V:ℝ))
    (ha : A.Nonempty) (hr : R.Nonempty)
    (W : ℝ) (budget : ∑ i ∈ R, ((lists i).card:ℝ) ≤ W) :
    log A.card + ((F.card/54:ℕ):ℝ)*(log (Fintype.card V)-6*log b) ≤
    R.card * log ((W + R.card * (5*Fintype.card V/b^2))/R.card) := by
  classical
  let v := Classical.choice (Fintype.card_pos_iff.mp (Nat.cast_pos.mp np))
  let n := (Fintype.card V:ℝ)
  let c := ((F.card/54:ℕ):ℝ)*(log n-6*log b)
  choose code valid pay using fun x : ↥A => shortRecord (tab x) R F (Classical.choice (tr _ x.property))
    (live _ x.property) lists (cover _ x.property) v b bp np
  have mon : Function.Injective code := by
    intro x y e
    have h := valid x
    rw [e] at h
    exact Subtype.ext (inj _ x.property _ y.property (decodeAll _ _ _ _ h (valid y)))
  have b0 : 0 < b := by linarith
  have np' : 0 < n := np
  have p (i : ↥R) (j : Symbol (lists i.val)) : 0 < wt n b j := by
    rcases j with j|j|j <;> simp only [wt] <;> positivity
  have z := weightedCode code mon (fun _ => wt n b) p c pay
  rw [Fintype.card_coe] at z
  simp_rw [show n = (Fintype.card V:ℝ) by rfl,totalWt] at z
  have pa : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have low := log_le_log (mul_pos pa (exp_pos _)) z
  rw [log_mul pa.ne' (exp_pos _).ne',log_exp] at low
  apply low.trans
  let f := fun i => ((lists i).card:ℝ)+5*n/b^2
  have high : ∑ i : ↥R,f i ≤ W + R.card * (5*n/b^2) := by
    have e : ∑ i : ↥R,f i = ∑ i ∈ R,f i := sum_attach R f
    rw [e]
    unfold f;rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add_left budget _
  have upper := listCost (fun i : ↥R => f i) _ (fun _ => by unfold f;positivity) high
    (by rw [Fintype.card_coe];exact_mod_cast card_pos.mpr hr)
  rw [Fintype.card_coe] at upper
  exact upper
#print axioms truncScore
end KleinSwap.Entropy
