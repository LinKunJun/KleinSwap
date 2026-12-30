import EntropyMaskScore
namespace KleinSwap.Entropy
open Real Finset
variable {I V X : Type} [Fintype I] [DecidableEq I] [Fintype V]
theorem weightedCode {J : I → Type} [∀ i, Fintype (J i)] [Fintype X]
    (code : X → ∀ i,J i) (inj : Function.Injective code)
    (weight : ∀ i,J i → ℝ) (pos : ∀ i j, 0 < weight i j)
    (cost : ℝ) (pay : ∀ x, cost ≤ ∑ i, log (weight i (code x i))) :
    Fintype.card X * exp cost ≤ ∏ i, ∑ j, weight i j := by
  classical
  let f := fun a : (∀ i,J i) => ∏ i,weight i (a i)
  rw [Fintype.prod_sum]
  have lower := sum_le_sum (s:=univ) fun x _ =>
    show exp cost ≤ f (code x) from by
      rw [← log_le_log_iff (exp_pos _) (prod_pos (fun i _ => pos i _)),log_exp]
      rw [log_prod (fun i _ => (pos i _).ne')]
      exact pay x
  rw [sum_const,nsmul_eq_mul,card_univ] at lower
  apply lower.trans
  rw [←sum_image (f:=f) (s:=univ) (g:=code) inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (prod_pos (fun j _ => pos j _)).le)

abbrev Symbol (L : Finset (Bool × V)) := ↥L ⊕ ((Bool × Bool × V) ⊕ Unit)
noncomputable def wt (n b : ℝ) {L : Finset (Bool × V)} : Symbol L → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1/b^2
  | .inr (.inr _) => n/b^2

theorem totalWt (b : ℝ) (L : Finset (Bool × V)) :
    ∑ j : Symbol L, wt (Fintype.card V) b j =
      (L.card:ℝ) + 5*Fintype.card V/b^2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [wt,Fintype.card_prod]
  ring
#print axioms weightedCode
end KleinSwap.Entropy
