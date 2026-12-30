import MaskSqueeze
namespace KleinSwap.Entropy
open Real Filter Finset Topology

theorem separated {x y ε : ℝ} (e : 0 < ε) (e1 : ε ≤ 1) (xp : 0 ≤ x)
    (near : |x-y| ≤ ε/2) (far : ε ≤ |y-1|) : (ε/6)^2 ≤ (√x-1)^2 := by
  by_contra! no
  have a : |√x-1| < ε/6 := by
    by_contra! h
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ ε/6) h 2
    rw [sq_abs] at sq;linarith
  have v := (abs_lt.mp a).2
  have h : |x-1| < ε/2 := by
    have g : x-1=(√x-1)*(√x+1) := by nlinarith [sq_sqrt xp]
    rw [g,abs_mul,abs_of_pos (by positivity : 0 < √x+1)]
    nlinarith only [mul_lt_mul_of_pos_right a (by positivity : 0 < √x+1),e,
      mul_le_mul_of_nonneg_left (show √x+1 ≤ 3 by linarith) e.le]
  have l := abs_sub_le y x 1
  rw [abs_sub_comm y x] at l
  linarith

def Outlier {V : Type} [DecidableEq V] [Fintype V] (ε : ℝ) (P : Interior V) :=
  ε ≤ |log (Fintype.card V) * ((directMask P).card / (pairsN V:ℝ)) - 1|

theorem devVanish : Tendsto (fun b => b*deviationCost b) atTop (𝓝 0) := by
  have q : Tendsto (fun b : ℝ => (√(√b))⁻¹) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop |>.inv_tendsto_atTop
  have h := q.const_mul 4008000
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b p
  unfold deviationCost
  field_simp
theorem fixedFar (n s k f : ℝ) (np : 0 < n) (bp : 1 ≤ log n)
    (sp : 0 < s) (sn : s ≤ n^2) (kp : 0 < k) (ku : k < s) (fp : 0 ≤ f)
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1)
    (dev : log n*deviationCost (log n) ≤ ε/2) (far : ε ≤ |log n*(k/s)-1|)
    (ks : k*log n ≤ 1000*s) (fs : f*log n ≤ 1000*s) :
    let τ := n/√(√(log n))
    (s-k)*log ((n*(k+(2*k/τ)^2)/2+2*τ*(k+f))/(s-k)) ≤
      s*(main n + error (log n) (deviationCost (log n)) - (ε/6)^2) := by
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
  have near : |log n*(k/s+deviationCost (log n))-log n*(k/s)| ≤ ε/2 := by
    rw [mul_add,add_sub_cancel_left,abs_of_pos (mul_pos b e)]
    exact dev
  have z := separated e0 e1 (by positivity) near far
  exact mul_le_mul_of_nonneg_left (up.trans (sub_le_sub_left z _)) sp.le

section
variable {V : Type} [DecidableEq V] [Fintype V]
theorem orderedFar (A : Finset (Interior V))
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1)
    (dev : log (Fintype.card V)*deviationCost (log (Fintype.card V)) ≤ ε/2)
    (far : ∀ P ∈ A, Outlier ε P)
    (ok : ∀ P ∈ A, Proper P ∧ (∀ x, P (x,x) = []) ∧ tiny P)
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ exp ((pairsN V:ℝ) *
      (main (Fintype.card V) + maskError (log (Fintype.card V)) - (ε/6)^2)) := by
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
  apply le_trans (b:=exp (s*(main n + error b (deviationCost b) - (ε/6)^2)+2*s*maskCharge b))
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
      have out := far P (mem_filter.mp m).1
      unfold Outlier at out
      rw [d] at out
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
      exact a.trans (fixedFar n s _ _ np bp sp sn pk lt (by positivity) e0 e1 dev out sm.1.le sm.2.le)
  · apply le_of_eq
    congr 1
    change _ = s*(main n + maskError b - (ε/6)^2)
    unfold maskError
    ring

end
section
variable {V : Type} [LinearOrder V] [Fintype V]
theorem unorderedFar (A : Finset (Interior V))
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1)
    (dev : log (Fintype.card V)*deviationCost (log (Fintype.card V)) ≤ ε/2)
    (far : ∀ P ∈ A, Outlier ε P)
    (ok : ∀ P ∈ A, Proper P ∧ ReverseOK P ∧ tiny P)
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ exp ((pairsN V:ℝ)/2 *
      (main (Fintype.card V) + (maskError (log (Fintype.card V))+2*maskCharge (log (Fintype.card V))) - (ε/6)^2)) := by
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
  apply le_trans (b:=exp (s/2*(main n + error b (deviationCost b) - (ε/6)^2)+2*s*maskCharge b))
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
      have out := far P (mem_filter.mp m).1
      unfold Outlier at out
      rw [d] at out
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
      have high := a.trans (fixedFar n s _ _ np bp sp sn pk lt (by positivity) e0 e1 dev out sm.1.le sm.2.le)
      change 2*log (B.card:ℝ) ≤ s*(main n + error b (deviationCost b) - (ε/6)^2) at high
      linarith only [high]
  · apply le_of_eq
    congr 1
    change _ = s/2*(main n + (maskError b+2*maskCharge b) - (ε/6)^2)
    unfold maskError
    ring

end
theorem upperFar {V : Type} [Fintype V] [LinearOrder V] (rev : Bool)
    (A : Finset (Interior V)) (ok : ∀ P ∈ A,
      Proper P ∧ (∀ x, P (x,x) = []) ∧ (rev=true → ReverseOK P))
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1)
    (dev : log (Fintype.card V)*deviationCost (log (Fintype.card V)) ≤ ε/2)
    (far : ∀ P ∈ A, Outlier ε P)
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ 2 * exp ((pairsN V:ℝ) / factor rev *
        (main (Fintype.card V) + 2*maskError (log (Fintype.card V)) - (ε/6)^2)) := by
  classical
  let B := A.filter tiny
  let D := A.filter (fun P => ¬ tiny P)
  have sz : A.card = B.card+D.card := (card_filter_add_card_filter_not tiny).symm
  rw [sz,Nat.cast_add,two_mul]
  have p := maskNonneg (by linarith : 1 ≤ log (Fintype.card V))
  have es : (ε/6)^2 ≤ 1 := by nlinarith
  apply add_le_add
  · cases rev
    · have b := orderedFar B e0 e1 dev (fun P m => far P (mem_filter.mp m).1) (by
        intro P h
        obtain ⟨m,t⟩ := mem_filter.mp h
        exact ⟨(ok P m).1,(ok P m).2.1,t⟩) hn
      simp only [factor,Bool.false_eq_true,↓reduceIte,Nat.cast_one,div_one]
      exact b.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    · have b := unorderedFar B e0 e1 dev (fun P m => far P (mem_filter.mp m).1) (by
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


#print axioms upperFar
end KleinSwap.Entropy
