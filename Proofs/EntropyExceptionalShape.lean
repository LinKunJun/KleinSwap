import EntropyAbundant
namespace KleinSwap.Entropy
open Real Finset
variable {V : Type} [Fintype V] [LinearOrder V]
noncomputable def penalty (ε : ℝ) := ε^2/10000
theorem shapeUpper (A : Finset (Interior V)) (r : Bool)
    (ok : ∀ P ∈ A, Proper P ∧ (∀ i, P (i,i) = []) ∧ (r=true → ReverseOK P))
    (ε : ℝ) (pe : 0 < ε) (es : ε ≤ 1/2)
    (bad : ∀ P ∈ A, ¬goodShape ε P)
    (close : ∀ P ∈ A, ¬Outlier (1/2) P)
    (n2 : 2 ≤ Fintype.card V) (bp : 2000 ≤ log (Fintype.card V))
    (noise : maskError (log (Fintype.card V)) ≤ penalty ε/4)
    (large : 2 ≤ ε^6*log (Fintype.card V))
    (cost : 10/log (Fintype.card V) ≤ penalty ε)
    (cost' : log (Fintype.card V) ≤ (pairsN V:ℝ)*penalty ε) :
    (A.card:ℝ) ≤ 2*exp ((pairsN V:ℝ)/factor r*(main (Fintype.card V)-penalty ε/2)) := by
  classical
  let n := (Fintype.card V:ℝ)
  let s := (pairsN V:ℝ)
  let b := log n
  let u := penalty ε
  have u0 : 0 < u := by unfold u penalty;positivity
  have u1 : u ≤ 1 := by unfold u penalty;nlinarith
  have n2' : 2 ≤ n := by unfold n;exact_mod_cast n2
  have eq : s = n*(n-1) := by
    unfold s pairsN n;rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have sz : (Fintype.card (V × V):ℝ) ≤ 2*s := by
    rw [Fintype.card_prod,Nat.cast_mul,eq]
    change n*n ≤ 2*(n*(n-1));nlinarith
  change 2000 ≤ b at bp
  have b1 : 1 ≤ b := by linarith
  have pb : 0 < b := by linarith
  have ch : 2*maskCharge b ≤ u/4 := by
    have g := log_nonneg b1
    have z := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have p : 0 ≤ error b (deviationCost b) := by unfold error deviationCost;positivity
    change maskError b ≤ u/4 at noise
    unfold maskError at noise;linarith
  let B := A.filter tiny
  let D := A.filter (fun p => ¬tiny p)
  have split : A.card = B.card+D.card := (card_filter_add_card_filter_not tiny).symm
  rw [split,Nat.cast_add,two_mul]
  have costgap : main (Fintype.card V)-1 ≤ main (Fintype.card V)-penalty ε/2 := by change main n-1 ≤ main n-u/2;linarith
  apply add_le_add
  · apply le_trans (b:=exp (s/factor r*(main n-u)+2*s*maskCharge b))
    · apply across B directMask smallMask _ _ _ sz b1
      · intro x m
        obtain ⟨d,f⟩ := (mem_filter.mp m).2
        exact ⟨(le_div_iff₀ pb).mpr d.le,(le_div_iff₀ pb).mpr f.le⟩
      intro E F C ha
      have inc (p) (m : p ∈ C) := (mem_filter.mp (mem_filter.mp m).1).1
      have regular (p) (m : p ∈ C) := ok p (inc _ m)
      by_contra! h
      have low : s*(main n-u) ≤ (factor r:ℝ)*log C.card := by
        cases r <;> simp [factor] at h ⊢ <;> linarith
      obtain ⟨p,hp,hg⟩ := abundant C E F r
        (fun p m => ⟨(regular p m).1,Prod.mk.inj (mem_filter.mp m).2⟩)
        (fun p m => (regular p m).2.1) (fun e p m => (regular p m).2.2 e) ha ε u pe es low n2 bp
        (fun p m => (mem_filter.mp (mem_filter.mp m).1).2) (fun p m => close p (inc p m))
        le_rfl (noise.trans (by change u/4 ≤ u;linarith)) large cost cost'
      exact bad _ (inc p hp) hg
    · apply exp_le_exp.mpr
      have c := mul_le_mul_of_nonneg_left ch (show 0 ≤ s by unfold s;positivity)
      change s/factor r*(main n-u)+2*s*maskCharge b ≤ s/factor r*(main n-u/2)
      cases r <;> simp [factor] <;> linarith only [c,mul_nonneg (show 0 ≤ s by unfold s;positivity) u0.le]
  · cases r
    · have h := orderedLarge D (by
        intro p m
        obtain ⟨a,t⟩ := mem_filter.mp m
        exact ⟨(ok p a).1,(ok p a).2.1,t⟩) bp
      simp only [factor,Bool.false_eq_true,↓reduceIte,Nat.cast_one,Nat.cast_ofNat,div_one];exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left costgap (by positivity)))
    · have h := unorderedLarge D (by
        intro p m
        obtain ⟨a,t⟩ := mem_filter.mp m
        exact ⟨(ok p a).1,(ok p a).2.2 rfl,t⟩) bp
      simp only [factor,Bool.false_eq_true,↓reduceIte,Nat.cast_one,Nat.cast_ofNat,div_one];exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left costgap (by positivity)))
#print axioms shapeUpper
end KleinSwap.Entropy
