import KleinDirected

namespace KleinSwap
open Real Finset
variable {α κ : Type} [Fintype κ]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ} {L : Finset α}
variable [DecidableEq κ] [DecidableEq α]

theorem directedLarge (P : Claims G w L.toList)
    (pos : ∀ x y, G x y → 0 < w (x,y)) (a R q : ℝ)
    (an : a^3 = (Fintype.card κ:ℝ)) (al : 1 ≤ a)
    (ratio : R*a = (L.card:ℝ)) (huge : exp (exp 16) ≤ R)
    (pq : 0 < q) (cube : q^3 = log (log R)/log R) :
    (∑ i ∈ L, ((tails P.owns i).card:ℝ)) ≤
      3*(Fintype.card κ:ℝ) + 144*L.card*a^2*q + 4*L.card := by
  have ap : 0 < a := by linarith
  have rp := (exp_pos _).trans_le huge
  have np : 0 < (Fintype.card κ:ℝ) := by rw [←an]; positivity
  obtain ⟨_,qsmall⟩ := logSmall huge
  have tiny : 16*q ≤ 1 := by
    by_contra! g
    have z := pow_lt_pow_left₀ g (by norm_num) (show (3:ℕ) ≠ 0 by decide)
    rw [mul_pow, cube] at z
    norm_num at z
    linarith
  let B := ⌈a/(16*q)⌉₊
  let h := ⌈32*a^2*q⌉₊
  have bfloor : a/(16*q) ≤ (B:ℝ) := Nat.le_ceil _
  have floor : a ≤ a/(16*q) := (le_div_iff₀ (by positivity : 0 < 16*q)).mpr
    (by nlinarith)
  have bp : 0 < (B:ℝ) := ap.trans_le (floor.trans bfloor)
  have prod : a ≤ (B:ℝ)*(16*q) := (div_le_iff₀ (by positivity : 0 < 16*q)).mp bfloor
  have ceil : (B:ℝ) ≤ a/(16*q)+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a/(16*q))).le
  have cap : (B:ℝ)*(16*q) ≤ 2*a := by
    have h1 : (B:ℝ) ≤ 2*a/(16*q) := by rw [mul_div_assoc]; linarith
    exact (le_div_iff₀ (by positivity : 0 < 16*q)).mp h1
  have budget : (L.card:ℝ) ≤ B * (16*q*R) := by
    rw [←ratio]; linarith only [mul_le_mul_of_nonneg_left prod rp.le]
  have low : 4096*(log (log R)/log R) ≤ (h:ℝ)^2 / ((Fintype.card κ:ℝ)*B) := by
    apply (le_div_iff₀ (by positivity : 0 < (Fintype.card κ:ℝ)*B)).mpr
    apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ 32*a^2*q) (Nat.le_ceil _) 2)
    rw [←cube,←an]
    linarith only [mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ a^3*q^2),
      show 0 ≤ a^4*q^2 by positivity]
  have r1 : 1 ≤ R := by linarith only [huge,add_one_le_exp (exp 16),exp_pos 16]
  have large : (Fintype.card κ:ℝ)*R ≤ (B:ℝ)*(L.card:ℝ)^2 := by
    rw [←an,←ratio]
    have g : a ≤ (B:ℝ)*R := (floor.trans bfloor).trans (by nlinarith)
    linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ a^2*R)]
  have m := trimmedBound P pos h B (16*q*R) R np bp (by positivity) budget huge
    (le_min qsmall low) large
  have u : (h:ℝ) ≤ 32*a^2*q+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*a^2*q)).le
  apply m.trans
  rw [←an,←ratio]
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ R*a)]

theorem directedBase (P : Claims G w L.toList)
    (a R : ℝ) (an : a^3 = (Fintype.card κ:ℝ)) (al : 1 ≤ a)
    (ratio : R*a = (L.card:ℝ)) (rp : 0 < R) :
    (∑ i ∈ L, ((tails P.owns i).card:ℝ)) ≤
      3*(Fintype.card κ:ℝ) + 3*L.card*a^2 := by
  have ap : 0 < a := by linarith
  let B := ⌈a⌉₊
  have blo : a ≤ (B:ℝ) := Nat.le_ceil _
  have bu : (B:ℝ) ≤ a+1 := (Nat.ceil_lt_add_one ap.le).le
  have bud : (L.card:ℝ) ≤ B*R := by rw [←ratio,mul_comm]; gcongr
  have loss := trimLoss P R rp
  have keep := orderIncBound (trim P R).owns L B (trimCap P R rp B bud)
  have root : √((Fintype.card κ:ℝ)*B) ≤ 2*a^2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [←an]
    linarith only [mul_le_mul_of_nonneg_right (show (B:ℝ) ≤ 4*a by linarith)
      (by positivity : 0 ≤ a^3)]
  have extra := mul_le_mul_of_nonneg_left root (by positivity : (0:ℝ) ≤ L.card)
  have id : (Fintype.card κ:ℝ)*R = (L.card:ℝ)*a^2 := by rw [←an,←ratio]; ring
  linarith only [loss,keep,extra,id]
#print axioms directedBase
#print axioms directedLarge
end KleinSwap

namespace KleinSwap
open Real Finset
variable {α κ : Type} [Fintype κ]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ} {L : Finset α}
variable [DecidableEq κ] [DecidableEq α]

noncomputable def third (x : ℝ) := exp (log x / 3)
theorem thirdPow {x : ℝ} (hx : 0 < x) : third x ^ 3 = x := by
  unfold third
  rw [← exp_natCast_mul,show (↑(3:ℕ):ℝ) * (log x / 3) = log x by norm_num; ring,exp_log hx]

theorem cubeCompare {x y : ℝ} (hx : 0 ≤ x) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra! z
  by_cases t : 0 ≤ y
  · exact (not_le.mpr (pow_lt_pow_left₀ z t (by decide : (3:ℕ) ≠ 0))) h
  · have g : y^3 < 0 := by
      rw [show y^3=y^2*y by ring]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (lt_of_not_ge t).ne) (lt_of_not_ge t)
    exact (not_lt.mpr (pow_nonneg hx 3)) (lt_of_le_of_lt h g)

noncomputable def directedTarget (n p : ℝ) :=
  (1024 + exp (exp 16)) * (n + p * (third n)^2 * third (rate (p / third n)))

theorem directedAll (P : Claims G w L.toList)
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (nn : 1 ≤ (Fintype.card κ:ℝ)) (cap : (L.card:ℝ) ≤ (Fintype.card κ:ℝ)^2) :
    (∑ i ∈ L, ((tails P.owns i).card:ℝ)) ≤ directedTarget (Fintype.card κ) L.card := by
  let n := (Fintype.card κ:ℝ)
  let a := third n
  let p := (L.card:ℝ)
  let R := p / a
  have np : 0 < n := lt_of_lt_of_le zero_lt_one nn
  have pp : 0 ≤ p := by unfold p; positivity
  have cube : a^3 = n := thirdPow np
  have al : 1 ≤ a := cubeCompare zero_le_one (by rw [cube,one_pow]; exact nn)
  have ap : 0 < a := by linarith
  have ratio : R*a = p := div_mul_cancel₀ _ ap.ne'
  have nonneg : 0 ≤ R := div_nonneg pp ap.le
  have pr := ratePos R nonneg
  let f := third (rate R)
  have fp : 0 < f := exp_pos _
  have fc : f^3 = rate R := thirdPow pr
  let M := ∑ i ∈ L, ((tails P.owns i).card:ℝ)
  change M ≤ (1024 + exp (exp 16)) * (n + p*a^2*f)
  have b : 0 ≤ p*a^2*f := by positivity
  by_cases zero : L.card = 0
  · have e : M = 0 := by simp [M,Finset.card_eq_zero.mp zero]
    rw [e]; positivity
  have rp : 0 < R := div_pos (by unfold p; positivity) ap
  by_cases huge : exp (exp 16) ≤ R
  · have upper : R ≤ n^2 := (div_le_self pp al).trans cap
    obtain ⟨cmp,sq⟩ := compareRate R n huge nn upper
    have wp := (logSmall huge).1
    let q := third (log (log R)/log R)
    have qp : 0 < q := exp_pos _
    have qc : q^3 = log (log R)/log R := thirdPow wp
    have small : q ≤ 2*f := by
      apply cubeCompare qp.le
      rw [qc,mul_pow,fc]
      linarith
    have one : 1 ≤ 2*a^2*f := by
      apply cubeCompare zero_le_one
      have l := pow_le_pow_left₀ zero_le_one sq 2
      rw [one_pow,mul_pow,sq_sqrt (mul_pos np pr).le] at l
      have e : (2*a^2*f)^3 = 8*n^2*rate R := by rw [←cube,←fc]; ring
      rw [one_pow,e]
      have nn' : 1 ≤ n := nn
      have grow : n ≤ n^2 := by nlinarith
      linarith only [l,mul_le_mul_of_nonneg_right grow pr.le,mul_pos np pr]
    have g : M ≤ 3*n+144*p*a^2*q+4*p := directedLarge P pos a R q cube al ratio huge qp qc
    linarith only [g,mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ p*a^2),
      mul_le_mul_of_nonneg_left one pp, b, np,
      mul_pos (exp_pos (exp 16)) (add_pos_of_pos_of_nonneg np b)]
  · have g : M ≤ 3*n+3*p*a^2 := directedBase P a R cube al ratio rp
    have r : R < exp (exp 16) := lt_of_not_ge huge
    have f1 : 1 ≤ log (exp 1 + log (2+R)) := by
      calc
        _ = log (exp 1) := (log_exp _).symm
        _ ≤ _ := log_le_log (exp_pos _) (le_add_of_nonneg_right (log_nonneg (by linarith)))
    have logbound : log (2+R) ≤ exp 16 + 2 := by
      have temp := log_le_sub_one_of_pos (by positivity : 0 < (2+R)/exp (exp 16))
      rw [log_div (by linarith) (exp_pos _).ne',log_exp] at temp
      have aux : (2+R)/exp (exp 16) ≤ 3 := by
        apply (div_le_iff₀ (exp_pos _)).mpr
        linarith [add_one_le_exp (exp 16),exp_pos 16]
      linarith
    have rc : 3 ≤ (1024 + exp (exp 16))*f := by
      apply cubeCompare (by norm_num)
      rw [mul_pow,fc]
      unfold rate
      rw [←mul_div_assoc]
      apply (le_div_iff₀ (log_pos (by linarith : 1 < 2+R))).mpr
      have exp1 := add_one_le_exp (exp 16)
      have pos1 := exp_pos (exp 16)
      have sq : (1:ℝ) ≤ (1024+exp (exp 16))^2 := by nlinarith
      have aux := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ (1024+exp (exp 16))^3)
      have grow := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ 1024+exp (exp 16))
      have quad : (1+exp 16/2)^2 ≤ exp (exp 16) := by
        have hl := pow_le_pow_left₀ (by positivity : 0 ≤ exp 16/2 + 1) (add_one_le_exp (exp 16/2)) 2
        rw [pow_two (exp _),← exp_add, show exp 16/2 + exp 16/2 = exp 16 by ring] at hl
        rw [add_comm 1]; exact hl
      linarith only [aux,grow,logbound,quad,sq_nonneg (exp 16-52)]
    linarith only [g, np, mul_pos (exp_pos (exp 16)) np,
      mul_le_mul_of_nonneg_left rc (by positivity : 0 ≤ p*a^2)]

theorem directedPreserver {H : κ → κ → Prop} (requests : Finset (κ × κ))
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (nonempty : 1 ≤ Fintype.card κ) (small : Minimal G H w requests) :
    ((arcs H).card:ℝ) ≤ directedTarget (Fintype.card κ) requests.card := by
  classical
  obtain ⟨W,p,wp,uniq,sub⟩ := reduceMinimal requests pos small
  obtain ⟨P,_,le⟩ := assignClaims requests Prod.fst Prod.snd p wp uniq
  have bound : requests.card ≤ Fintype.card κ ^ 2 := by
    simpa [pow_two] using Finset.card_le_univ requests
  exact (show ((arcs H).card:ℝ) ≤ ((routeUnion requests p).card:ℝ) by
    exact_mod_cast Finset.card_le_card sub).trans
    (le.trans (directedAll P wp (by exact_mod_cast nonempty) (by exact_mod_cast bound)))

#print axioms directedPreserver
end KleinSwap
