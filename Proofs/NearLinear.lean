import Gram
import KleinTower
import KleinExtract
namespace KleinSwap
open Finset Real ClassicalInputs
def Avoids {I : Type} (G : Fin 3 → I → I → ℝ) :=
  ¬∃ x y z t : I, x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
      0 < G 0 x y ∧ 0 < G 0 z t ∧ 0 < G 1 x z ∧ 0 < G 1 y t ∧
      0 < G 2 x t ∧ 0 < G 2 y z

-- A proposition, not an axiom. Its proof is supplied by the finite partition argument.
def FiniteSupport (K : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (G : Fin 3 → I → I → ℝ)
    (ρ C : ℝ), 0 < ρ → ρ ≤ 1 → 1 ≤ C →
    (∀ j, (∀ i k, 0 ≤ G j i k) ∧ PSD (fun i k => G j i k - ρ) ∧
      (∑ i, ∑ k, (G j i k)^2) ≤ (Fintype.card I:ℝ)^2 * C^2) →
    Avoids G → (logStar (Fintype.card I) : ℝ) ≤ K*(C/ρ)^2

theorem starTransfer {p s : ℕ} {c B : ℝ} (cp : 0 < c) (cl : c ≤ 1)
    (size : c^2*p ≤ 36*s) (bound : (logStar s:ℝ)*c^4 ≤ B) :
    (1+(logStar p:ℝ))*c^4 ≤ B + 1300 := by
  have pc : 0 ≤ c^4 := by positivity
  have cb := pow_le_pow_left₀ cp.le cl 4
  by_cases h : p ≤ s^2
  · have e : (logStar p:ℝ) ≤ logStar s + 2 := by exact_mod_cast logStar_sq h
    linarith only [mul_le_mul_of_nonneg_right e pc,cb,bound]
  · have h' : (s:ℝ)^2 ≤ p := by exact_mod_cast (le_of_not_ge h)
    have e := pow_le_pow_left₀ (show 0 ≤ c^2*p by positivity) size 2
    have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have sq : c^4*p ≤ 1296 := by
      apply le_of_mul_le_mul_right _ pp
      linarith only [e,h']
    have l : (logStar p:ℝ) ≤ p := by exact_mod_cast logStar_le p
    have b : 0 ≤ B := le_trans (by positivity) bound
    linarith only [sq,mul_le_mul_of_nonneg_right l pc,cb,b]

variable {α κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ} {L : Finset α}

theorem starClaims (P : Claims G w L.toList) (pos : ∀ x y, G x y → 0 < w (x,y))
    {K C c : ℝ} (lemma5 : FiniteSupport K) (kp : 0 ≤ K) (cp : 0 < c)
    (cl : c ≤ 1) (hc : 1 ≤ C) (np : 0 < (Fintype.card κ:ℝ))
    (pl : 0 < (L.card:ℝ)) (limit : (L.card:ℝ) ≤ C*Fintype.card κ)
    (cap : (L.card:ℝ) ≤ (Fintype.card κ:ℝ)^2)
    (large : c*(Fintype.card κ:ℝ)*√(L.card:ℝ) ≤ ∑ i ∈ L, ((tails P.owns i).card:ℝ)) :
    (1+(logStar L.card:ℝ))*c^4 ≤ K*(8+C^2)*576^2 + 1300 + 576*C^2 := by
  have kk : 0 ≤ K*(8+C^2)*576^2 := by positivity
  have cc : c^2 ≤ 1 := by nlinarith
  rcases windowsOrSmall P _ c C np rfl cp pl limit cap large with small|⟨s,h,sub,ne,size,big,low⟩
  · have l : (logStar L.card:ℝ) ≤ L.card := by exact_mod_cast logStar_le L.card
    have t := pow_le_pow_left₀ (by positivity) small 2
    rw [mul_pow,sq_sqrt pl.le] at t
    have cb := pow_le_pow_left₀ cp.le cl 4
    linarith only [kk,t,cb,mul_le_mul_of_nonneg_right cc pl.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cc pl.le) (sq_nonneg c),
      mul_le_mul_of_nonneg_right l (show 0 ≤ c^4 by positivity)]
  · letI : Nonempty ↥s := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    have subcap := (show (s.card:ℝ) ≤ L.card by exact_mod_cast card_le_card sub).trans limit
    have rb : 0 < c^2/576 := by positivity
    have r1 : c^2/576 ≤ 1 := by linarith
    have c1 : 1 ≤ √(8+C^2) := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt (by positivity)]; nlinarith
    have bound := lemma5 ↥s (Gram.gram P s h) (c^2/576) (√(8+C^2)) rb r1 c1
      (by
        intro j
        rw [Fintype.card_coe,sq_sqrt (by positivity)]
        exact Gram.gramBounds P s sub h j pos big np C _ subcap low)
      (Gram.noGramPattern P s sub h)
    rw [Fintype.card_coe,div_pow,sq_sqrt (by positivity),div_pow,←pow_mul] at bound
    have main : (logStar s.card:ℝ)*c^4 ≤ K*(8+C^2)*576^2 := by
      have e := mul_le_mul_of_nonneg_right bound (show (0:ℝ) ≤ c^4 by positivity)
      apply e.trans
      norm_num
      apply le_of_eq
      field_simp
    linarith only [starTransfer cp cl size main, sq_nonneg C]
end KleinSwap

namespace KleinSwap
open Real Finset
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {G H : κ → κ → Prop} {w : Edge κ → ℝ}

def iterConstant (K C : ℝ) := K*(8+C^2)*576^2 + 1300 + 576*C^2

theorem preserverFourth (requests : Finset (κ × κ))
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (nonempty : 1 ≤ Fintype.card κ) (small : Minimal G H w requests)
    {K C : ℝ} (lemma5 : FiniteSupport K) (kp : 0 ≤ K) (hc : 1 ≤ C)
    (limit : (requests.card:ℝ) ≤ C*Fintype.card κ) (pl : 0 < (requests.card:ℝ)) :
    (1+(logStar requests.card:ℝ))*((arcs H).card:ℝ)^4 ≤
       iterConstant K C * (3 * (Fintype.card κ:ℝ) * √(requests.card:ℝ))^4 := by
  classical
  obtain ⟨W,p,wp,uniq,sub⟩ := reduceMinimal requests pos small
  obtain ⟨P,_,le⟩ := assignClaims requests Prod.fst Prod.snd p wp uniq
  have np : 0 < (Fintype.card κ:ℝ) := by exact_mod_cast nonempty
  have cap : (requests.card:ℝ) ≤ (Fintype.card κ:ℝ)^2 := by
    exact_mod_cast (show requests.card ≤ Fintype.card κ ^ 2 by
      simpa [pow_two] using Finset.card_le_univ requests)
  let B := 3 * (Fintype.card κ:ℝ) * √(requests.card:ℝ)
  have bp : 0 < B := by unfold B; positivity
  let m := ((arcs H).card:ℝ)
  have lower : m ≤ ∑ i ∈ requests, ((tails P.owns i).card:ℝ) :=
    (show m ≤ ((routeUnion requests p).card:ℝ) by unfold m; exact_mod_cast card_le_card sub).trans le
  have up : m ≤ B := lower.trans (subClaims P requests (Subset.refl _) cap)
  change _ * m^4 ≤ _ * B^4
  by_cases z : m = 0
  · rw [z,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero]
    unfold iterConstant
    positivity
  let c := m/B
  have mp : 0 < m := lt_of_le_of_ne (by unfold m; positivity) (Ne.symm z)
  have cp : 0 < c := div_pos mp bp
  have cl : c ≤ 1 := (div_le_one bp).mpr up
  have eq : c * B = m := div_mul_cancel₀ m bp.ne'
  have enough : c * (Fintype.card κ:ℝ) * √(requests.card:ℝ) ≤
        ∑ i ∈ requests, ((tails P.owns i).card:ℝ) := by
    unfold B at eq
    linarith only [eq,lower,mp]
  have a := starClaims P wp lemma5 kp cp cl hc np pl limit cap enough
  rw [←eq,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right a (pow_nonneg bp.le 4)

theorem iteratedUpper (requests : Finset (κ × κ))
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (nonempty : 1 ≤ Fintype.card κ) (small : Minimal G H w requests)
    {K C : ℝ} (lemma5 : FiniteSupport K) (kp : 0 ≤ K) (hc : 1 ≤ C)
    (limit : (requests.card:ℝ) ≤ C*Fintype.card κ) (pl : 0 < (requests.card:ℝ)) :
    ((arcs H).card:ℝ) ≤ (3*√(√(iterConstant K C))) * (Fintype.card κ:ℝ) *
       √(requests.card:ℝ) / √(√(1 + (logStar requests.card:ℝ))) := by
  have h := preserverFourth requests pos nonempty small lemma5 kp hc limit pl
  have pp : 0 ≤ iterConstant K C := by unfold iterConstant; positivity
  have ll : (0:ℝ) < 1+(logStar requests.card:ℝ) := by positivity
  apply (le_div_iff₀ (sqrt_pos_of_pos (sqrt_pos_of_pos ll))).mpr
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  simp only [mul_pow,sq_sqrt (sqrt_nonneg _),sq_sqrt pp,sq_sqrt ll.le]
  linarith only [h]
#print axioms iteratedUpper
end KleinSwap
