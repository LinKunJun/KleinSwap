import KleinClone
import RegIter
import ProjBridge
import SupportBridge
import Threshold

namespace KleinSwap
open Support
theorem lowerDensity {I : Type} [Fintype I] {m : I → ℝ} {B D Q V : Fin 3 → I → I → ℝ} {ρ C d : ℝ}
    (proj : Projected m B D Q V ρ C (d*C)) (r : 0 < ρ) (small : ρ ≤ 1) (pc : 1 ≤ C) (pd : 1 ≤ d) :
    Growth.threshold d C ρ ≤ Count.Density m (V 0) (V 0) (V 1) (V 1) (V 2) (V 2) := by
  unfold Growth.threshold
  exact projectedDensity proj r small pc pd

set_option maxRecDepth 1200
attribute [local irreducible] Growth.d Growth.k Growth.eta Growth.threshold
open ClassicalInputs Finset Real Regularity Support

set_option maxHeartbeats 180000 in
theorem finiteSupportProof : FiniteSupport 1024 := by
  classical
  intro I inst nonempty G ρ C hp small hc bounds avoids
  let s := Fintype.card I
  let r := ⌈C/ρ⌉₊
  let N := 1 + ⌈8*(C/ρ)^2⌉₊
  obtain ⟨b,eb⟩ : ∃ b, b = Growth.d r N := ⟨_,rfl⟩
  have hr : 0 < r := Growth.ceil_pos hc hp small
  have hs : 0 < s := Fintype.card_pos
  have hb : 0 < b := by rw [eb]; exact Growth.d_pos hr N
  have hn : 0 < (Fintype.card (I × Fin b):ℝ) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast Nat.mul_pos hs hb
  have total : Fintype.card (I × Fin b) = s * Growth.d r N := by
    rw [Fintype.card_prod,Fintype.card_fin,eb]
  have enough : 8*C^2 < (N:ℝ)*ρ^2 := by
    have z : 8*(C/ρ)^2 < (N:ℝ) := by
      unfold N
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [Nat.le_ceil (8*(C/ρ)^2)]
    rw [div_pow,←mul_div_assoc] at z
    exact (div_lt_iff₀ (pow_pos hp 2)).mp z
  let A : Fin 3 → I × Fin b → I × Fin b → ℝ := fun j => clone (G j)
  let W := fun j => support (A j)
  have size (j) : normSq (A j) ≤ (Fintype.card (I × Fin b):ℝ)^2*C^2 :=
    cloneNorm (G j) b C (bounds j).2.2
  obtain ⟨i,hi,P,Q,ep,eq,ref,cut,err⟩ := nested hr hs total A C ρ
    (fun j => (size j).trans_eq (mul_comm _ _)) enough
  have card : (blocks P).card = Growth.d r i := by
    apply Nat.eq_of_mul_eq_mul_right (Growth.k_pos hr hs N i)
    rw [cardBlocks ep,total,Growth.k_prod hr s hi.le]
  have projH := projected A ρ C ep eq ref hn (zero_le_one.trans hc)
    (fun j x y => (bounds j).1 x.1 y.1)
    (fun j => clonePSD (G j) ρ b (bounds j).2.1) size err
  obtain ⟨u,eu⟩ : ∃ u : ℕ, Growth.d r i = u := ⟨_,rfl⟩
  rw [card,eu] at projH
  have up : 0 < u := eu ▸ Growth.d_pos hr i
  have pd : (0:ℝ) < u := Nat.cast_pos.mpr up
  have one : (1:ℝ) ≤ u := by exact_mod_cast up
  let m := fun _ : I × Fin b => (Fintype.card (I × Fin b):ℝ)⁻¹
  let t := Growth.threshold u C ρ
  have tp : 0 < t := Growth.threshold_pos pd (zero_lt_one.trans_le hc) hp
  have test (j : Fin 3) : Count.Cut m (proj Q (W j)) (W j) (t/12) := by
    intro X Y
    have eta : 2 * Growth.eta r i ≤ Growth.threshold (Growth.d r i) C ρ / 12 := Growth.etaBound hc hp small i
    rw [eu] at eta
    exact (cutBridge hn (cut j) X Y).trans eta
  have realS : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr hs
  have density := lowerDensity projH hp small hc one
  have upper : (Fintype.card I:ℝ) ≤ 12 / t :=
    Count.sizeBound projH.pm projH.unit realS (cloneFibers realS hb) tp
      (projH.pv 0) (projH.pv 1) (projH.pv 2)
      (supportUnit (A 0)) (supportUnit (A 1)) (supportUnit (A 2))
      (test 0) (test 1) (test 2)
      density
      (avoidClones G b avoids)
  apply Growth.endBound hc hp small hi.le
  change (Fintype.card I:ℝ) * Growth.threshold (Growth.d r i) C ρ ≤ 12
  rw [eu]
  exact (le_div_iff₀ tp).mp upper

theorem theoremOneIterated {κ : Type} [Fintype κ] [DecidableEq κ]
    {G H : κ → κ → Prop} {w : Edge κ → ℝ} (requests : Finset (κ × κ))
    (pos : ∀ x y, G x y → 0 < w (x,y)) (nonempty : 1 ≤ Fintype.card κ)
    (small : Minimal G H w requests) {C : ℝ} (hc : 1 ≤ C)
    (limit : (requests.card:ℝ) ≤ C*Fintype.card κ) (pl : 0 < (requests.card:ℝ)) :
    ((arcs H).card:ℝ) ≤ (3*√(√(iterConstant 1024 C))) * (Fintype.card κ:ℝ) *
      √(requests.card:ℝ) / √(√(1 + (logStar requests.card:ℝ))) :=
  iteratedUpper requests pos nonempty small finiteSupportProof (by norm_num) hc limit pl

#print axioms finiteSupportProof
#print axioms theoremOneIterated
end KleinSwap
