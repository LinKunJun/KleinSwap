import CutRefine
import Regularity
import KleinProjection
import TowerGrowth
open Finset
namespace KleinSwap.Regularity
variable {α : Type} [DecidableEq α] [Fintype α]

abbrev Triple (α : Type) := Fin 3 → α → α → ℝ

noncomputable def energy (W : Triple α) (P : α → Finset α) := ∑ j, normSq (proj P (W j))

def Bounded (W : Triple α) := ∀ j x y, 0 ≤ W j x y ∧ W j x y ≤ 1

theorem energyRange {W : Triple α} (h : Bounded W) {P : α → Finset α}
    {k : ℕ} (ep : Equi P k) :
    0 ≤ energy W P ∧ energy W P ≤ 3*(Fintype.card α:ℝ)^2 := by
  refine ⟨sum_nonneg (fun _ _ => neNorm _),?_⟩
  have b (j : Fin 3) (_hj : j ∈ (univ : Finset (Fin 3))) :
      normSq (proj P (W j)) ≤ (Fintype.card α:ℝ)^2 := by
    apply (norm_proj_le ep _).trans
    have t := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ)
      fun y _ => pow_le_pow_left₀ (h j x y).1 (h j x y).2 2
    simpa [normSq,pow_two] using t
  simpa [energy] using sum_le_sum b

theorem energyIncrement {P : α → Finset α} {k L : ℕ}
    (pk : 0 < k) (pl : 0 < L) (eq : Equi P (k*(L*L)))
    {W : Triple α} (h : Bounded W)
    (η : ℝ) (pe : 0 < η) (hl : 4 ≤ η*L)
    (bad : ¬ ∀ j, CutOk P (W j) η) :
    ∃ Q, Equi Q k ∧ Refines Q P ∧
      energy W P + η^2/4*(Fintype.card α:ℝ)^2 < energy W Q := by
  classical
  obtain ⟨j,hj⟩ := not_forall.mp bad
  obtain ⟨Q,e,r,a,b,regular,large⟩ := oneStep P k L pk pl eq (W j) (h j) η hl hj
  let inc := fun i x y => proj Q (W i) x y - proj P (W i) x y
  have step : dot (diff P (W j)) (mask a b) = dot (inc j) (mask a b) := by
    simp only [dot,diff,inc,sub_mul,sum_sub_distrib]
    rw [test_proj e (W j) regular]
  rw [step] at large
  have le := single_le_sum (f:=fun i => normSq (inc i))
    (fun i _ => neNorm _) (mem_univ j)
  have de : energy W Q = energy W P + ∑ i, normSq (inc i) := by
    unfold energy
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => pythagoras eq e r _
  exact ⟨Q,e,r,by rw [de]; exact add_lt_add_right ((energySignal _ _ _ _ pe large).trans_le le) _⟩
#print axioms energyIncrement

theorem firstGood {W : Triple α} (h : Bounded W) (L k : ℕ) (pk : 0 < k) (pl : 0 < L)
    (η : ℝ) (pe : 0 < η) (hl : 4 ≤ η*L)
    (m : ℕ) (P : α → Finset α) (ep : Equi P (k*L^(2*m))) :
    (∃ (R : α → Finset α) (t : ℕ), 0 < t ∧ Equi R (k*t) ∧ Refines R P ∧
      ∀ j, CutOk R (W j) η) ∨
    (∃ Q, Equi Q k ∧ Refines Q P ∧
      energy W P + m*(η^2/4*(Fintype.card α:ℝ)^2) ≤ energy W Q) := by
  classical
  induction m generalizing P with
  | zero =>
    right
    exact ⟨P,by simpa using ep,fun _ => Subset.rfl,by simp⟩
  | succ m ih =>
    by_cases early : ∀ j, CutOk P (W j) η
    · exact .inl ⟨P,_,pow_pos pl _,ep,fun _ => Subset.rfl,early⟩
    have size : k * L^(2*(m+1)) = (k*L^(2*m))*(L*L) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.pow_add,←Nat.mul_assoc,pow_two]
    rw [size] at ep
    obtain ⟨Q,eq,r,b⟩ :=
      energyIncrement (Nat.mul_pos pk (pow_pos pl (2*m))) pl ep h η pe hl early
    rcases ih Q eq with ⟨R,t,pt,er,rr,ok⟩ | ⟨R,er,rr,inc⟩
    · exact .inl ⟨R,t,pt,er,neRef rr r,ok⟩
    · exact .inr ⟨R,er,neRef rr r,by push_cast;linarith⟩
#print axioms firstGood



def Restriction (α : Type) [Fintype α] [DecidableEq α] :=
  ∀ {P Q : α → Finset α} {k l : ℕ} {w : α → α → ℝ} {η : ℝ},
    Equi P k → Equi Q l → Refines Q P → CutOk P w η → CutOk Q w (2*η)

theorem equitableStep (refineCut : Restriction α) (pn : 0 < Fintype.card α)
    {W : Triple α} (h : Bounded W) (L k : ℕ) (pk : 0 < k) (pl : 0 < L)
    (η : ℝ) (pe : 0 < η) (hl : 4 ≤ η*L)
    (m : ℕ) (hm : 12 < (m:ℝ)*η^2) (P : α → Finset α) (ep : Equi P (k*L^(2*m))) :
    ∃ Q, Equi Q k ∧ Refines Q P ∧ ∀ j, CutOk Q (W j) (2*η) := by
  rcases firstGood h L k pk pl η pe hl m P ep with ⟨R,t,pt,er,rr,ok⟩ | ⟨Q,eq,_,b⟩
  · obtain ⟨Q,_,e,r,_,_⟩ := refineOne R ∅ k t pk er
    exact ⟨Q,e,neRef r rr,fun j => refineCut er e r (ok j)⟩
  · have g : 0 < (Fintype.card α:ℝ)^2 := by positivity
    have a := mul_lt_mul_of_pos_right hm g
    exfalso
    linarith only [b,a,(energyRange h eq).2,(energyRange h ep).1]

open KleinSwap.Growth

theorem nestWith (refineCut : Restriction α) {r s N : ℕ} (hr : 0 < r) (hs : 0 < s)
    (total : Fintype.card α = s * d r N) (G : Triple α) (C ρ : ℝ)
    (var : ∀ j, normSq (G j) ≤ C^2 * (Fintype.card α:ℝ)^2)
    (enough : 8*C^2 < (N:ℝ)*ρ^2) :
    ∃ i < N, ∃ P Q, Equi P (k r s N i) ∧ Equi Q (k r s N (i+1)) ∧ Refines Q P ∧
      (∀ j, CutOk Q (fun x y => if 0 < G j x y then 1 else 0) (2 * eta r i)) ∧
      normSq (fun x y => proj Q (G 0) x y - proj P (G 0) x y) +
        normSq (fun x y => proj Q (G 1) x y - proj P (G 1) x y) ≤
          (Fintype.card α:ℝ)^2*(ρ^2/4) := by
  classical
  let W : Triple α := fun j x y => if 0 < G j x y then 1 else 0
  have bw : Bounded W := by
    intro j x y
    unfold W
    split <;> simp
  have pn : 0 < Fintype.card α := total.symm ▸ (Nat.mul_pos hs (d_pos hr N))
  let E := fun P => normSq (proj P (G 0)) + normSq (proj P (G 1))
  let b := (Fintype.card α:ℝ)^2*(ρ^2/4)
  by_contra no
  have run (i : ℕ) (hi : i ≤ N) : ∃ P, Equi P (k r s N i) ∧ i*b ≤ E P := by
    induction i with
    | zero =>
      refine ⟨fun _ => univ,?_,?_⟩
      · intro x
        simp [k_zero,total]
      · simpa [E] using add_nonneg (neNorm (proj (fun _ => univ) (G 0)))
          (neNorm (proj (fun _ => univ) (G 1)))
    | succ i ih =>
      obtain ⟨P,ep,lower⟩ := ih (Nat.le_of_succ_le hi)
      have er := ep
      rw [k_step hr s hi] at er
      obtain ⟨Q,eq,rp,ok⟩ := equitableStep refineCut pn bw (L r i) _ (k_pos hr hs N _)
        (L_pos hr i) (eta r i) (eta_pos hr i) (L_ok hr i) (m r i) (m_ok hr i) P er
      have gain : b < normSq (fun x y => proj Q (G 0) x y - proj P (G 0) x y) +
          normSq (fun x y => proj Q (G 1) x y - proj P (G 1) x y) :=
        lt_of_not_ge (fun e => no ⟨i,hi,P,Q,ep,eq,rp,ok,e⟩)
      refine ⟨Q,eq,?_⟩
      unfold E at *
      rw [pythagoras ep eq rp (G 0),pythagoras ep eq rp (G 1)]
      push_cast
      linarith only [lower,gain]
  obtain ⟨P,ep,lower⟩ := run N le_rfl
  have upper0 := (norm_proj_le ep (G 0)).trans (var 0)
  have upper1 := (norm_proj_le ep (G 1)).trans (var 1)
  unfold E b at lower
  have a := mul_lt_mul_of_pos_right enough (show 0 < (Fintype.card α:ℝ)^2 by positivity)
  linarith only [a,lower,upper0,upper1]
#print axioms nestWith


theorem nested {r s N : ℕ} (hr : 0 < r) (hs : 0 < s)
    (total : Fintype.card α = s * d r N) (G : Triple α) (C ρ : ℝ)
    (var : ∀ j, normSq (G j) ≤ C^2 * (Fintype.card α:ℝ)^2)
    (enough : 8*C^2 < (N:ℝ)*ρ^2) :
    ∃ i < N, ∃ P Q, Equi P (k r s N i) ∧ Equi Q (k r s N (i+1)) ∧ Refines Q P ∧
      (∀ j, CutOk Q (fun x y => if 0 < G j x y then 1 else 0) (2 * eta r i)) ∧
      normSq (fun x y => proj Q (G 0) x y - proj P (G 0) x y) +
        normSq (fun x y => proj Q (G 1) x y - proj P (G 1) x y) ≤
          (Fintype.card α:ℝ)^2*(ρ^2/4) :=
  nestWith (fun ep eq sub h => cutRefine ep eq sub h) hr hs total G C ρ var enough

#print axioms nested
end KleinSwap.Regularity
