import AnalysisBounds

namespace KleinSwap
open Real
variable {α κ : Type} [Fintype κ]
abbrev Vectors (α κ : Type) := α → Fin 3 → κ → ℝ

noncomputable def avg (Z : Vectors α κ) (s : Finset α) (j : Fin 3) (k : κ) :=
  (∑ i ∈ s, Z i j k) / (s.card : ℝ)

noncomputable def energy (Z : Vectors α κ) (s : Finset α) : ℝ :=
  ∑ j, ∑ k, (avg Z s j k)^2

noncomputable def deviation (Z : Vectors α κ) (s u : Finset α) : ℝ :=
  ∑ j, ∑ k, (avg Z u j k - avg Z s j k)^2

theorem devNonneg (Z : Vectors α κ) (s u : Finset α) : 0 ≤ deviation Z s u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem varianceFormula (Z : Vectors α κ) (s u v : Finset α) (a : ℝ)
    (mix : ∀ j k, avg Z s j k = a*avg Z u j k + (1-a)*avg Z v j k) :
    a*deviation Z s u + (1-a)*deviation Z s v =
    a*energy Z u + (1-a)*energy Z v - energy Z s := by
  simp only [deviation,energy,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mix]; ring

theorem coordinateLower (s u v : ℝ) :
    3/4*s^2 - 4*((u-s)^2+(v-s)^2) ≤ u*v := by
  linarith only [sq_nonneg (s/2+(u-s)+(v-s)),sq_nonneg (u-v),
    sq_nonneg (u-s),sq_nonneg (v-s)]

theorem crossDensity (Z : Vectors α κ) {s u v : Finset α} {D : ℝ}
    (d : 0 < D) (j : Fin 3) (base : D ≤ ∑ k, (avg Z s j k)^2)
    (du : deviation Z s u ≤ D/64) (dv : deviation Z s v ≤ D/64) :
    D/2 < ∑ k, avg Z u j k * avg Z v j k := by
  have h (t : Finset α) : (∑ k, (avg Z t j k - avg Z s j k)^2) ≤ deviation Z s t :=
    Finset.single_le_sum (f := fun i => ∑ k, (avg Z t i k - avg Z s i k)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have lb := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    coordinateLower (avg Z s j k) (avg Z u j k) (avg Z v j k))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib] at lb
  linarith only [d,base,h u,h v,du,dv,lb]

theorem maximizePotential (Z : Vectors α κ) (all : Finset α) (H δ η : ℝ)
    (hH : 0 < H) (hd : 0 < δ) (he : 0 < η) (adm : H ≤ all.card)
    (large : H / δ * exp (7/η) ≤ all.card)
    (bounded : ∀ s ⊆ all, H ≤ s.card → energy Z s ≤ 6) :
    ∃ s ⊆ all, H/δ ≤ s.card ∧ ∀ u ⊆ s, H ≤ u.card →
      energy Z u + η*log u.card ≤ energy Z s + η*log s.card := by
  classical
  let sets := all.powerset.filter fun s => H ≤ s.card
  let f := fun s : Finset α => energy Z s + η*log s.card
  have ha : all ∈ sets := by simp [sets,adm]
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image sets f ⟨all,ha⟩
  obtain ⟨mem,hsize⟩ := Finset.mem_filter.mp hs
  have sub := Finset.mem_powerset.mp mem
  have nn : 0 ≤ energy Z all :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨s,sub,retainedSize (hH.trans_le hsize) hH hd he large
    (hmax all ha) nn (bounded s sub hsize),?_⟩
  intro u hu h
  exact hmax u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hu.trans sub),h⟩)

theorem averageProduct (Z : Vectors α κ) (u v : Finset α) (j : Fin 3) :
    (∑ k, avg Z u j k * avg Z v j k) =
      (∑ x ∈ u, ∑ y ∈ v, ∑ k, Z x j k * Z y j k) / ((u.card:ℝ)*v.card) := by
  simp only [avg,div_mul_div_comm]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=u) (t:=v)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem energyBound (Z : Vectors α κ) {all s : Finset α} {H : ℝ}
    (hH : 0 < H) (sub : s ⊆ all) (size : H ≤ s.card)
    (diag : ∀ i ∈ all, ∀ j, (∑ k, (Z i j k)^2) = H)
    (off : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → ∀ j, (∑ k, Z i j k*Z y j k) ≤ 1) :
    energy Z s ≤ 6 := by
  classical
  have pos := hH.trans_le size
  have color (j : Fin 3) : (∑ k, (avg Z s j k)^2) ≤ 2 := by
    simp only [pow_two]
    rw [averageProduct]
    apply (div_le_iff₀ (mul_pos pos pos)).mpr
    have row (i : α) (hi : i ∈ s) :
        (∑ y ∈ s, ∑ k, Z i j k*Z y j k) ≤ (s.card:ℝ) + H := by
      calc
        _ ≤ ∑ y ∈ s, (1 + if i = y then H else 0) := by
          apply Finset.sum_le_sum
          intro y hy
          by_cases e : i = y
          · subst y
            simp only [↓reduceIte,← pow_two,diag i (sub hi) j]
            linarith
          · simpa [e] using off i (sub hi) y (sub hy) e j
        _ = _ := by simp [Finset.sum_add_distrib,hi]
    have h := Finset.sum_le_sum row
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    linarith only [h,mul_le_mul_of_nonneg_left size pos.le]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => color i)
  norm_num [energy] at h ⊢
  exact h

theorem uniformDeviation (Z : Vectors α κ) {s u : Finset α} {H δ η : ℝ}
    (hH : 0 < H) (hd : 0 < δ) (he : 0 < η)
    (large : H / δ ≤ s.card)
    (best : ∀ t ⊆ s, H ≤ t.card →
      energy Z t + η*log t.card ≤ energy Z s + η*log s.card)
    (sub : u ⊆ s) (minSize : δ * s.card ≤ u.card) (maxSize : 2*(u.card:ℝ) ≤ s.card) :
    deviation Z s u ≤ η * log (exp 1 / δ) := by
  classical
  let v := s \ u
  let a := (u.card:ℝ) / s.card
  have hs := (div_pos hH hd).trans_le large
  have hu : H ≤ u.card := by
    rw [div_le_iff₀ hd] at large
    linarith
  have hvEq : (v.card:ℝ) = (s.card:ℝ) - u.card := by
    unfold v
    rw [Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub)]
  have hv : H ≤ v.card := by linarith
  have aEq : a*(s.card:ℝ) = u.card := div_mul_cancel₀ _ hs.ne'
  have bEq : (1-a)*(s.card:ℝ) = v.card := by linarith
  have lo : δ ≤ a := (le_div_iff₀ hs).mpr minSize
  have hi : a < 1 := (div_lt_iff₀ hs).mpr (by linarith)
  have mix (j : Fin 3) (k : κ) :
      avg Z s j k = a*avg Z u j k + (1-a)*avg Z v j k := by
    have hm (t : Finset α) (ht : H ≤ t.card) :
        (t.card:ℝ) * avg Z t j k = ∑ i ∈ t, Z i j k :=
      mul_div_cancel₀ _ (hH.trans_le ht).ne'
    have sum : (∑ i ∈ v, Z i j k) + (∑ i ∈ u, Z i j k) = ∑ i ∈ s, Z i j k :=
      Finset.sum_sdiff sub
    apply mul_left_cancel₀ hs.ne'
    rw [hm s (by linarith),mul_add,← mul_assoc,← mul_assoc,
      mul_comm _ a, mul_comm _ (1-a),aEq,bEq,hm u hu,hm v hv,add_comm]
    exact sum.symm
  apply potentialDrop hd lo hi hs he _ _ (varianceFormula Z s u v a mix) (devNonneg Z s v)
  · rw [aEq]; exact best u sub hu
  · rw [bEq]; exact best v Finset.sdiff_subset hv

#print axioms crossDensity
#print axioms energyBound
#print axioms uniformDeviation


theorem denseColorPools (Z : Vectors α κ) (all : Finset α) (H D δ η : ℝ)
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < δ) (he : 0 < η)
    (adm : H ≤ all.card) (large : H / δ * exp (7/η) ≤ all.card)
    (param : η * log (exp 1 / δ) ≤ D / 64)
    (diag : ∀ i ∈ all, ∀ j, (∑ k, (Z i j k)^2) = H)
    (off : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → ∀ j, (∑ k, Z i j k*Z y j k) ≤ 1)
    (base : ∀ s ⊆ all, s.Nonempty → ∀ j, D ≤ ∑ k, (avg Z s j k)^2) :
    ∃ s ⊆ all, H/δ ≤ s.card ∧
      ∀ u ⊆ s, ∀ v ⊆ s, Disjoint u v →
      δ * s.card ≤ u.card → 2*(u.card:ℝ) ≤ s.card →
      δ * s.card ≤ v.card → 2*(v.card:ℝ) ≤ s.card →
      ∀ j, D/2 * ((u.card:ℝ)*v.card) <
       ∑ x ∈ u, ∑ y ∈ v, (if 0 < ∑ k, Z x j k * Z y j k then (1:ℝ) else 0) := by
  obtain ⟨s,sub,size,best⟩ := maximizePotential Z all H δ η hH hd he adm large
    (fun _ ss hh => energyBound Z hH ss hh diag off)
  have hs := (div_pos hH hd).trans_le size
  have mem : s.Nonempty := Finset.card_pos.mp (by exact_mod_cast hs)
  refine ⟨s,sub,size,?_⟩
  intro u hu v hv dis umin umax vmin vmax j
  have du := (uniformDeviation Z hH hd he size best hu umin umax).trans param
  have dv := (uniformDeviation Z hH hd he size best hv vmin vmax).trans param
  have h := crossDensity Z hD j (base s sub mem j) du dv
  rw [averageProduct] at h
  have hu' := (mul_pos hd hs).trans_le umin
  have hv' := (mul_pos hd hs).trans_le vmin
  apply lt_of_lt_of_le ((lt_div_iff₀ (mul_pos hu' hv')).mp h)
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  have ne : x ≠ y := by
    intro eq
    subst y
    exact Finset.disjoint_left.mp dis hx hy
  split
  · exact off x (sub (hu hx)) y (sub (hv hy)) ne j
  · exact le_of_not_gt (by assumption)

#print axioms denseColorPools
theorem lemmaFourParams {H D s : ℝ} (hD : 0 < D) (d1 : D ≤ 1) (dh : D ≤ H)
    (large : H * exp (512 / D * log (256 * exp 1 / D^2)) ≤ s) :
    let δ := D^2/256
    ∃ η : ℝ, 0 < δ ∧ 0 < η ∧ H ≤ s ∧ H/δ * exp (7/η) ≤ s ∧
      η * log (exp 1 / δ) ≤ D/64 ∧ 256 ≤ H/δ := by
  let δ := D^2/256
  have hd : 0 < δ := by unfold δ; positivity
  have hH := hD.trans_le dh
  have bound : δ ≤ 1 := by unfold δ; nlinarith
  let l := log (exp 1 / δ)
  have logId : l = 1 - log δ := by unfold l; rw [log_div (exp_pos _).ne' hd.ne',log_exp]
  have logneg := log_le_log hd bound
  rw [log_one] at logneg
  have hp : 1 ≤ l := by linarith
  have lp : 0 < l := by linarith
  let η := D/(64*l)
  have he : 0 < η := by unfold η; positivity
  have id : 256*exp 1/D^2 = exp 1/δ := by unfold δ; field_simp
  rw [id] at large
  have hk : -log δ ≤ 1/η := by
    rw [le_div_iff₀ he]
    unfold η
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 64*l)]
    nlinarith [mul_le_mul_of_nonneg_left d1 (by linarith : 0 ≤ -log δ)]
  have heq : 512 / D * l = 8/η := by unfold η; field_simp; ring
  have big : H / δ * exp (7/η) ≤ s := by
    apply le_trans _ large
    rw [show H / δ = H * δ⁻¹ by ring,mul_assoc,← exp_log (inv_pos.mpr hd),
        ← exp_add,log_inv]
    apply mul_le_mul_of_nonneg_left _ hH.le
    apply exp_le_exp.mpr
    change -log δ + 7/η ≤ 512 / D * l
    rw [heq, show (8:ℝ)/η = 1/η+7/η by ring]
    exact add_le_add_left hk _
  have h0 : H ≤ H/δ := (le_div_iff₀ hd).mpr (by nlinarith)
  have h1 : 1 ≤ exp (7/η) := Real.one_le_exp_iff.mpr (by positivity)
  have hs := (le_mul_of_one_le_right (div_pos hH hd).le h1).trans big
  refine ⟨η,hd,he,h0.trans hs,big,?_,?_⟩
  · change η*l ≤ D/64
    unfold η
    apply le_of_eq
    field_simp
  · rw [le_div_iff₀ hd]
    unfold δ
    nlinarith

#print axioms lemmaFourParams


theorem fourPools (s : Finset α) :
    ∃ a b c d : Finset α, a ⊆ s ∧ b ⊆ s ∧ c ⊆ s ∧ d ⊆ s ∧
      Disjoint a b ∧ Disjoint a c ∧ Disjoint a d ∧ Disjoint b c ∧ Disjoint b d ∧
      Disjoint c d ∧ a.card = s.card / 4 ∧ b.card = s.card / 4 ∧
      c.card = s.card / 4 ∧ d.card = s.card / 4 := by
  classical
  obtain ⟨a,ha,ca⟩ := Finset.exists_subset_card_eq (s:=s) (n:=s.card/4) (by omega)
  have asz := Finset.card_sdiff_add_card_eq_card ha
  obtain ⟨b,hb,cb⟩ := Finset.exists_subset_card_eq (s:=s \ a) (n:=s.card/4) (by omega)
  have bsz := Finset.card_sdiff_add_card_eq_card hb
  obtain ⟨c,hc,cc⟩ := Finset.exists_subset_card_eq (s:=(s \ a) \ b) (n:=s.card/4) (by omega)
  have csz := Finset.card_sdiff_add_card_eq_card hc
  obtain ⟨d,hd,cd⟩ := Finset.exists_subset_card_eq (s:=((s \ a) \ b) \ c) (n:=s.card/4) (by omega)
  have hcb := hc.trans Finset.sdiff_subset
  have hdc := hd.trans Finset.sdiff_subset
  have hdb := hdc.trans Finset.sdiff_subset
  exact ⟨a,b,c,d,ha,hb.trans Finset.sdiff_subset,hcb.trans Finset.sdiff_subset,
    hdb.trans Finset.sdiff_subset,Finset.disjoint_sdiff.mono_right hb,
    Finset.disjoint_sdiff.mono_right hcb,Finset.disjoint_sdiff.mono_right hdb,
    Finset.disjoint_sdiff.mono_right hc,Finset.disjoint_sdiff.mono_right hdc,
    Finset.disjoint_sdiff.mono_right hd,ca,cb,cc,cd⟩

noncomputable def nb (Z : Vectors α κ) (v : Finset α) (j : Fin 3) (x : α) :=
  v.filter fun y => 0 < ∑ k, Z x j k * Z y j k

noncomputable def badSet (Z : Vectors α κ) (u v : Finset α) (D : ℝ) (j : Fin 3) :=
  u.filter fun x => ((nb Z v j x).card:ℝ) < D/4*v.card

def Dense (Z : Vectors α κ) (s : Finset α) (D δ : ℝ) :=
  ∀ u ⊆ s, ∀ v ⊆ s, Disjoint u v →
    δ * s.card ≤ u.card → 2*(u.card:ℝ) ≤ s.card →
    δ * s.card ≤ v.card → 2*(v.card:ℝ) ≤ s.card →
    ∀ j, D/2 * ((u.card:ℝ)*v.card) <
      ∑ x ∈ u, ∑ y ∈ v, (if 0 < ∑ k, Z x j k * Z y j k then (1:ℝ) else 0)

theorem badFew {Z : Vectors α κ} {s u v : Finset α} {D δ : ℝ} (d : 0 < D)
    (h : Dense Z s D δ) (su : u ⊆ s) (sv : v ⊆ s) (dis : Disjoint u v)
    (um : 2*u.card ≤ s.card) (vm : 2*v.card ≤ s.card) (vl : δ*s.card ≤ v.card)
    (j : Fin 3) : ((badSet Z u v D j).card:ℝ) < δ*s.card := by
  let b := badSet Z u v D j
  have sub : b ⊆ u := Finset.filter_subset _ _
  have bm : 2*b.card ≤ s.card := by have := Finset.card_le_card sub; omega
  by_contra! g
  have bound := h b (sub.trans su) v sv (dis.mono_left sub) g
    (by exact_mod_cast bm) vl (by exact_mod_cast vm) j
  simp only [Finset.sum_boole] at bound
  have upper : (∑ x ∈ b, ((nb Z v j x).card:ℝ)) ≤ ∑ _x ∈ b, D/4*v.card := by
    apply Finset.sum_le_sum
    intro x hx
    exact (Finset.mem_filter.mp hx).2.le
  rw [Finset.sum_const,nsmul_eq_mul] at upper
  have gt := lt_of_lt_of_le bound upper
  have nn : 0 ≤ D*(b.card:ℝ)*v.card := by positivity
  linarith

theorem greedyFour {Z : Vectors α κ} {s : Finset α} {D : ℝ}
    (hD : 0 < D) (d1 : D ≤ 1) (big : 256 ≤ (s.card:ℝ))
    (h : Dense Z s D (D^2/256)) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, ∃ t ∈ s,
      x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
      (0 < ∑ k, Z x 0 k * Z y 0 k) ∧ (0 < ∑ k, Z z 0 k * Z t 0 k) ∧
      (0 < ∑ k, Z x 1 k * Z z 1 k) ∧ (0 < ∑ k, Z y 1 k * Z t 1 k) ∧
      (0 < ∑ k, Z x 2 k * Z t 2 k) ∧ (0 < ∑ k, Z y 2 k * Z z 2 k) := by
  classical
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd,ca,cb,cc,dc⟩ := fourPools s
  let L := D^2/256*s.card
  have nat : 256 ≤ s.card := by exact_mod_cast big
  have p : 0 < L := by exact mul_pos (by positivity : 0 < D^2/256) (by linarith)
  have mid (u : Finset α) (e : u.card = s.card/4) :
      3*L ≤ u.card ∧ D/32*s.card ≤ D/4*u.card := by
    have a1 : (s.card:ℝ) ≤ 8*(u.card:ℝ) := by exact_mod_cast (by omega : s.card ≤ 8*u.card)
    have d2 : D^2 ≤ 1 := by nlinarith
    unfold L
    constructor
    · linarith [mul_le_mul_of_nonneg_right d2 (by positivity : (0:ℝ) ≤ s.card)]
    · linarith [mul_le_mul_of_nonneg_left a1 hD.le]
  have small : 2*L ≤ D/32*s.card := by
    unfold L
    linarith [mul_le_mul_of_nonneg_right (show D^2 ≤ D by nlinarith)
      (by positivity : (0:ℝ) ≤ s.card),show 0 ≤ D*(s.card:ℝ) by positivity]
  have ax := badFew hD h ha hb ab (by omega) (by omega) (by change L ≤ _; linarith [(mid b cb).1]) 0
  have ay := badFew hD h ha hc ac (by omega) (by omega) (by change L ≤ _; linarith [(mid c cc).1]) 1
  have az := badFew hD h ha hd ad (by omega) (by omega) (by change L ≤ _; linarith [(mid d dc).1]) 2
  let A := badSet Z a b D 0
  let B := badSet Z a c D 1
  let C := badSet Z a d D 2
  have count (u v : Finset α) : ((u ∪ v).card:ℝ) ≤ (u.card:ℝ)+v.card := by
    exact_mod_cast Finset.card_union_le u v
  have low : ((A ∪ B ∪ C).card:ℝ) < a.card := by
    change (A.card:ℝ) < L at ax
    change (B.card:ℝ) < L at ay
    change (C.card:ℝ) < L at az
    linarith only [count A B,count (A ∪ B) C,ax,ay,az,(mid a ca).1]
  obtain ⟨x,xa,good⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by exact_mod_cast low : (A ∪ B ∪ C).card < a.card)
  simp only [A,B,C,badSet,Finset.mem_union,Finset.mem_filter,xa,true_and,not_or,not_lt] at good
  let b' := nb Z b 0 x
  let c' := nb Z c 1 x
  let d' := nb Z d 2 x
  have sb : b' ⊆ b := Finset.filter_subset _ _
  have sc : c' ⊆ c := Finset.filter_subset _ _
  have sd : d' ⊆ d := Finset.filter_subset _ _
  have bm : 2*b'.card ≤ s.card := by have := Finset.card_le_card sb; omega
  have cm : 2*c'.card ≤ s.card := by have := Finset.card_le_card sc; omega
  have dm : 2*d'.card ≤ s.card := by have := Finset.card_le_card sd; omega
  have lb : 2*L ≤ b'.card := small.trans ((mid b cb).2.trans good.1.1)
  have lc : D/32*s.card ≤ c'.card := (mid c cc).2.trans good.1.2
  have ld : D/32*s.card ≤ d'.card := (mid d dc).2.trans good.2
  let M := badSet Z b' c' D 2
  let N := badSet Z b' d' D 1
  have m : (M.card:ℝ) < L := badFew hD h (sb.trans hb) (sc.trans hc)
    ((bc.mono_left sb).mono_right sc) bm cm (by change L ≤ _; linarith) 2
  have n : (N.card:ℝ) < L := badFew hD h (sb.trans hb) (sd.trans hd)
    ((bd.mono_left sb).mono_right sd) bm dm (by change L ≤ _; linarith) 1
  have low2 : ((M ∪ N).card:ℝ) < b'.card := by linarith only [m,n,count M N,lb]
  obtain ⟨y,yb,good2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by exact_mod_cast low2 : (M ∪ N).card < b'.card)
  simp only [M,N,badSet,Finset.mem_union,Finset.mem_filter,yb,true_and,not_or,not_lt] at good2
  let U := nb Z c' 2 y
  let V := nb Z d' 1 y
  have su : U ⊆ c' := Finset.filter_subset _ _
  have sv : V ⊆ d' := Finset.filter_subset _ _
  have lu : L ≤ U.card := by
    apply le_trans _ good2.1
    unfold L
    linarith only [mul_le_mul_of_nonneg_left lc hD.le,show 0 ≤ D^2*(s.card:ℝ) by positivity]
  have lv : L ≤ V.card := by
    apply le_trans _ good2.2
    unfold L
    linarith only [mul_le_mul_of_nonneg_left ld hD.le,show 0 ≤ D^2*(s.card:ℝ) by positivity]
  have last := h U (su.trans (sc.trans hc)) V (sv.trans (sd.trans hd))
    ((cd.mono_left (su.trans sc)).mono_right (sv.trans sd)) lu
    (by exact_mod_cast (by have := Finset.card_le_card su; omega : 2*U.card ≤ s.card)) lv
    (by exact_mod_cast (by have := Finset.card_le_card sv; omega : 2*V.card ≤ s.card)) 0
  have pair : ∃ z ∈ U, ∃ t ∈ V, 0 < ∑ k, Z z 0 k * Z t 0 k := by
    by_contra! none
    have h0 : (∑ z ∈ U, ∑ t ∈ V,
        (if 0 < ∑ k, Z z 0 k * Z t 0 k then (1:ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun t ht => ?_
      simp [not_lt.mpr (none z hz t ht)]
    rw [h0] at last
    exact (not_lt.mpr (by positivity)) last
  obtain ⟨z,zu,t,tv,zt⟩ := pair
  have neq {i j : α} {r q : Finset α} (dis : Disjoint r q) (hi : i ∈ r) (hj : j ∈ q) :
      i ≠ j := fun e => Finset.disjoint_left.mp dis hi (e.symm ▸ hj)
  have y0 := sb yb
  have z0 := sc (su zu)
  have t0 := sd (sv tv)
  exact ⟨x,ha xa,y,hb y0,z,hc z0,t,hd t0,neq ab xa y0,neq ac xa z0,neq ad xa t0,
    neq bc y0 z0,neq bd y0 t0,neq cd z0 t0,(Finset.mem_filter.mp yb).2,zt,
    (Finset.mem_filter.mp (su zu)).2,(Finset.mem_filter.mp tv).2,
    (Finset.mem_filter.mp (sv tv)).2,(Finset.mem_filter.mp zu).2⟩
#print axioms greedyFour



def Matched (Z : Vectors α κ) (s : Finset α) :=
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, ∃ t ∈ s,
      x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
      (0 < ∑ k, Z x 0 k * Z y 0 k) ∧ (0 < ∑ k, Z z 0 k * Z t 0 k) ∧
      (0 < ∑ k, Z x 1 k * Z z 1 k) ∧ (0 < ∑ k, Z y 1 k * Z t 1 k) ∧
      (0 < ∑ k, Z x 2 k * Z t 2 k) ∧ (0 < ∑ k, Z y 2 k * Z z 2 k)

theorem lemmaFour (Z : Vectors α κ) (all : Finset α) (H D : ℝ)
    (hD : 0 < D) (d1 : D ≤ 1)
    (diag : ∀ i ∈ all, ∀ j, (∑ k, (Z i j k)^2) = H)
    (off : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → ∀ j, (∑ k, Z i j k*Z y j k) ≤ 1)
    (base : ∀ s ⊆ all, s.Nonempty → ∀ j, D ≤ ∑ k, (avg Z s j k)^2)
    (nonempty : all.Nonempty)
    (absent : ¬ Matched Z all) :
    (all.card:ℝ) < H * exp (512 / D * log (256 * exp 1 / D^2)) := by
  classical
  obtain ⟨i,hi⟩ := nonempty
  have dh : D ≤ H := by
    have bound := base {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i) 0
    simpa [avg,diag i hi 0] using bound
  by_contra! large
  obtain ⟨η,hd,he,adm,big,param,bound⟩ := lemmaFourParams hD d1 dh large
  obtain ⟨s,sub,size,dense⟩ := denseColorPools Z all H D (D^2/256) η
    (hD.trans_le dh) hD hd he adm big param diag off base
  obtain ⟨x,xs,y,ys,z,zs,t,ts,w⟩ := greedyFour (Z:=Z) hD d1 (bound.trans size) dense
  exact absent ⟨x,sub xs,y,sub ys,z,sub zs,t,sub ts,w⟩

#print axioms lemmaFour
end KleinSwap
