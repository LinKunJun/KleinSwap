import KleinDirected
namespace KleinSwap
open Finset Real
variable {α κ : Type} [Fintype κ] [DecidableEq α] [DecidableEq κ]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ} {L : Finset α}

-- The maximizer of mass minus a square-root penalty replaces sorting.
theorem extract (l : Finset α) (f : α → ℝ) (n c : ℝ)
    (np : 0 < n) (cp : 0 < c) (pl : 0 < (l.card:ℝ))
    (large : c*n*√(l.card:ℝ) ≤ ∑ i ∈ l, f i)
    (bound : ∀ s ⊆ l, (∑ i ∈ s, f i) ≤ 3*n*√(s.card:ℝ)) :
    ∃ s ⊆ l, 0 < (s.card:ℝ) ∧ c^2*l.card ≤ 36*s.card ∧
      ∀ i ∈ s, c*n ≤ 4*√(s.card:ℝ)*f i := by
  let F := fun s : Finset α => (∑ i ∈ s, f i) - c*n*√(s.card:ℝ)/2
  obtain ⟨s,hs,best⟩ := exists_max_image l.powerset F ⟨l,mem_powerset.mpr (Subset.refl _)⟩
  have sub := mem_powerset.mp hs
  have b := best l (mem_powerset.mpr (Subset.refl _))
  unfold F at b
  have low : c*√(l.card:ℝ) ≤ 6*√(s.card:ℝ) := by
    apply le_of_mul_le_mul_left _ np
    linarith only [large,b,bound s sub,show 0 ≤ c*n*√(s.card:ℝ) by positivity]
  have sq := pow_le_pow_left₀ (by positivity) low 2
  rw [mul_pow,mul_pow,sq_sqrt pl.le,sq_sqrt (by positivity)] at sq
  have size : c^2*l.card ≤ 36*s.card := by linarith
  have ps : 0 < (s.card:ℝ) := by linarith [show 0 < c^2*l.card by positivity]
  refine ⟨s,sub,ps,size,?_⟩
  intro i hi
  let t := s.erase i
  have ss : (t.card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
  have opt : F t ≤ F s := best _ (mem_powerset.mpr ((erase_subset i s).trans sub))
  have eq : (∑ j ∈ t, f j) + f i = ∑ j ∈ s, f j := sum_erase_add _ _ hi
  unfold F at opt
  have diff : c*n*(√(s.card:ℝ) - √(t.card:ℝ)) ≤ 2*f i := by linarith
  have prod : 1 ≤ 2*√(s.card:ℝ)*(√(s.card:ℝ) - √(t.card:ℝ)) := by
    linarith only [ss,sq_sqrt ps.le,sq_sqrt (show 0 ≤ (t.card:ℝ) by positivity),
      sq_nonneg (√(s.card:ℝ) - √(t.card:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left prod (mul_pos cp np).le,
    mul_le_mul_of_nonneg_left diff (sqrt_nonneg (s.card:ℝ))]

theorem subClaims (P : Claims G w L.toList) (s : Finset α) (sub : s ⊆ L)
    (small : (L.card:ℝ) ≤ (Fintype.card κ:ℝ)^2) :
    (∑ i ∈ s, ((tails P.owns i).card:ℝ)) ≤
      3*(Fintype.card κ:ℝ)*√(s.card:ℝ) := by
  let r : Finset κ := univ
  have cap := (show (s.card:ℝ) ≤ L.card by exact_mod_cast card_le_card sub).trans small
  have incl (i) (hi : i ∈ s.toList) := mem_toList.mpr (sub (mem_toList.mp hi))
  let Q : Claims G w s.toList := ⟨P.src,P.dst,P.path,fun i hi => P.unique i (incl i hi),
    P.owns,P.nextV,fun i hi => P.occurs i (incl i hi),
    fun i hi j hj => P.separate i (incl i hi) j (incl j hj)⟩
  have estimate := directedBound r.toList s.nodup_toList r.nodup_toList Q
  have deg (i : α) : degree r.toList Q.owns i = ((tails P.owns i).card:ℤ) := by
    unfold degree
    rw [finiteTotal]
    simp [r,bit,tails,Finset.sum_boole,Q]
  rw [finiteTotal] at estimate
  simp only [deg,Finset.length_toList,r,Finset.card_univ] at estimate
  let n := (Fintype.card κ : ℝ)
  let p := (s.card:ℝ)
  let m := ∑ i ∈ s, ((tails P.owns i).card:ℝ)
  have realEst : (max (m-p) 0)^2 ≤ p*(n*(n-1)*2) := by
    unfold m n p
    exact_mod_cast estimate
  have pn : 0 ≤ n := by unfold n; positivity
  have pp : 0 ≤ p := by unfold p; positivity
  have z : max (m-p) 0 ≤ 2*(n*√p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt pp]
    linarith only [realEst,mul_nonneg pp pn,mul_nonneg pp (sq_nonneg n)]
  have b : p ≤ n*√p := by
    have h : √p ≤ n := sqrt_le_iff.mpr ⟨pn,cap⟩
    exact (mul_self_sqrt pp).symm.le.trans (mul_le_mul_of_nonneg_right h (sqrt_nonneg p))
  change m ≤ 3*n*√p
  linarith only [z,b,le_max_left (m-p) (0:ℝ)]
#print axioms extract
#print axioms subClaims
end KleinSwap

namespace KleinSwap
open Finset Real
variable {α κ : Type} [Fintype κ] [DecidableEq α] [DecidableEq κ]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ} {L : Finset α}

theorem windowsOrSmall (P : Claims G w L.toList) (n c C : ℝ)
    (np : 0 < n) (ne : n = Fintype.card κ) (cp : 0 < c)
    (pl : 0 < (L.card:ℝ)) (limit : (L.card:ℝ) ≤ C*n)
    (cap : (L.card:ℝ) ≤ n^2)
    (large : c*n*√(L.card:ℝ) ≤ ∑ i ∈ L, ((tails P.owns i).card:ℝ)) :
    c*√(L.card:ℝ) ≤ 24*C ∨
    ∃ (s : Finset α) (h : ℕ), s ⊆ L ∧ s.Nonempty ∧ c^2*L.card ≤ 36*s.card ∧
      (∀ i ∈ s, 3*h ≤ (tails P.owns i).card) ∧
      c^2 / 576 ≤ (s.card:ℝ)*h^2 / n^2 := by
  subst n
  obtain ⟨s,sub,sp,size,lo⟩ := extract _ _ _ _ np cp pl large (subClaims P · · cap)
  let n := (Fintype.card κ:ℝ)
  let r := √(s.card:ℝ)
  have rp : 0 < r := sqrt_pos_of_pos sp
  have eq : r^2 = (s.card:ℝ) := sq_sqrt sp.le
  let z := c*n/(12*r)
  have zn : 0 ≤ z := by unfold z n; positivity
  have lin : z * (12*r) = c*n := div_mul_cancel₀ _ (by positivity)
  by_cases low : z < 2
  · left
    have small : c*n < 24*r := by linarith only [lin,mul_lt_mul_of_pos_right low rp]
    have le : r ≤ √(L.card:ℝ) := sqrt_le_sqrt (by exact_mod_cast card_le_card sub)
    apply le_of_mul_le_mul_right _ np
    have b : c*n ≤ 24 * √(L.card:ℝ) := by linarith
    have t := mul_le_mul_of_nonneg_right b (sqrt_nonneg (L.card:ℝ))
    unfold n at t
    linarith only [t,limit,sq_sqrt pl.le]
  · right
    let h := ⌊z⌋₊
    have ub : (h:ℝ) ≤ z := Nat.floor_le zn
    have lb : z < (h:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨s,h,sub,card_pos.mp (by exact_mod_cast sp),size,?_,?_⟩
    · intro i hi
      have m := lo i hi
      change c*n ≤ 4*r*((tails P.owns i).card:ℝ) at m
      have e : (3:ℝ)*h ≤ (tails P.owns i).card := by
        apply le_of_mul_le_mul_left _ rp
        linarith only [m,lin,mul_le_mul_of_nonneg_right ub rp.le]
      exact_mod_cast e
    · have t : c*n ≤ 24*r*h := by
        linarith only [lin,mul_le_mul_of_nonneg_right (show z ≤ 2*h by linarith) rp.le]
      have sq := pow_le_pow_left₀ (by unfold n; positivity) t 2
      rw [mul_pow,mul_pow,mul_pow,eq] at sq
      apply (le_div_iff₀ (pow_pos np 2)).mpr
      unfold n at sq
      linarith only [sq]
#print axioms windowsOrSmall
end KleinSwap
