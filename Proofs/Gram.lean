import KleinDirected
import ClassicalInputs

namespace KleinSwap.Gram
open Finset ClassicalInputs
variable {A κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ]

noncomputable def ind (s : Finset κ) (x : κ) : ℝ := if x ∈ s then 1 else 0

theorem totalInd (s : Finset κ) : (∑ x, ind s x) = (s.card:ℝ) := by
  simp [ind]

theorem commonInd (s t : Finset κ) : (∑ x, ind s x * ind t x) = ((s ∩ t).card:ℝ) := by
  rw [←totalInd]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ s <;> simp [ind,h]

theorem quadratic (W : A → Finset κ) (f : A → ℝ) :
    (∑ i, ∑ k, f i * f k * ((W i ∩ W k).card:ℝ)) =
      ∑ x, (∑ i, f i * ind (W i) x)^2 := by
  simp_rw [← commonInd, mul_sum]
  rw [sum_comm]
  have h (k : A) :
      (∑ i, ∑ x, f i * f k * (ind (W i) x * ind (W k) x)) =
      (∑ x, ∑ i, f i * f k * (ind (W i) x * ind (W k) x)) := sum_comm
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [pow_two]
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem massSum (W : A → Finset κ) (f : A → ℝ) (h : ℕ)
    (size : ∀ i, (W i).card = h) :
    (∑ x, ∑ i, f i * ind (W i) x) = (∑ i, f i) * h := by
  rw [sum_comm]
  simp_rw [← mul_sum, totalInd, size]
  rw [sum_mul]

theorem gramPSD (W : A → Finset κ) (h : ℕ) (size : ∀ i, (W i).card = h)
    (n : ℝ) (nc : (Fintype.card κ : ℝ) = n) (np : 0 < n)
    (s ρ : ℝ) (sp : 0 ≤ s) (rb : ρ ≤ s*h^2/n^2) :
    PSD (fun i k => s/n * ((W i ∩ W k).card:ℝ) - ρ) := by
  constructor
  · intro i k
    dsimp only; rw [inter_comm]
  intro f
  let X := fun x => ∑ i, f i * ind (W i) x
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset κ) (fun _ => (1:ℝ)) X
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,nc] at cs
  have ms : ∑ x, X x = (∑ i, f i) * h := massSum W f h size
  rw [ms,mul_pow] at cs
  have bo : ρ * (∑ i, f i)^2 ≤ s/n * ∑ x, X x^2 := by
    apply (mul_le_mul_of_nonneg_right rb (sq_nonneg _)).trans
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos np)
    calc
      _ = s * ((∑ i, f i)^2 * h^2) := by field_simp
      _ ≤ s * (n * ∑ x, X x^2) := mul_le_mul_of_nonneg_left cs sp
      _ = _ := by field_simp
  have eq : (∑ i, ∑ k, f i * f k * (s/n * ((W i ∩ W k).card:ℝ) - ρ)) =
      (s/n) * (∑ i, ∑ k, f i * f k * ((W i ∩ W k).card:ℝ)) - ρ * (∑ i, f i)^2 := by
    rw [pow_two,sum_mul]
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => sum_congr rfl fun k _ => by ring)
  rw [eq,quadratic]
  exact sub_nonneg.mpr bo
end KleinSwap.Gram

namespace KleinSwap.Gram
open Finset ClassicalInputs
variable {A κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ]

theorem factorial (s : Finset κ) :
    (s.card : ℝ) * (s.card - 1 : ℝ) =
    ∑ x, ∑ y, if x = y then 0 else ind s x * ind s y := by
  have h (x y : κ) : (if x = y then 0 else ind s x * ind s y) =
      ind s x * ind s y - (if x = y then ind s x else 0) := by
    by_cases e : x = y
    · subst y; by_cases a : x ∈ s <;> simp [ind,a]
    · simp [e]
  simp only [h,sum_sub_distrib,←mul_sum,totalInd,sum_ite_eq,mem_univ,↓reduceIte]
  rw [←sum_mul,totalInd]; ring

omit [DecidableEq κ] in
theorem swapFour (f : A → A → κ → κ → ℝ) :
    (∑ i, ∑ k, ∑ x, ∑ y, f i k x y) = ∑ x, ∑ y, ∑ i, ∑ k, f i k x y := by
  have e (i : A) : (∑ k, ∑ x, ∑ y, f i k x y) = ∑ x, ∑ k, ∑ y, f i k x y := sum_comm
  have g (i : A) (x : κ) : (∑ k, ∑ y, f i k x y) = ∑ y, ∑ k, f i k x y := sum_comm
  simp_rw [e,g]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem momentCount (W : A → Finset κ)
    (small : ∀ x y, x ≠ y → (univ.filter (fun i => x ∈ W i ∧ y ∈ W i)).card ≤ 2) :
    (∑ i, ∑ k, ((W i ∩ W k).card:ℝ)*(((W i ∩ W k).card:ℝ)-1)) ≤
      4*(Fintype.card κ:ℝ)^2 := by
  simp_rw [factorial]
  rw [swapFour]
  have top : (4:ℝ)*(Fintype.card κ:ℝ)^2 = ∑ _x : κ, ∑ _y : κ, (4:ℝ) := by
    simp [nsmul_eq_mul]; ring
  rw [top]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases e : x = y
  · simp [e]
  simp only [e,↓reduceIte]
  let v := fun i => if x ∈ W i ∧ y ∈ W i then (1:ℝ) else 0
  have h (i k : A) : ind (W i ∩ W k) x * ind (W i ∩ W k) y = v i * v k := by
    by_cases a : x ∈ W i <;> by_cases b : y ∈ W i <;> by_cases c : x ∈ W k <;>
      by_cases d : y ∈ W k <;> simp [v,ind,a,b,c,d]
  simp only [h,←mul_sum]
  rw [←sum_mul,←pow_two]
  have a : ∑ i, v i ≤ 2 := by
    unfold v
    rw [Finset.sum_boole]
    exact_mod_cast small x y e
  have nn : 0 ≤ ∑ i, v i := by
    apply sum_nonneg; intro i _
    unfold v; split <;> norm_num
  nlinarith

theorem momentSquares (W : A → Finset κ)
    (small : ∀ x y, x ≠ y → (univ.filter (fun i => x ∈ W i ∧ y ∈ W i)).card ≤ 2) :
    (∑ i, ∑ k, ((W i ∩ W k).card:ℝ)^2) ≤
      8*(Fintype.card κ:ℝ)^2 + (Fintype.card A:ℝ)^2 := by
  have h (i k : A) : ((W i ∩ W k).card:ℝ)^2 ≤
      2 * (((W i ∩ W k).card:ℝ)*(((W i ∩ W k).card:ℝ)-1)) + 1 := by
    linarith only [sq_nonneg (((W i ∩ W k).card:ℝ)-1)]
  have g := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun k _ => h i k
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at g
  linarith only [g,momentCount W small]
end KleinSwap.Gram

namespace KleinSwap.Gram
open Finset ClassicalInputs
variable {α κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
variable {L : Finset α} {G : κ → κ → Prop} {w : Edge κ → ℝ}

noncomputable def gram (P : Claims G w L.toList) (S : Finset α) (h : ℕ)
    (j : Fin 3) (i k : ↥S) : ℝ :=
  (S.card:ℝ) / Fintype.card κ *
    ((windows P h i.val j ∩ windows P h k.val j).card:ℝ)

theorem windowCodegree (P : Claims G w L.toList) (S : Finset α) (incl : S ⊆ L)
    (h : ℕ) (j : Fin 3) (x y : κ) (ne : x ≠ y) :
    (univ.filter (fun i : ↥S => x ∈ windows P h i.val j ∧ y ∈ windows P h i.val j)).card ≤ 2 := by
  apply le_trans _ (twoHits P x y ne)
  apply Finset.card_le_card_of_injOn (fun i : ↥S => i.val)
  · intro i hi
    have mem := incl i.property
    have sub := winTails P h (mem_toList.mpr mem) j
    have ok := (mem_filter.mp hi).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem,(mem_filter.mp (sub ok.1)).2⟩,
      mem_filter.mpr ⟨mem,(mem_filter.mp (sub ok.2)).2⟩⟩
  · exact Subtype.val_injective.injOn

theorem gramBounds (P : Claims G w L.toList) (S : Finset α) (incl : S ⊆ L)
    (h : ℕ) (j : Fin 3) (pos : ∀ x y, G x y → 0 < w (x,y))
    (big : ∀ i ∈ S, 3*h ≤ (tails P.owns i).card)
    (np : 0 < (Fintype.card κ:ℝ)) (C₀ ρ : ℝ)
    (cap : (S.card:ℝ) ≤ C₀ * Fintype.card κ)
    (rb : ρ ≤ S.card * (h:ℝ)^2 / (Fintype.card κ:ℝ)^2) :
    (∀ i k, 0 ≤ gram P S h j i k) ∧
    PSD (fun i k => gram P S h j i k - ρ) ∧
    (∑ i, ∑ k, (gram P S h j i k)^2) ≤ (S.card:ℝ)^2 * (8 + C₀^2) := by
  let W := fun i : ↥S => windows P h i.val j
  have size : ∀ i, (W i).card = h :=
    fun i => winSize P h (mem_toList.mpr (incl i.property)) pos (big _ i.property) j
  refine ⟨fun i k => ?_,gramPSD W h size _ rfl np _ _ (by positivity) rb,?_⟩
  · unfold gram; positivity
  · have b := momentSquares W (windowCodegree P S incl h j)
    rw [Fintype.card_coe] at b
    have ub : (∑ i, ∑ k, ((W i ∩ W k).card:ℝ)^2) ≤
        (Fintype.card κ:ℝ)^2 * (8 + C₀^2) := by
      linarith only [b,pow_le_pow_left₀ (by positivity) cap 2]
    change (∑ i, ∑ k, ((S.card:ℝ) / Fintype.card κ * ((W i ∩ W k).card:ℝ))^2) ≤ _
    simp only [mul_pow,←mul_sum]
    apply (mul_le_mul_of_nonneg_left ub (sq_nonneg _)).trans
    rw [div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ np.ne')]

theorem noGramPattern (P : Claims G w L.toList) (S : Finset α) (incl : S ⊆ L) (h : ℕ) :
    ¬∃ x y z t : ↥S, x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
      0 < gram P S h 0 x y ∧ 0 < gram P S h 0 z t ∧
      0 < gram P S h 1 x z ∧ 0 < gram P S h 1 y t ∧
      0 < gram P S h 2 x t ∧ 0 < gram P S h 2 y z := by
  have meet {j i k} (g : 0 < gram P S h j i k) :
      ∃ v, v ∈ windows P h i.val j ∧ v ∈ windows P h k.val j := by
    have pos : 0 < (windows P h i.val j ∩ windows P h k.val j).card := by
      by_contra! le
      simp [gram,Nat.eq_zero_of_le_zero le] at g
    obtain ⟨v,hv⟩ := card_pos.mp pos
    exact ⟨v,mem_inter.mp hv⟩
  have sub : ∀ i ∈ S, i ∈ L.toList := fun _ hi => mem_toList.mpr (incl hi)
  have avoid := noWindowPattern P (windows P h) S sub
    (fun i hi x hx => (mem_filter.mp (winTails P h (sub i hi) 0 hx)).2)
    (winOrder P h S sub)
  rintro ⟨x,y,z,t,a,b,c,d,e,f,g,l,m,n,o,p⟩
  exact avoid ⟨x.val,x.property,y.val,y.property,z.val,z.property,t.val,t.property,
    mt Subtype.ext a,mt Subtype.ext b,mt Subtype.ext c,mt Subtype.ext d,mt Subtype.ext e,
    mt Subtype.ext f,meet g,meet l,meet m,meet n,meet o,meet p⟩
#print axioms gramBounds
#print axioms noGramPattern
end KleinSwap.Gram
