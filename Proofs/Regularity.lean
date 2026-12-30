import RegDefs

open Finset
namespace KleinSwap.Regularity
variable {α : Type} [DecidableEq α]

def Covered (s : Finset α) (q : α → Finset α) (b : α → Bool) (k : ℕ) : Prop :=
  ∀ x ∈ s, x ∈ q x ∧ q x ⊆ s ∧ (q x).card = k ∧
    ∀ y ∈ q x, q y = q x ∧ b y = b x

theorem extend (s a : Finset α) (k L : ℕ) (pk : 0 < k)
    (size : s.card = k * L) :
    ∃ q b, Covered s q b k ∧
      (s.filter fun x => b x ≠ decide (x ∈ a)).card ≤ k := by
  classical
  induction L generalizing s with
  | zero =>
    have e : s = ∅ := card_eq_zero.mp (by simpa using size)
    exact ⟨fun _ => ∅,fun _ => false,by simp [Covered,e],by simp [e]⟩
  | succ L ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨t,sub,ts,c,pick⟩ : ∃ t ⊆ s, t.card = k ∧
        ∃ c : Bool, (∀ x ∈ t, c = decide (x ∈ a)) ∨ (s.filter fun x => x ∈ a).card < k := by
      by_cases e : k ≤ (s.filter fun x => x ∈ a).card
      · obtain ⟨t,h,eq⟩ := exists_subset_card_eq e
        exact ⟨t,h.trans (filter_subset _ _),eq,true,.inl (by
          intro x hx; simp [(mem_filter.mp (h hx)).2])⟩
      · obtain ⟨t,h,eq⟩ := exists_subset_card_eq (show k ≤ s.card by omega)
        exact ⟨t,h,eq,false,.inr (by omega)⟩
    have rest : (s \ t).card = k*L := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨q,b,hq,hb⟩ := ih (s \ t) rest
    let f := fun x => if x ∈ t then t else q x
    let g := fun x => if x ∈ t then c else b x
    have cv : Covered s f g k := by
      intro x hx
      by_cases ht : x ∈ t
      · simp only [f,g,ht,↓reduceIte]
        exact ⟨trivial,sub,ts,fun y hy => by simp [hy]⟩
      · obtain ⟨m,d,n,e⟩ := hq x (mem_sdiff.mpr ⟨hx,ht⟩)
        simp only [f,g,ht,↓reduceIte]
        exact ⟨m,d.trans sdiff_subset,n,fun y hy => by
          simp [(mem_sdiff.mp (d hy)).2,(e y hy).1,(e y hy).2]⟩
    rcases pick with pick|small
    · refine ⟨f,g,cv,le_trans (card_le_card ?_) hb⟩
      intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      have hn : x ∉ t := fun h => e (by simp [g,h,pick x h])
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,hn⟩,by simpa [g,hn] using e⟩
    · refine ⟨f,fun _ => false,?_,?_⟩
      · intro x hx
        obtain ⟨m,d,n,e⟩ := cv x hx
        exact ⟨m,d,n,fun y hy => ⟨(e y hy).1,rfl⟩⟩
      · simpa using small.le

variable [Fintype α]
theorem refineOne (P : α → Finset α) (a : Finset α) (k L : ℕ) (pk : 0 < k)
    (eq : Equi P (k * L)) :
    ∃ Q b, Equi Q k ∧ Refines Q P ∧ Stable Q b ∧
      (univ.filter fun x => b x ≠ decide (x ∈ a)).card * L ≤ Fintype.card α := by
  classical
  have ex (s) (hs : s ∈ blocks P) :
      ∃ q b, Covered s q b k ∧
        (s.filter fun x => b x ≠ decide (x ∈ a)).card ≤ k := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    exact extend _ a k L pk (eq x).2.1
  choose q b good using ex
  have h (x) : P x ∈ blocks P := mem_image_of_mem P (mem_univ x)
  let Q := fun x => q (P x) (h x) x
  let B := fun x => b (P x) (h x) x
  have local' (x : α) : x ∈ Q x ∧ Q x ⊆ P x ∧ (Q x).card = k ∧
      ∀ y ∈ Q x, Q y = Q x ∧ B y = B x := by
    obtain ⟨m,d,n,c⟩ := (good (P x) (h x)).1 x (eq x).1
    refine ⟨m,d,n,?_⟩
    intro y hy
    have e := (eq x).2.2 y (d hy)
    unfold Q B at *
    simp only [e]
    exact c y hy
  refine ⟨Q,B,fun x => ⟨(local' x).1,(local' x).2.2.1,fun y hy =>
    ((local' x).2.2.2 y hy).1⟩,fun x => (local' x).2.1,
    fun x y hy => ((local' x).2.2.2 y hy).2.symm,?_⟩
  let bad := univ.filter fun x => B x ≠ decide (x ∈ a)
  have e (s) (hs : s ∈ blocks P) : (bad.filter fun x => P x = s).card ≤ k := by
    refine (card_le_card ?_).trans (good s hs).2
    intro x hx
    obtain ⟨badx,pe⟩ := mem_filter.mp hx
    subst s
    exact mem_filter.mpr ⟨(eq x).1,(mem_filter.mp badx).2⟩
  have hsum := card_eq_sum_card_fiberwise (show Set.MapsTo P ↑bad ↑(blocks P)
    from fun x _ => h x)
  change bad.card * L ≤ _
  rw [hsum,←cardBlocks eq,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right L ((sum_le_sum e).trans (by simp))


noncomputable def mask (a b : Finset α) (x y : α) : ℝ :=
  if x ∈ a ∧ y ∈ b then 1 else 0
noncomputable def diff (P : α → Finset α) (w : α → α → ℝ) :=
  fun x y => w x y - proj P w x y
noncomputable def dot (w f : α → α → ℝ) := ∑ x, ∑ y, w x y * f x y
def CutOk (P : α → Finset α) (w : α → α → ℝ) (η : ℝ) :=
  ∀ a b : Finset α, |dot (diff P w) (mask a b)| ≤ η*(Fintype.card α:ℝ)^2

theorem projBounds (P : α → Finset α) (w : α → α → ℝ)
    (h : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) (x y : α) :
    |diff P w x y| ≤ 1 := by
  have a : 0 ≤ proj P w x y := div_nonneg
    (sum_nonneg fun i _ => sum_nonneg fun j _ => (h i j).1) (by positivity)
  have b : proj P w x y ≤ 1 := by
    unfold proj
    have hi := sum_le_sum (s:=P x) (fun i _ =>
      sum_le_sum (s:=P y) (fun j _ => (h i j).2))
    simp only [sum_const,nsmul_eq_mul,mul_one] at hi
    by_cases e : (P x).card * ((P y).card:ℝ) = 0
    · simp [e]
    · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm e))).mpr
      simpa using hi
  unfold diff
  exact abs_le.mpr ⟨by linarith [(h x y).1],by linarith [(h x y).2]⟩

theorem dotDiff (f g h : α → α → ℝ) :
    dot f g - dot f h = dot f (fun i j => g i j - h i j) := by
  simp only [dot,mul_sub,sum_sub_distrib]

theorem maskError (w : α → α → ℝ) (h : ∀ i j, |w i j| ≤ 1)
    (a b : Finset α) (f g : α → Bool) (L : ℕ)
    (ha : (univ.filter fun x => f x ≠ decide (x ∈ a)).card * L ≤ Fintype.card α)
    (hb : (univ.filter fun y => g y ≠ decide (y ∈ b)).card * L ≤ Fintype.card α)
    (η : ℝ) (pl : 0 < L) (hl : 4 ≤ η*L) :
    |dot w (mask a b) - dot w (mask (univ.filter fun i => f i = true) (univ.filter fun i => g i = true))| ≤
      η/2 * (Fintype.card α:ℝ)^2 := by
  let A := univ.filter fun x => f x ≠ decide (x ∈ a)
  let B := univ.filter fun y => g y ≠ decide (y ∈ b)
  let N := (Fintype.card α:ℝ)
  have cell (x y : α) :
      |w x y * (mask a b x y - mask (univ.filter fun i => f i = true) (univ.filter fun i => g i = true) x y)| ≤
      (if x ∈ A then (1:ℝ) else 0) + (if y ∈ B then (1:ℝ) else 0) := by
    have z := h x y
    by_cases ax : x ∈ a <;> by_cases by' : y ∈ b <;> cases fx : f x <;> cases gy : g y <;>
      simp [mask,A,B,ax,by',fx,gy] <;> linarith
  rw [dotDiff]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => cell x y)).trans ?_)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,←mul_sum,sum_boole,
    filter_mem_eq_inter,univ_inter]
  have a' : (A.card:ℝ)*L ≤ N := by unfold A N;exact_mod_cast ha
  have b' : (B.card:ℝ)*L ≤ N := by unfold B N;exact_mod_cast hb
  have n : 0 ≤ N := Nat.cast_nonneg _
  apply le_of_mul_le_mul_right _ (by exact_mod_cast pl : (0:ℝ) < L)
  change (N*A.card + N*B.card)*L ≤ (η/2*N^2)*L
  linarith only [mul_le_mul_of_nonneg_left a' n,mul_le_mul_of_nonneg_left b' n,
    mul_le_mul_of_nonneg_right hl (sq_nonneg N)]


theorem oneStep (P : α → Finset α) (k L : ℕ)
    (pk : 0 < k) (pl : 0 < L) (eq : Equi P (k*(L*L)))
    (w : α → α → ℝ) (h : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1)
    (η : ℝ) (hl : 4 ≤ η*L) (bad : ¬CutOk P w η) :
    ∃ Q, Equi Q k ∧ Refines Q P ∧ ∃ a b, Box Q (mask a b) ∧
      η/2*(Fintype.card α:ℝ)^2 < |dot (diff P w) (mask a b)| := by
  classical
  unfold CutOk at bad
  push Not at bad
  obtain ⟨a,b,large⟩ := bad
  rw [←Nat.mul_assoc] at eq
  obtain ⟨R,f,er,rf,sf,af⟩ := refineOne P a _ L (Nat.mul_pos pk pl) eq
  obtain ⟨Q,g,eg,rg,sg,bg⟩ := refineOne R b k L pk er
  have err := maskError _ (projBounds P w h) a b f g L af bg η pl hl
  let A := univ.filter fun i => f i = true
  let B := univ.filter fun i => g i = true
  refine ⟨Q,eg,fun i => (rg i).trans (rf i),A,B,?_,?_⟩
  · intro x y u v hu hv
    simp [mask,A,B,sf x u (rg x hu),sg y v hv]
  · have t := abs_sub_abs_le_abs_sub (dot (diff P w) (mask a b)) (dot (diff P w) (mask A B))
    change |dot (diff P w) (mask a b) - dot (diff P w) (mask A B)| ≤ _ at err
    linarith

theorem tangent (w : α → α → ℝ) (a b : Finset α) (t : ℝ) :
    2*t*dot w (mask a b) ≤ normSq w + t^2*(Fintype.card α:ℝ)^2 := by
  have h (i j : α) : 2*t*(w i j * mask a b i j) ≤ (w i j)^2 + t^2 := by
    unfold mask
    split
    · linarith [sq_nonneg (w i j-t)]
    · linarith [sq_nonneg (w i j),sq_nonneg t]
  have bound := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,←mul_sum] at bound
  unfold dot normSq
  linarith only [bound]

theorem energySignal (w : α → α → ℝ) (a b : Finset α)
    (η : ℝ) (hp : 0 < η) (large : η/2*(Fintype.card α:ℝ)^2 < |dot w (mask a b)|) :
    η^2/4*(Fintype.card α:ℝ)^2 < normSq w := by
  rcases lt_abs.mp large with h|h
  · linarith only [tangent w a b (η/2),mul_lt_mul_of_pos_left h hp]
  · linarith only [tangent w a b (-η/2),mul_lt_mul_of_pos_left h hp]

theorem neNorm (w : α → α → ℝ) : 0 ≤ normSq w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem neRef {Q P R : α → Finset α} (h : Refines Q P) (g : Refines P R) : Refines Q R :=
  fun i => (h i).trans (g i)

end KleinSwap.Regularity
