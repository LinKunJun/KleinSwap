import KleinWindows
namespace KleinSwap
open Real Finset
variable {α κ : Type} [Fintype κ]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ} {L : Finset α}

theorem orderIncBound [DecidableEq κ] (E : α → κ → Bool) (l : Finset α)
    (B : ℕ) (pair : ∀ i ∈ l, ∀ y ∈ l, i ≠ y → (tails E i ∩ tails E y).card ≤ B) :
    (∑ i ∈ l, ((tails E i).card:ℝ)) ≤ (Fintype.card κ : ℝ) + l.card * √((Fintype.card κ:ℝ)*B) := by
  let r : Finset κ := Finset.univ
  have h (i : α) (hi : i ∈ l.toList) (y : α) (hy : y ∈ l.toList) (ne : i ≠ y) :
      common r.toList (fun v a => E a v) i y ≤ B := by
    have eq : common r.toList (fun v a => E a v) i y =
        ((tails E i ∩ tails E y).card:ℤ) := by
      unfold common
      rw [finiteTotal]
      have f (v : κ) : bit (E i v)*bit (E y v) =
          (if v ∈ tails E i ∩ tails E y then (1:ℤ) else 0) := by
        cases h1 : E i v <;> cases h2 : E y v <;> simp [tails,h1,h2,bit]
      simp only [f,Finset.sum_boole]
      congr 2
      ext; simp [r]
    rw [eq]
    exact_mod_cast pair i (by simpa using hi) y (by simpa using hy) ne
  have est := branching _ _ (incidence r.toList l.toList (fun v a => E a v) l.nodup_toList _ h)
  unfold degree at est
  have deg (i : α) : degree r.toList E i = ((tails E i).card:ℤ) := by
    unfold degree
    rw [finiteTotal]
    simp [r,bit,tails,Finset.sum_boole]
  have eq : (r.toList.map (fun v => total l.toList (fun i => bit (E i v)))).sum =
      ∑ i ∈ l, ((tails E i).card:ℤ) := by
    change total r.toList _ = _
    rw [interchange r.toList l.toList (fun v i => bit (E i v)),finiteTotal]
    exact sum_congr rfl fun i _ => deg i
  rw [eq] at est
  simp only [List.length_map,Finset.length_toList,r,Finset.card_univ] at est
  let n := (Fintype.card κ : ℝ)
  let s := (l.card:ℝ)
  let m := ∑ i ∈ l, ((tails E i).card:ℝ)
  have realEst : (max (m-n) 0)^2 ≤ n*(s*(s-1)*B) := by
    unfold m n s
    exact_mod_cast est
  have pn : 0 ≤ n := by unfold n; positivity
  have ps : 0 ≤ s := by unfold s; positivity
  have z : max (m-n) 0 ≤ s*√(n*B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [realEst,show 0 ≤ n*s*B by positivity]
  change m ≤ n + s * √(n*B)
  linarith only [z,le_max_left (m-n) (0:ℝ)]


variable [DecidableEq κ] [DecidableEq α]
def hits (P : Claims G w L.toList) (v : κ) := L.filter (fun i => P.owns i v)
theorem twoHits (P : Claims G w L.toList) (x y : κ) (ne : x ≠ y) :
    (hits P x ∩ hits P y).card ≤ 2 := by
  have h := commonCap L.nodup_toList P x y ne
  unfold common at h
  rw [finiteTotal] at h
  have f (i : α) : bit (P.owns i x)*bit (P.owns i y) =
      (if P.owns i x ∧ P.owns i y then (1:ℤ) else 0) := by
    cases h1 : P.owns i x <;> cases h2 : P.owns i y <;> simp [h1,h2,bit]
  have e : hits P x ∩ hits P y = L.filter (fun i => P.owns i x ∧ P.owns i y) := by
    ext; simp [hits]; tauto
  simp only [f,Finset.sum_boole] at h
  rw [e]
  exact_mod_cast h

noncomputable def trim (P : Claims G w L.toList) (T : ℝ) : Claims G w L.toList where
  src := P.src
  dst := P.dst
  path := P.path
  unique := P.unique
  nextV := P.nextV
  owns i v := P.owns i v && decide (T+2 ≤ ((hits P v).card:ℝ))
  occurs i hi v h := P.occurs i hi v (Bool.and_eq_true _ _ |>.mp h).1
  separate i hi j hj v x y := P.separate i hi j hj v
    (Bool.and_eq_true _ _ |>.mp x).1 (Bool.and_eq_true _ _ |>.mp y).1

theorem trimCap (P : Claims G w L.toList) (T : ℝ) (tp : 0 < T)
    (B : ℕ) (budget : (L.card:ℝ) ≤ B*T) (i : α) (hi : i ∈ L) (j : α)
    (hj : j ∈ L) (ne : i ≠ j) :
    (tails (trim P T).owns i ∩ tails (trim P T).owns j).card ≤ B := by
  classical
  let s := tails (trim P T).owns i ∩ tails (trim P T).owns j
  let g := fun x => hits P x \ {i,j}
  have mem (x : κ) (hx : x ∈ s) : i ∈ hits P x ∧ j ∈ hits P x ∧ T ≤ ((g x).card:ℝ) := by
    simp [s,tails,trim] at hx
    refine ⟨mem_filter.mpr ⟨hi,hx.1.1⟩,mem_filter.mpr ⟨hj,hx.2.1⟩,?_⟩
    have z : (hits P x).card ≤ (g x).card + 2 :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_le_two _)
    have z' : ((hits P x).card:ℝ) ≤ ((g x).card:ℝ) + 2 := by exact_mod_cast z
    linarith only [z',hx.1.2]
  have dis : (↑s : Set κ).PairwiseDisjoint g := by
    intro x hx y hy xy
    apply Finset.disjoint_left.mpr
    intro k kx ky
    have a := mem x hx
    have b := mem y hy
    obtain ⟨kx',kn⟩ := mem_sdiff.mp kx
    have sub : ({k,i,j} : Finset α) ⊆ hits P x ∩ hits P y := by
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact mem_inter.mpr ⟨kx',(mem_sdiff.mp ky).1⟩
      · exact mem_inter.mpr ⟨a.1,b.1⟩
      · exact mem_inter.mpr ⟨a.2.1,b.2.1⟩
    have c := (card_le_card sub).trans (twoHits P x y xy)
    simp [kn,ne] at c
  have sub : s.biUnion g ⊆ L := by
    intro k hk
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp (mem_sdiff.mp h).1).1
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  have realLe : (∑ x ∈ s, ((g x).card:ℝ)) ≤ (L.card:ℝ) := by exact_mod_cast le
  have h := (sum_le_sum (fun x hx => (mem x hx).2.2)).trans (realLe.trans budget)
  rw [sum_const,nsmul_eq_mul] at h
  exact_mod_cast le_of_mul_le_mul_right h tp

theorem trimLoss (P : Claims G w L.toList) (T : ℝ) (tp : 0 < T) :
    (∑ i ∈ L, ((tails P.owns i).card:ℝ)) ≤
    (∑ i ∈ L, ((tails (trim P T).owns i).card:ℝ)) + Fintype.card κ * (T+2) := by
  have deg (Q : Claims G w L.toList) :
      (∑ i ∈ L, ((tails Q.owns i).card:ℝ)) = ∑ v, ((hits Q v).card:ℝ) := by
    simp only [hits,tails,← Finset.sum_boole]
    rw [Finset.sum_comm]
  rw [deg,deg,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases h : T+2 ≤ ((hits P v).card:ℝ)
  · have e : hits (trim P T) v = hits P v := by ext; simp [hits,trim,h]; exact fun _ => by simp_all [hits]
    rw [e]; linarith
  · linarith [show (0:ℝ) ≤ (hits (trim P T) v).card by positivity]


theorem trimmedBound (P : Claims G w L.toList)
    (pos : ∀ x y, G x y → 0 < w (x,y)) (h B : ℕ) (T R : ℝ)
    (np : 0 < (Fintype.card κ : ℝ)) (bp : 0 < (B:ℝ)) (tp : 0 < T)
    (budget : (L.card:ℝ) ≤ B*T)
    (huge : exp (exp 16) ≤ R)
    (low : 4096*(log (log R)/log R) ≤ min 1 ((h:ℝ)^2 / ((Fintype.card κ:ℝ)*B)))
    (large : (Fintype.card κ:ℝ)*R ≤ (B:ℝ)*(L.card:ℝ)^2) :
    (∑ i ∈ L, ((tails P.owns i).card:ℝ)) ≤
      (Fintype.card κ:ℝ)*(T+3) + 4 * L.card * h := by
  let Q := trim P T
  let long := L.filter fun i => 3*h ≤ (tails Q.owns i).card
  have sub : long ⊆ L := Finset.filter_subset _ _
  have incl (i : α) (hi : i ∈ long) : i ∈ L.toList := Finset.mem_toList.mpr (sub hi)
  have cap (i : α) (hi : i ∈ long) (j : α) (hj : j ∈ long) (ne : i ≠ j) :
      (tails Q.owns i ∩ tails Q.owns j).card ≤ B :=
    trimCap P T tp B budget i (sub hi) j (sub hj) ne
  have upper := claimedWindowCount Q (windows Q h) long incl
    (fun i hi x hx => (Finset.mem_filter.mp (winTails Q h (incl i hi) 0 hx)).2)
    (winOrder Q h long incl) h B R np bp huge low
    (fun i hi => winSize Q h (incl i hi) pos (Finset.mem_filter.mp hi).2)
    (by
      intro i hi j hj ne k
      have g := (card_le_card (inter_subset_inter (winTails Q h (incl i hi) k)
        (winTails Q h (incl j hj) k))).trans (cap i hi j hj ne)
      exact_mod_cast g)
  have longEst := orderIncBound Q.owns long B cap
  have shortEst : (∑ i ∈ L \ long, ((tails Q.owns i).card:ℝ)) ≤
      (L.card:ℝ) * (3*h) := by
    have e : (∑ i ∈ L \ long, ((tails Q.owns i).card:ℝ)) ≤
        ∑ _i ∈ L \ long, (3:ℝ)*h := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      have lt : (tails Q.owns i).card < 3*h :=
        lt_of_not_ge (fun he => hb (mem_filter.mpr ⟨ha,he⟩))
      exact_mod_cast lt.le
    rw [sum_const,nsmul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card (show L \ long ⊆ L from sdiff_subset)) (by positivity))
  have rp := (exp_pos _).trans_le huge
  have root : √R * √((Fintype.card κ:ℝ)*B) ≤ (L.card:ℝ)*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt rp.le,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right large bp.le]
  have bound := mul_le_mul_of_nonneg_right upper (Real.sqrt_nonneg ((Fintype.card κ:ℝ)*B))
  rw [mul_assoc] at bound
  have t := bound.trans (mul_le_mul_of_nonneg_left root (by positivity))
  rw [show (h:ℝ)/B * ((L.card:ℝ)*B) = (L.card:ℝ)*h by field_simp] at t
  have loss := trimLoss P T tp
  change _ ≤ (∑ i ∈ L, ((tails Q.owns i).card:ℝ)) + _ at loss
  rw [← sum_sdiff sub (f := fun i => ((tails Q.owns i).card:ℝ))] at loss
  linarith only [loss,t,longEst,shortEst]

#print axioms trimmedBound
end KleinSwap
