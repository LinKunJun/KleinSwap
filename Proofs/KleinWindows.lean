import KleinMain
import Review
namespace KleinSwap
open Real
variable {α κ : Type} [Fintype κ]
theorem inversion {R D : ℝ} (huge : exp (exp 16) ≤ R)
    (low : 4096*(log (log R)/log R) ≤ D) :
    0 < D ∧ exp (512/D * log (256*exp 1 / D^2)) ≤ √R := by
  have pos := (exp_pos _).trans_le huge
  have l := log_le_log (exp_pos _) huge
  rw [log_exp] at l
  have pl := (exp_pos _).trans_le l
  have ll := log_le_log (exp_pos _) l
  rw [log_exp] at ll
  have pll : 0 < log (log R) := by linarith
  have dp : 0 < D := lt_of_lt_of_le (by positivity) low
  have hlog : 1 ≤ log ((2:ℝ)^2) := by
    have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    rw [log_pow]
    norm_num at h ⊢
    linarith
  have e : exp 1 ≤ 2^2 := (exp_le_exp.mpr hlog).trans_eq (exp_log (by norm_num))
  have mult : 4096 * log (log R) ≤ D * log R := by
    rw [← mul_div_assoc] at low
    exact (div_le_iff₀ pl).mp low
  have ratio : 256*exp 1 / D^2 ≤ (log R)^2 := by
    apply (div_le_iff₀ (by positivity : 0 < D^2)).mpr
    rw [← mul_pow]
    have g : 32 ≤ log R * D := by linarith
    nlinarith
  have lg := log_le_log (by positivity : 0 < 256*exp 1 / D^2) ratio
  rw [log_pow] at lg
  norm_num at lg
  have expo : 512/D * log (256*exp 1 / D^2) ≤ log R / 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ dp).mpr
    linarith only [lg,mult,pll]
  refine ⟨dp,?_⟩
  apply (le_log_iff_exp_le (sqrt_pos_of_pos pos)).mp
  rw [log_sqrt pos.le]
  exact expo

theorem windowCount (Z : Vectors α κ) (all : Finset α) (H D R : ℝ)
    (huge : exp (exp 16) ≤ R)
    (low : 4096*(log (log R)/log R) ≤ D)
    (hH : 0 ≤ H) (d1 : D ≤ 1)
    (diag : ∀ i ∈ all, ∀ j, (∑ k, (Z i j k)^2) = H)
    (off : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → ∀ j, (∑ k, Z i j k*Z y j k) ≤ 1)
    (base : ∀ s ⊆ all, s.Nonempty → ∀ j, D ≤ ∑ k, (avg Z s j k)^2)
    (absent : ¬ Matched Z all) : (all.card:ℝ) ≤ H * √R := by
  by_cases hs : all.Nonempty
  · obtain ⟨hd,upper⟩ := inversion huge low
    exact (lemmaFour Z all H D hd d1 diag off base hs absent).le.trans
      (mul_le_mul_of_nonneg_left upper hH)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty,Nat.cast_zero]
    positivity
#print axioms windowCount

noncomputable def code (W : α → Fin 3 → Finset κ) (B : ℝ) : Vectors α κ := by
  classical
  exact fun i j k => if k ∈ W i j then (√B)⁻¹ else 0

theorem codeDot [DecidableEq κ] (W : α → Fin 3 → Finset κ) (B : ℝ) (bp : 0 < B)
    (i y : α) (j : Fin 3) : (∑ k, code W B i j k * code W B y j k) =
    (((W i j ∩ W y j).card : ℝ) / B) := by
  have term (k : κ) : code W B i j k * code W B y j k =
      if k ∈ W i j ∩ W y j then B⁻¹ else 0 := by
    by_cases h : k ∈ W i j <;> by_cases g : k ∈ W y j <;>
      simp [code,h,g,← mul_inv,Real.mul_self_sqrt bp.le]
  simp only [term,← Finset.sum_filter]
  have eq : Finset.univ.filter (fun k => k ∈ W i j ∩ W y j) = W i j ∩ W y j := by ext; simp
  rw [eq, Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem codeBase (W : α → Fin 3 → Finset κ) (B : ℝ) (bp : 0 < B) (h : ℕ)
    (s : Finset α) (hs : s.Nonempty) (j : Fin 3)
    (size : ∀ i ∈ s, (W i j).card = h) (np : 0 < (Fintype.card κ:ℝ)) :
    (h:ℝ)^2 / ((Fintype.card κ:ℝ)*B) ≤ ∑ k, (avg (code W B) s j k)^2 := by
  classical
  let n := (Fintype.card κ:ℝ)
  let t := (h:ℝ) * (√B)⁻¹
  let v := avg (code W B) s j
  have sp : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have sum : ∑ k, v k = t := by
    simp only [v,avg,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    have eq (i : α) (hi : i ∈ s) : ∑ k, code W B i j k = t := by
      have f : Finset.univ.filter (fun k => k ∈ W i j) = W i j := by ext; simp
      simp only [code,← Finset.sum_filter,f,Finset.sum_const,nsmul_eq_mul,size i hi,t]
    rw [Finset.sum_congr rfl eq, Finset.sum_const,nsmul_eq_mul,mul_comm _ t,mul_assoc,
      mul_inv_cancel₀ sp.ne',mul_one]
  have nonneg := Finset.sum_nonneg (s:=Finset.univ) (fun k _ => sq_nonneg (n*v k - t))
  simp only [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at nonneg
  have bound : t^2 ≤ n * ∑ k, (v k)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < n from np)
    unfold n at *
    linarith only [nonneg]
  have tsq : t^2 = (h:ℝ)^2 / B := by unfold t; rw [mul_pow,inv_pow,sq_sqrt bp.le,div_eq_mul_inv]
  rw [mul_comm,← div_div]
  rw [← tsq]
  apply (div_le_iff₀ np).mpr
  rw [mul_comm]
  exact bound


def WindowPattern (W : α → Fin 3 → Finset κ) (all : Finset α) :=
  ∃ x ∈ all, ∃ y ∈ all, ∃ z ∈ all, ∃ t ∈ all, x ≠ y ∧ x ≠ z ∧ x ≠ t ∧
    y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
    (∃ v, v ∈ W x 0 ∧ v ∈ W y 0) ∧ (∃ v, v ∈ W z 0 ∧ v ∈ W t 0) ∧
    (∃ v, v ∈ W x 1 ∧ v ∈ W z 1) ∧ (∃ v, v ∈ W y 1 ∧ v ∈ W t 1) ∧
    (∃ v, v ∈ W x 2 ∧ v ∈ W t 2) ∧ (∃ v, v ∈ W y 2 ∧ v ∈ W z 2)

theorem longRoutes [DecidableEq κ] (W : α → Fin 3 → Finset κ)
    (all : Finset α) (h : ℕ) (B D R : ℝ)
    (np : 0 < (Fintype.card κ : ℝ)) (bp : 0 < B)
    (huge : exp (exp 16) ≤ R)
    (low : 4096*(log (log R)/log R) ≤ D)
    (d1 : D ≤ 1) (base : D ≤ (h:ℝ)^2 / ((Fintype.card κ:ℝ)*B))
    (size : ∀ i ∈ all, ∀ j, (W i j).card = h)
    (cap : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → ∀ j, ((W i j ∩ W y j).card:ℝ) ≤ B)
    (absence : ¬ WindowPattern W all) :
    (all.card:ℝ) ≤ ((h:ℝ)/B) * √R := by
  apply windowCount (code W B) all _ D R huge low (by positivity) d1
  · intro i hi j
    simp only [pow_two,codeDot W B bp,Finset.inter_self,size i hi j]
  · intro i hi y hy ne j
    rw [codeDot W B bp]
    exact (div_le_one bp).mpr (cap i hi y hy ne j)
  · intro s sub hs j
    exact base.trans (codeBase W B bp h s hs j (fun i hi => size i (sub hi) j) np)
  · intro bad
    obtain ⟨x,hx,y,hy,z,hz,t,ht,a,b,c,d,e,f,g,k,l,m,n,p⟩ := bad
    have hit (i q : α) (j : Fin 3) (h : 0 < ∑ v, code W B i j v * code W B q j v) :
        ∃ v, v ∈ W i j ∧ v ∈ W q j := by
      rw [codeDot W B bp] at h
      have pos := (lt_div_iff₀ bp).mp h
      rw [zero_mul] at pos
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by exact_mod_cast pos : 0 < (W i j ∩ W q j).card)
      exact ⟨v,Finset.mem_inter.mp hv⟩
    exact absence ⟨x,hx,y,hy,z,hz,t,ht,a,b,c,d,e,f,
      hit _ _ _ g,hit _ _ _ k,hit _ _ _ l,hit _ _ _ m,hit _ _ _ n,hit _ _ _ p⟩
#print axioms longRoutes




variable {G : κ → κ → Prop} {w : Edge κ → ℝ} {labels : List α}

def OrderedWindows (P : Claims G w labels) (W : α → Fin 3 → Finset κ)
    (all : Finset α) :=
  ∀ i ∈ all, ∀ x ∈ W i 0, ∀ y ∈ W i 1, ∀ z ∈ W i 2,
    ∃ a b c d, Walk G (P.src i) x a ∧ Walk G x y b ∧ Walk G y z c ∧
    Walk G z (P.dst i) d ∧ b.head? = some (x,P.nextV i x) ∧
    P.path i = a ++ (b ++ (c ++ d))

omit [Fintype κ] in
theorem noWindowPattern (P : Claims G w labels) (W : α → Fin 3 → Finset κ)
    (all : Finset α) (incl : ∀ i ∈ all, i ∈ labels)
    (owned : ∀ i ∈ all, ∀ x ∈ W i 0, P.owns i x)
    (order : OrderedWindows P W all) : ¬ WindowPattern W all := by
  rintro ⟨p,hp,q,hq,r,hr,s,hs,pq,_,_,_,_,rs,
    ⟨a,ap,aq⟩,⟨b,br,bs⟩,⟨c,cp,cr⟩,⟨d,dq,ds⟩,⟨e,ep,es⟩,⟨f,fq,fr⟩⟩
  let tab {β : Type} (i j k l : β) := fun t : I =>
    if t = 0 then i else if t = 1 then j else if t = 2 then k else l
  let L := tab p q r s
  let X := tab a a b b
  let Y := tab c d c d
  let Z := tab e f f e
  have cases4 (i : I) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  have hall (i : I) : L i ∈ all := by
    rcases cases4 i with rfl|rfl|rfl|rfl
    · exact hp
    · exact hq
    · exact hr
    · exact hs
  have first (i : I) : X i ∈ W (L i) 0 := by
    rcases cases4 i with rfl|rfl|rfl|rfl
    · exact ap
    · exact aq
    · exact br
    · exact bs
  have second (i : I) : Y i ∈ W (L i) 1 := by
    rcases cases4 i with rfl|rfl|rfl|rfl
    · exact cp
    · exact dq
    · exact cr
    · exact ds
  have third (i : I) : Z i ∈ W (L i) 2 := by
    rcases cases4 i with rfl|rfl|rfl|rfl
    · exact ep
    · exact fq
    · exact fr
    · exact es
  have diff (i : I) : L i ≠ L (A i) := by
    rcases cases4 i with rfl|rfl|rfl|rfl
    · exact pq
    · exact Ne.symm pq
    · exact rs
    · exact Ne.symm rs
  have dx (i : I) : X i = X (A i) := by rcases cases4 i with rfl|rfl|rfl|rfl <;> rfl
  have dy (i : I) : Y i = Y (B i) := by rcases cases4 i with rfl|rfl|rfl|rfl <;> rfl
  have dz (i : I) : Z i = Z (C i) := by rcases cases4 i with rfl|rfl|rfl|rfl <;> rfl
  choose pre u v post h1 h2 h3 h4 head eq using
    (fun i => order (L i) (hall i) (X i) (first i) (Y i) (second i) (Z i) (third i))
  have oo (i : I) := owned _ (hall i) _ (first i)
  have dep (i : I) : (u i).head? ≠ (u (A i)).head? := by
    rw [head,head,dx i]
    intro h
    have o := oo i
    rw [dx i] at o
    exact diff i (P.separate _ (incl _ (hall i)) _ (incl _ (hall (A i))) _
      o (oo (A i)) (Prod.mk.inj (Option.some.inj h)).2)
  have ne (i : I) : u i ≠ [] := by intro h; have t := head i; rw [h] at t; contradiction
  apply exchange w (fun i => P.src (L i)) X Y Z (fun i => P.dst (L i))
    pre u v post h1 h2 h3 h4 dx dy dz dep ne
  intro i
  rw [← eq i]
  exact P.unique _ (incl _ (hall i))

#print axioms noWindowPattern


theorem claimedWindowCount [DecidableEq κ] (P : Claims G w labels)
    (W : α → Fin 3 → Finset κ) (all : Finset α)
    (incl : ∀ i ∈ all, i ∈ labels) (owned : ∀ i ∈ all, ∀ x ∈ W i 0, P.owns i x)
    (order : OrderedWindows P W all)
    (h : ℕ) (B R : ℝ) (np : 0 < (Fintype.card κ : ℝ)) (bp : 0 < B)
    (huge : exp (exp 16) ≤ R)
    (low : 4096*(log (log R)/log R) ≤ min 1 ((h:ℝ)^2 / ((Fintype.card κ:ℝ)*B)))
    (size : ∀ i ∈ all, ∀ j, (W i j).card = h)
    (cap : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → ∀ j, ((W i j ∩ W y j).card:ℝ) ≤ B) :
    (all.card:ℝ) ≤ ((h:ℝ)/B) * √R :=
  longRoutes W all h B _ R np bp huge low (min_le_left _ _) (min_le_right _ _) size cap
    (noWindowPattern P W all incl owned order)
#print axioms claimedWindowCount

def tails (E : α → κ → Bool) (i : α) := Finset.univ.filter (fun v => E i v)

theorem finiteTotal {β : Type} (l : Finset β) (f : β → ℤ) :
    total l.toList f = ∑ x ∈ l, f x := by
  classical
  simp [total]

theorem incBound [DecidableEq κ] (E : α → κ → Bool) (l : Finset α)
    (pair : ∀ i ∈ l, ∀ y ∈ l, i ≠ y → (tails E i ∩ tails E y).card ≤ 1) :
    (∑ i ∈ l, ((tails E i).card:ℝ)) ≤ (Fintype.card κ : ℝ) + l.card * √(Fintype.card κ:ℝ) := by
  let r : Finset κ := Finset.univ
  have h (i : α) (hi : i ∈ l.toList) (y : α) (hy : y ∈ l.toList) (ne : i ≠ y) :
      common r.toList (fun v a => E a v) i y ≤ 1 := by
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
  have estimate := segmentBranching l.toList r.toList E l.nodup_toList h
  have deg (i : α) : degree r.toList E i = ((tails E i).card:ℤ) := by
    unfold degree
    rw [finiteTotal]
    simp [r,bit,tails,Finset.sum_boole]
  rw [finiteTotal] at estimate
  simp only [deg,Finset.length_toList,r,Finset.card_univ] at estimate
  let n := (Fintype.card κ : ℝ)
  let s := (l.card:ℝ)
  let m := ∑ i ∈ l, ((tails E i).card:ℝ)
  have realEst : (max (m-n) 0)^2 ≤ n*(s*(s-1)) := by
    unfold m n s
    exact_mod_cast estimate
  have pn : 0 ≤ n := by unfold n; positivity
  have ps : 0 ≤ s := by unfold s; positivity
  have z : max (m-n) 0 ≤ s*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt pn]
    linarith only [realEst,mul_nonneg pn ps]
  change m ≤ n + s * √n
  linarith only [z,le_max_left (m-n) (0:ℝ)]

theorem segmentCount [DecidableEq κ] (P : Claims G w labels)
    (W : α → Fin 3 → Finset κ) (all long : Finset α)
    (incl : ∀ i ∈ all, i ∈ labels) (sub : long ⊆ all)
    (owned : ∀ i ∈ long, ∀ j, W i j ⊆ tails P.owns i)
    (order : OrderedWindows P W long)
    (h : ℕ) (R : ℝ) (np : 0 < (Fintype.card κ : ℝ))
    (ratio : R * √(Fintype.card κ : ℝ) = all.card)
    (huge : exp (exp 16) ≤ R)
    (low : 4096*(log (log R)/log R) ≤ min 1 ((h:ℝ)^2 / (Fintype.card κ:ℝ)))
    (size : ∀ i ∈ long, ∀ j, (W i j).card = h)
    (short : ∀ i ∈ all, i ∉ long → (tails P.owns i).card ≤ 3*h)
    (pair : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → (tails P.owns i ∩ tails P.owns y).card ≤ 1) :
    (∑ i ∈ all, ((tails P.owns i).card:ℝ)) ≤ (Fintype.card κ : ℝ) + 4 * all.card * h := by
  classical
  have upper := claimedWindowCount P W long (fun i hi => incl i (sub hi))
    (fun i hi x hx => (Finset.mem_filter.mp (owned i hi 0 hx)).2)
    order h 1 R np (by norm_num) huge (by simpa using low) size (by
      intro i hi y hy ne j
      have bound := (Finset.card_le_card (Finset.inter_subset_inter (owned i hi j)
        (owned y hy j))).trans (pair i (sub hi) y (sub hy) ne)
      exact_mod_cast bound)
  rw [div_one] at upper
  have longEst := incBound P.owns long (fun i hi y hy => pair i (sub hi) y (sub hy))
  have shortEst : (∑ i ∈ all \ long, ((tails P.owns i).card:ℝ)) ≤
      (all.card:ℝ) * (3*h) := by
    have e : (∑ i ∈ all \ long, ((tails P.owns i).card:ℝ)) ≤
        ∑ _i ∈ all \ long, (3:ℝ)*h := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hi
      exact_mod_cast short i ha hb
    rw [Finset.sum_const,nsmul_eq_mul] at e
    apply e.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (show all \ long ⊆ all from Finset.sdiff_subset)) (by positivity)
  have rp := (exp_pos _).trans_le huge
  have r1 : 1 ≤ R := by linarith only [huge,add_one_le_exp (exp 16),exp_pos 16]
  have small : √R ≤ R := sqrt_le_iff.mpr ⟨rp.le,by nlinarith⟩
  have ub := upper.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have rest := mul_le_mul_of_nonneg_right ub (sqrt_nonneg (Fintype.card κ:ℝ))
  rw [mul_assoc,ratio] at rest
  rw [← Finset.sum_sdiff sub]
  linarith only [shortEst,longEst,rest]
#print axioms segmentCount


omit [Fintype κ] in
theorem firstExtract {p : Route κ} {e : Edge κ} {l : Route κ}
    (h : (e::l).Sublist p) :
    ∃ a b, p = a ++ e::b ∧ l.Sublist b := by
  obtain ⟨u,v,rfl,mem,s⟩ := List.cons_sublist_iff.mp h
  obtain ⟨i,j,rfl⟩ := List.append_of_mem mem
  exact ⟨i,j ++ v,by simp,s.trans (List.sublist_append_right j v)⟩

omit [Fintype κ] in
theorem selectedWalk {p : Route κ} {x y z a b c s t : κ}
    (walk : Walk G s t p) (h : [(x,a),(y,b),(z,c)].Sublist p) :
    ∃ A B C D, Walk G s x A ∧ Walk G x y B ∧ Walk G y z C ∧ Walk G z t D ∧
      B.head? = some (x,a) ∧ p = A ++ (B ++ (C ++ D)) := by
  obtain ⟨u,v,rfl,q⟩ := firstExtract h
  obtain ⟨i,j,rfl,q'⟩ := firstExtract q
  obtain ⟨k,l,rfl,_⟩ := firstExtract q'
  obtain ⟨r,r1,r2⟩ := walk.split
  cases r2 with
  | step e rest =>
    obtain ⟨m,m1,m2⟩ := rest.split
    cases m2 with
    | step e' rest' =>
      obtain ⟨n,n1,n2⟩ := rest'.split
      cases n2 with
      | step e'' rest'' =>
        exact ⟨u,_,_,_,r1,.step e m1,.step e' n1,.step e'' rest'',rfl,by simp⟩

omit [Fintype κ] in
theorem pickThreeEdges (l : Route κ) (h : ℕ) (x y z : Edge κ)
    (hx : x ∈ l.take h) (hy : y ∈ (l.drop h).take h)
    (hz : z ∈ ((l.drop h).drop h).take h) : [x,y,z].Sublist l := by
  have t := (List.singleton_sublist.mpr hz).trans (List.take_sublist _ _)
  have u := (List.singleton_sublist.mpr hy).append t
  rw [List.take_append_drop] at u
  have v := (List.singleton_sublist.mpr hx).append u
  rw [List.take_append_drop] at v
  exact v

def chosen [DecidableEq κ] (P : Claims G w labels) (i : α) :=
  (P.path i).filter fun e => P.owns i e.1 && decide (P.nextV i e.1 = e.2)

def windows [DecidableEq κ] (P : Claims G w labels) (h : ℕ) (i : α) (j : Fin 3) :=
  ((((chosen P i).drop (j.val*h)).take h).map Prod.fst).toFinset

theorem chosenTails [DecidableEq κ] (P : Claims G w labels) {i : α} (hi : i ∈ labels) :
    ((chosen P i).map Prod.fst).toFinset = tails P.owns i := by
  ext x
  simp only [List.mem_toFinset,List.mem_map,chosen,List.mem_filter,tails,
    Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨e,⟨_,h,_⟩,rfl⟩; exact h
  · intro h; exact ⟨(x,P.nextV i x),⟨P.occurs i hi x h,h,by simp⟩,rfl⟩

omit [Fintype κ] in
theorem winSub [DecidableEq κ] (P : Claims G w labels) (h : ℕ) (i : α) (j : Fin 3) :
    (((chosen P i).drop (j.val*h)).take h).Sublist (chosen P i) :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem winTails [DecidableEq κ] (P : Claims G w labels) (h : ℕ) {i : α} (hi : i ∈ labels)
    (j : Fin 3) : windows P h i j ⊆ tails P.owns i := by
  rw [← chosenTails P hi]
  intro x hx
  exact List.mem_toFinset.mpr (((winSub P h i j).map Prod.fst).subset
    (List.mem_toFinset.mp hx))

omit [Fintype κ] in
theorem winMem [DecidableEq κ] (P : Claims G w labels) (h : ℕ) (i : α)
    (j : Fin 3) {x : κ} (hx : x ∈ windows P h i j) :
    (x,P.nextV i x) ∈ ((chosen P i).drop (j.val*h)).take h := by
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  have t := (List.mem_filter.mp ((winSub P h i j).subset mem)).2
  have e : P.nextV i a = b := by simpa using (Bool.and_eq_true _ _ |>.mp t).2
  exact e.symm ▸ mem

omit [Fintype κ] in
theorem winOrder [DecidableEq κ] (P : Claims G w labels) (h : ℕ) (l : Finset α)
    (incl : ∀ i ∈ l, i ∈ labels) : OrderedWindows P (windows P h) l := by
  intro i hi x hx y hy z hz
  apply selectedWalk (b := P.nextV i y) (c := P.nextV i z) (P.unique i (incl i hi)).1
  apply List.Sublist.trans _ (show (chosen P i).Sublist (P.path i) from List.filter_sublist)
  apply pickThreeEdges _ h
  · simpa using winMem P h i 0 hx
  · simpa using winMem P h i 1 hy
  · simpa [List.drop_drop,two_mul] using winMem P h i 2 hz

theorem winSize [DecidableEq κ] (P : Claims G w labels) (h : ℕ) {i : α} (hi : i ∈ labels)
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (big : 3*h ≤ (tails P.owns i).card) (j : Fin 3) : (windows P h i j).card = h := by
  have nd := ((simpleEquiv pos).mpr (P.unique i hi)).2.1.of_append_left
  have sub : (chosen P i).Sublist (P.path i) := List.filter_sublist
  have nd' := nd.sublist (sub.map Prod.fst)
  rw [← chosenTails P hi,List.toFinset_card_of_nodup nd',List.length_map] at big
  unfold windows
  rw [List.toFinset_card_of_nodup (nd'.sublist ((winSub P h i j).map Prod.fst)),
    List.length_map,List.length_take,List.length_drop]
  have cap := Nat.mul_le_mul_right h (show j.val ≤ 2 by omega)
  omega
#print axioms winOrder
#print axioms winSize


theorem segmentClaims [DecidableEq κ] (P : Claims G w labels)
    (all : Finset α) (incl : ∀ i ∈ all, i ∈ labels)
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (h : ℕ) (R : ℝ) (np : 0 < (Fintype.card κ : ℝ))
    (ratio : R * √(Fintype.card κ : ℝ) = all.card)
    (huge : exp (exp 16) ≤ R)
    (low : 4096*(log (log R)/log R) ≤ min 1 ((h:ℝ)^2 / (Fintype.card κ:ℝ)))
    (pair : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → (tails P.owns i ∩ tails P.owns y).card ≤ 1) :
    (∑ i ∈ all, ((tails P.owns i).card:ℝ)) ≤ (Fintype.card κ : ℝ) + 4 * all.card * h := by
  let long := all.filter fun i => 3*h ≤ (tails P.owns i).card
  have sub : long ⊆ all := Finset.filter_subset _ _
  apply segmentCount P (windows P h) all long incl sub
    (fun i hi j => winTails P h (incl i (sub hi)) j)
    (winOrder P h long fun i hi => incl i (sub hi)) h R np ratio huge low _ _ pair
  · exact fun i hi => winSize P h (incl i (sub hi)) pos (Finset.mem_filter.mp hi).2
  · intro i hi no
    exact le_of_not_ge (fun h => no (Finset.mem_filter.mpr ⟨hi,h⟩))

theorem logSmall {R : ℝ} (huge : exp (exp 16) ≤ R) :
    0 < log (log R)/log R ∧ 4096*(log (log R)/log R) ≤ 1 := by
  have l := log_le_log (exp_pos _) huge
  rw [log_exp] at l
  have pl := (exp_pos _).trans_le l
  have ll := log_le_log (exp_pos _) l
  rw [log_exp] at ll
  have e1 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have e : (65536:ℝ) ≤ exp 16 := by
    have val := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) e1 16
    rw [← exp_natCast_mul] at val
    norm_num at val
    exact val
  have t := log_le_sub_one_of_pos (div_pos pl (exp_pos 16))
  rw [log_div pl.ne' (exp_pos _).ne',log_exp] at t
  have cmp : log R / exp 16 ≤ log R / 65536 :=
    div_le_div_of_nonneg_left pl.le (by norm_num) e
  refine ⟨div_pos (by linarith) pl,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ pl]
  linarith

theorem segmentLogarithmic [DecidableEq κ] (P : Claims G w labels)
    (all : Finset α) (incl : ∀ i ∈ all, i ∈ labels)
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (R : ℝ) (np : 0 < (Fintype.card κ : ℝ))
    (ratio : R * √(Fintype.card κ : ℝ) = all.card)
    (huge : exp (exp 16) ≤ R)
    (pair : ∀ i ∈ all, ∀ y ∈ all, i ≠ y → (tails P.owns i ∩ tails P.owns y).card ≤ 1) :
    (∑ i ∈ all, ((tails P.owns i).card:ℝ)) ≤ (Fintype.card κ : ℝ) +
      4 * all.card * (64 * √((Fintype.card κ:ℝ) * (log (log R)/log R)) + 1) := by
  let y := 64 * √((Fintype.card κ:ℝ) * (log (log R)/log R))
  let h := ⌈y⌉₊
  obtain ⟨hp,hq⟩ := logSmall huge
  have py : 0 ≤ y := by unfold y; positivity
  have le : 4096 * (log (log R)/log R) ≤ (h:ℝ)^2 / (Fintype.card κ:ℝ) := by
    apply (le_div_iff₀ np).mpr
    apply le_trans _ (pow_le_pow_left₀ py (Nat.le_ceil y) 2)
    unfold y
    rw [mul_pow,sq_sqrt (mul_pos np hp).le]
    linarith
  apply (segmentClaims P all incl pos h R np ratio huge (le_min hq le) pair).trans
  have up : (h:ℝ) ≤ y+1 := (Nat.ceil_lt_add_one py).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left up (by positivity))
#print axioms segmentLogarithmic


omit [Fintype κ] in
theorem walkMonotone (rank : κ → ℕ) (top : ∀ a b, G a b → rank a < rank b)
    {s t : κ} {p : Route κ} (walk : Walk G s t p) : rank s ≤ rank t := by
  induction walk with
  | nil => exact le_rfl
  | step e _ ih => exact (top _ _ e).le.trans ih

omit [Fintype κ] in
theorem beforeLt (rank : κ → ℕ) (top : ∀ a b, G a b → rank a < rank b)
    {s t x y a b : κ} {p : Route κ} (walk : Walk G s t p) (first : Before p x a y b) :
    rank x < rank y := by
  obtain ⟨l,m,r,rfl⟩ := first
  have mid := (departure walk).2.1
  cases mid with
  | step e q => exact (top _ _ e).trans_le (walkMonotone rank top q)

theorem dagPair [DecidableEq κ] (P : Claims G w labels)
    (rank : κ → ℕ) (top : ∀ a b, G a b → rank a < rank b)
    (i : α) (hi : i ∈ labels) (j : α) (hj : j ∈ labels) (ne : i ≠ j) :
    (tails P.owns i ∩ tails P.owns j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have xi := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
  have xj := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have yi := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
  have yj := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  by_contra xy
  have diffx := mt (P.separate i hi j hj x xi xj) ne
  have diffy := mt (P.separate i hi j hj y yi yj) ne
  have cons := orderedConsistency (P.unique i hi) (P.unique j hj)
  have aj := orderOfMem xy (P.occurs j hj _ xj) (P.occurs j hj _ yj)
  rcases orderOfMem xy (P.occurs i hi _ xi) (P.occurs i hi _ yi) with f|g
  · have rev := forcedReverse cons diffx f aj
    exact lt_asymm (beforeLt rank top (P.unique i hi).1 f) (beforeLt rank top (P.unique j hj).1 rev)
  · have rev := forcedReverse cons diffy g aj.symm
    exact lt_asymm (beforeLt rank top (P.unique i hi).1 g) (beforeLt rank top (P.unique j hj).1 rev)

theorem dagLogarithmic [DecidableEq κ] (P : Claims G w labels)
    (all : Finset α) (incl : ∀ i ∈ all, i ∈ labels)
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (rank : κ → ℕ) (top : ∀ a b, G a b → rank a < rank b)
    (R : ℝ) (np : 0 < (Fintype.card κ : ℝ))
    (ratio : R * √(Fintype.card κ : ℝ) = all.card)
    (huge : exp (exp 16) ≤ R) :
    (∑ i ∈ all, ((tails P.owns i).card:ℝ)) ≤ (Fintype.card κ : ℝ) +
      4 * all.card * (64 * √((Fintype.card κ:ℝ) * (log (log R)/log R)) + 1) :=
  segmentLogarithmic P all incl pos R np ratio huge (fun i hi j hj =>
    dagPair P rank top i (incl i hi) j (incl j hj))
#print axioms dagLogarithmic

def routeUnion [DecidableEq κ] (all : Finset α) (p : α → Route κ) :=
  all.biUnion fun i => (p i).toFinset

theorem assignClaims [DecidableEq κ] (all : Finset α) (s t : α → κ)
    (p : α → Route κ) (pos : ∀ x y, G x y → 0 < w (x,y))
    (uniq : ∀ i ∈ all, Unique G w (s i) (t i) (p i)) :
    ∃ P : Claims G w all.toList, P.path = p ∧
     ((routeUnion all p).card:ℝ) ≤ ∑ i ∈ all, ((tails P.owns i).card:ℝ) := by
  classical
  let U := routeUnion all p
  have existsOwner (e : Edge κ) (h : e ∈ U) : ∃ i ∈ all, e ∈ p i := by
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp h
    exact ⟨i,hi,List.mem_toFinset.mp he⟩
  choose own belongs occurrence using existsOwner
  let a := fun (i : α) (x y : κ) => ∃ he : (x,y) ∈ U, own (x,y) he = i
  have next (i : α) (x : κ) : ∃ y, (∃ z, a i x z) → a i x y := by
    by_cases e : ∃ z, a i x z
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    · exact ⟨x,fun g => (e g).elim⟩
  choose N good using next
  let E := fun i x => decide (∃ y, a i x y)
  have occ (i : α) (x : κ) (h : E i x) : (x,N i x) ∈ p i := by
    obtain ⟨he,eq⟩ := good i x (of_decide_eq_true h)
    have m := occurrence (x,N i x) he
    rw [eq] at m
    exact m
  have sep (i j : α) (x : κ) (hi : E i x) (hj : E j x) (eq : N i x = N j x) : i = j := by
    have g := good i x (of_decide_eq_true hi)
    rw [eq] at g
    obtain ⟨he,e⟩ := g
    obtain ⟨hf,f⟩ := good j x (of_decide_eq_true hj)
    exact e.symm.trans f
  let P : Claims G w all.toList :=
    ⟨s,t,p,fun i hi => uniq i (Finset.mem_toList.mp hi),E,N,
      fun i _ x hx => occ i x hx,fun i _ j _ x => sep i j x⟩
  let pairs : Finset (Sigma fun _ : α => κ) := all.sigma (tails E)
  let image := pairs.image fun z => (z.2,N z.1 z.2)
  have sub : U ⊆ image := by
    rintro ⟨x,y⟩ he
    let i := own (x,y) he
    have hi : i ∈ all := belongs _ he
    have he' : E i x := decide_eq_true (show ∃ z, a i x z from ⟨y,he,rfl⟩)
    have nd := ((simpleEquiv pos).mpr (uniq i hi)).2.1.of_append_left
    have eq := List.inj_on_of_nodup_map nd (occ i x he') (occurrence (x,y) he) rfl
    exact Finset.mem_image.mpr ⟨⟨i,x⟩,Finset.mem_sigma.mpr ⟨hi,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩⟩,eq⟩
  have le : U.card ≤ pairs.card := (Finset.card_le_card sub).trans Finset.card_image_le
  unfold pairs at le
  rw [Finset.card_sigma] at le
  refine ⟨P,rfl,?_⟩
  change (U.card:ℝ) ≤ ∑ i ∈ all, ((tails E i).card:ℝ)
  exact_mod_cast le

theorem dagUnion [DecidableEq κ] (all : Finset α) (s t : α → κ)
    (p : α → Route κ) (pos : ∀ x y, G x y → 0 < w (x,y))
    (uniq : ∀ i ∈ all, Unique G w (s i) (t i) (p i))
    (rank : κ → ℕ) (top : ∀ a b, G a b → rank a < rank b)
    (R : ℝ) (np : 0 < (Fintype.card κ : ℝ))
    (ratio : R * √(Fintype.card κ : ℝ) = all.card)
    (huge : exp (exp 16) ≤ R) :
    ((routeUnion all p).card:ℝ) ≤ (Fintype.card κ : ℝ) +
      4 * all.card * (64 * √((Fintype.card κ:ℝ) * (log (log R)/log R)) + 1) := by
  obtain ⟨P,_,le⟩ := assignClaims all s t p pos uniq
  exact le.trans (dagLogarithmic P all (fun _ => Finset.mem_toList.mpr)
    pos rank top R np ratio huge)
#print axioms dagUnion


open BitScale
theorem separatedSums {β : Type} (s : Finset β) :
    ∃ f : β → ℝ, (∀ x, 0 < f x) ∧
      ∀ u ⊆ s, ∀ v ⊆ s, ∑ x ∈ u, f x = ∑ x ∈ v, f x → u = v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => by norm_num,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨f,pos,inj⟩ := ih
    let M := (∑ y ∈ s, f y) + 1
    let g := fun y => if y = x then M else f y
    have gp (y : β) : 0 < g y := by
      have nn := Finset.sum_nonneg (s:=s) (fun i _ => (pos i).le)
      unfold g M; split <;> [linarith;exact pos y]
    have rest (u : Finset β) (hu : u ⊆ insert x s) : u.erase x ⊆ s := by
      intro y hy
      exact (Finset.mem_insert.mp (hu (Finset.mem_erase.mp hy).2)).resolve_left
        (Finset.mem_erase.mp hy).1
    have val (u : Finset β) (hu : u ⊆ insert x s) :
        ∑ y ∈ u, g y = (∑ y ∈ u.erase x, f y) + (if x ∈ u then M else 0) := by
      have e : ∑ y ∈ u.erase x, g y = ∑ y ∈ u.erase x, f y := by
        apply Finset.sum_congr rfl; intro y hy
        simp [g,(Finset.mem_erase.mp hy).1]
      rw [← e]
      by_cases h : x ∈ u
      · rw [ite_eq_left h,← show g x = M by simp [g],Finset.sum_erase_add _ _ h]
      · simp [h]
    have bounds (u : Finset β) (hu : u ⊆ insert x s) :
        0 ≤ ∑ y ∈ u.erase x, f y ∧ ∑ y ∈ u.erase x, f y < M := by
      have le := Finset.sum_le_sum_of_subset_of_nonneg (rest u hu) (f:=f) (fun y _ _ => (pos y).le)
      exact ⟨Finset.sum_nonneg (fun y _ => (pos y).le),by unfold M; linarith⟩
    refine ⟨g,gp,?_⟩
    intro u hu v hv he
    rw [val u hu,val v hv] at he
    have mem : x ∈ u ↔ x ∈ v := by
      have a := bounds u hu
      have b := bounds v hv
      by_cases m : x ∈ u <;> by_cases n : x ∈ v <;> simp only [m,n,↓reduceIte] at he <;> simp [m,n] <;> linarith
    simp only [mem,add_left_inj] at he
    have eq := inj _ (rest u hu) _ (rest v hv) he
    ext y
    by_cases e : y = x
    · exact e.symm ▸ mem
    · simpa [e] using (show y ∈ u.erase x ↔ y ∈ v.erase x by rw [eq])

omit [Fintype κ] in
theorem pathsEq {u t : κ} {p q : Route κ} (hp : Walk G u t p) (hq : Walk G u t q)
    (np : (p.map Prod.fst).Nodup) (nq : (q.map Prod.fst).Nodup)
    (same : ∀ e, e ∈ p ↔ e ∈ q) : p = q := by
  induction hp generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons a l => have := (same a).mpr (by simp); contradiction
  | @step s x t p e rest ih =>
    cases hq with
    | nil => have := (same (s,x)).mp (by simp); contradiction
    | @step _ y _ q f tail =>
      have head : (s,x) = (s,y) := List.inj_on_of_nodup_map nq
        ((same _).mp (by simp)) (by simp) rfl
      have eq := (Prod.mk.inj head).2
      subst y
      have nn := List.nodup_cons.mp np
      have nn' := List.nodup_cons.mp nq
      have diff : ∀ a, a ∈ p ↔ a ∈ q := by
        intro a
        by_cases h : a = (s,x)
        · subst a
          have l : (s,x) ∉ p := fun z => nn.1 (List.mem_map.mpr ⟨_,z,rfl⟩)
          have r : (s,x) ∉ q := fun z => nn'.1 (List.mem_map.mpr ⟨_,z,rfl⟩)
          simp [l,r]
        · simpa [h] using same a
      rw [ih tail nn.2 nn'.2 diff]

#print axioms pathsEq
#print axioms separatedSums



omit [Fintype κ] in
theorem perturb (S : Finset (Route κ)) (w f : Edge κ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, ∀ q ∈ S, cost w p < cost w q →
       cost (fun e => w e + r*f e) p < cost (fun e => w e + r*f e) q := by
  classical
  let pairs := (S ×ˢ S).filter fun pq =>
    cost w pq.1 < cost w pq.2 ∧ cost f pq.2 < cost f pq.1
  let T := fun pq : Route κ × Route κ =>
    (cost w pq.2 - cost w pq.1) / (cost f pq.1 - cost f pq.2)
  have small : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ pairs, r < T a := by
    by_cases h : pairs.Nonempty
    · obtain ⟨x,hx,le⟩ := Finset.exists_min_image pairs T h
      have m := (Finset.mem_filter.mp hx).2
      have pos : 0 < T x := div_pos (sub_pos.mpr m.1) (sub_pos.mpr m.2)
      exact ⟨T x / 2,by linarith,fun a ha => lt_of_lt_of_le (by linarith) (le a ha)⟩
    · exact ⟨1,by norm_num,fun a ha => (h ⟨a,ha⟩).elim⟩
  obtain ⟨r,pr,sr⟩ := small
  have add (p : Route κ) : cost (fun e => w e + r*f e) p = cost w p + r*cost f p := by
    induction p with
    | nil => simp [cost]
    | cons a p ih =>
      simp only [cost,List.map_cons,List.sum_cons] at *
      linarith
  refine ⟨r,pr,?_⟩
  intro p hp q hq h
  rw [add,add]
  by_cases diff : cost f q < cost f p
  · have m : r < (cost w q-cost w p)/(cost f p-cost f q) :=
      sr (p,q) (by simp [pairs,hp,hq,h,diff])
    linarith [(lt_div_iff₀ (sub_pos.mpr diff)).mp m]
  · linarith [mul_le_mul_of_nonneg_left (le_of_not_gt diff) pr.le]

#print axioms perturb

theorem breakTies (pos : ∀ x y, G x y → 0 < w (x,y)) :
    ∃ W : Edge κ → ℝ, (∀ x y, G x y → 0 < W (x,y)) ∧
      ∀ s t p, Optimal G W s t p → Optimal G w s t p ∧ Unique G W s t p := by
  classical
  let vs := (Finset.univ : Finset κ).toList
  have allv (x : κ) : x ∈ vs := by simp [vs]
  let S := (candidates vs vs.length).toFinset
  have cover (t : κ) (p : Route κ) (hp : (vertices t p).Nodup) : p ∈ S := by
    have h := hp.length_le_of_subset (l₂:=vs) (fun _ _ => allv _)
    simp [vertices] at h
    exact List.mem_toFinset.mpr (covers vs allv p _ (by omega))
  obtain ⟨f,fp,sep⟩ := separatedSums (Finset.univ : Finset (Edge κ))
  obtain ⟨r,rp,keep⟩ := perturb S w f
  let W := fun e => w e + r*f e
  have pos' (x y : κ) (e : G x y) : 0 < W (x,y) := add_pos (pos _ _ e) (mul_pos rp (fp _))
  have nd {s t : κ} {p : Route κ} (o : Optimal G W s t p) : (vertices t p).Nodup := by
    obtain ⟨q,hq,n,le,eq⟩ := simplifyWalk pos' o.1
    rw [← eq (le_antisymm le (o.2 _ hq))]
    exact n
  have old {s t : κ} {p : Route κ} (o : Optimal G W s t p) : Optimal G w s t p := by
    refine ⟨o.1,?_⟩
    intro q hq
    obtain ⟨u,hu,n,le,_⟩ := simplifyWalk pos hq
    apply le_trans _ le
    by_contra! h
    exact (not_lt.mpr (o.2 _ hu)) (keep _ (cover t _ n) _ (cover t _ (nd o)) h)
  have add (p : Route κ) : cost W p = cost w p + r*cost f p := by
    induction p with
    | nil => simp [cost]
    | cons a p ih =>
      simp only [cost,List.map_cons,List.sum_cons,W] at *
      linarith
  refine ⟨W,pos',fun s t p h => ⟨old h,uniqueByOpt.mpr ⟨h,?_⟩⟩⟩
  intro q hq
  have eq := le_antisymm (h.2 q hq.1) (hq.2 p h.1)
  have ec := le_antisymm ((old h).2 q hq.1) ((old hq).2 p h.1)
  rw [add,add,ec] at eq
  have ef := mul_left_cancel₀ rp.ne' (add_left_cancel eq)
  have a := (nd h).of_append_left
  have b := (nd hq).of_append_left
  have sets := sep p.toFinset (Finset.subset_univ _) q.toFinset (Finset.subset_univ _) (by
    rw [List.sum_toFinset f (List.Nodup.of_map _ a),List.sum_toFinset f (List.Nodup.of_map _ b)]
    exact ef)
  apply pathsEq h.1 hq.1 a b
  intro e
  simpa using (show e ∈ p.toFinset ↔ e ∈ q.toFinset by rw [sets])

theorem dagPreserve [DecidableEq κ] (all : Finset α) (s t : α → κ)
    (reach : ∀ i ∈ all, ∃ p, Walk G (s i) (t i) p)
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (rank : κ → ℕ) (top : ∀ a b, G a b → rank a < rank b)
    (R : ℝ) (np : 0 < (Fintype.card κ : ℝ))
    (ratio : R * √(Fintype.card κ : ℝ) = all.card)
    (huge : exp (exp 16) ≤ R) :
    ∃ p, (∀ i ∈ all, Optimal G w (s i) (t i) (p i)) ∧
    ((routeUnion all p).card:ℝ) ≤ (Fintype.card κ : ℝ) +
      4 * all.card * (64 * √((Fintype.card κ:ℝ) * (log (log R)/log R)) + 1) := by
  classical
  obtain ⟨W,wp,keep⟩ := breakTies pos
  have ex (i : α) : ∃ q, i ∈ all → Optimal G W (s i) (t i) q := by
    by_cases hi : i ∈ all
    · obtain ⟨p,hp⟩ := reach i hi
      obtain ⟨q,hq⟩ := existsOptimal (Finset.univ.toList) (by simp) wp hp
      exact ⟨q,fun _ => hq⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  choose p best using ex
  exact ⟨p,fun i hi => (keep _ _ _ (best i hi)).1,dagUnion all s t p wp
    (fun i hi => (keep _ _ _ (best i hi)).2) rank top R np ratio huge⟩
#print axioms breakTies
#print axioms dagPreserve

noncomputable def rate (R : ℝ) := log (exp 1 + log (2+R)) / log (2+R)
noncomputable def globalConstant := 1024 + exp (exp 16)

theorem ratePos (R : ℝ) (p : 0 ≤ R) : 0 < rate R := by
  have h := log_pos (by linarith : 1 < 2+R)
  exact div_pos (log_pos (by linarith [add_one_le_exp 1])) h

theorem compareRate (R n : ℝ) (huge : exp (exp 16) ≤ R)
    (nn : 1 ≤ n) (cap : R ≤ n^2) :
    log (log R)/log R ≤ 2*rate R ∧ 1 ≤ 2*√(n*rate R) := by
  have hp := (exp_pos _).trans_le huge
  have h2 : 2 ≤ R := by linarith only [huge, add_one_le_exp (exp 16),add_one_le_exp 16]
  have hlog := log_pos (by linarith : 1 < R)
  have hl := log_pos (by linarith : 1 < 2+R)
  have lu := log_le_log (by linarith : 0 < 2+R) (by nlinarith : 2+R ≤ R^2)
  rw [log_pow] at lu
  norm_num at lu
  have lg : 1 ≤ log (exp 1 + log (2+R)) := by
    rw [← log_exp 1]
    apply log_le_log (exp_pos _)
    rw [log_exp]
    exact le_add_of_nonneg_right hl.le
  have cmp := log_le_log hp (by linarith : R ≤ 2+R)
  have lm := log_le_log hlog (by linarith [exp_pos 1] : log R ≤ exp 1 + log (2+R))
  constructor
  · apply le_trans (div_le_div_of_nonneg_right lm hlog.le)
    unfold rate
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hlog hl).mpr
    nlinarith [mul_le_mul_of_nonneg_left lu (by linarith : 0 ≤ log (exp 1 + log (2+R)))]
  · have ln := log_le_log hp cap
    rw [log_pow] at ln
    norm_num at ln
    have upper : log (2+R) ≤ 4*n := by linarith [log_le_sub_one_of_pos (by linarith : 0 < n)]
    have lb : 1/4 ≤ n*rate R := by
      unfold rate
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hl).mpr
      nlinarith
    have sq := sq_sqrt (show 0 ≤ n*rate R by linarith)
    nlinarith [sqrt_nonneg (n*rate R)]

theorem allScale (M n p R : ℝ) (np : 1 ≤ n) (pp : 0 ≤ p) (cap : p ≤ n^2)
    (ratio : R*√n = p) (ordinary : M ≤ n + p*√n)
    (improved : exp (exp 16) ≤ R → M ≤ n + 4*p*(64*√(n*(log (log R)/log R))+1)) :
    M ≤ globalConstant * (n + p*√n * √(rate R)) := by
  have pn : 0 < n := by linarith
  have pos : 0 ≤ R := nonneg_of_mul_nonneg_left (by rwa [ratio]) (sqrt_pos_of_pos pn)
  have r := ratePos R pos
  have u : 1 ≤ √n := by nlinarith [sq_sqrt pn.le,sqrt_nonneg n]
  have m : R ≤ n^2 := le_trans (by nlinarith : R ≤ p) cap
  have c : 1024 ≤ globalConstant := le_add_of_nonneg_right (exp_pos _).le
  by_cases h : exp (exp 16) ≤ R
  · obtain ⟨a,b⟩ := compareRate _ _ h np m
    have s : √(n*(log (log R)/log R)) ≤ 2*√(n*rate R) := by
      apply sqrt_le_iff.mpr
      constructor
      · positivity
      · rw [mul_pow,sq_sqrt (by positivity)]
        linarith [mul_le_mul_of_nonneg_left a pn.le,mul_pos pn r]
    have k : 64*√(n*(log (log R)/log R))+1 ≤ 130*√(n*rate R) := by linarith
    rw [mul_assoc p,← sqrt_mul pn.le]
    apply le_trans (improved h)
    apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity))
    linarith only [np,mul_le_mul_of_nonneg_left k pp,mul_nonneg pp (sqrt_nonneg (n * rate R))]
  · have id : p * √n = R*n := by rw [← ratio,mul_assoc,mul_self_sqrt pn.le]
    have t : (1+R) ≤ globalConstant := by unfold globalConstant; linarith
    apply ordinary.trans
    rw [id]
    apply le_trans _ (mul_le_mul_of_nonneg_right t (by positivity))
    linarith only [mul_nonneg (by linarith : 0 ≤ 1+R) (by positivity : 0 ≤ R*n*√(rate R))]
#print axioms allScale

theorem secondBranch (all : Finset α) (P : Claims G w all.toList)
    (cap : (all.card:ℝ) ≤ (Fintype.card κ:ℝ)^2) :
    (∑ i ∈ all, ((tails P.owns i).card:ℝ)) ≤ globalConstant *
      ((Fintype.card κ:ℝ) * √(all.card:ℝ)) := by
  classical
  let r : Finset κ := Finset.univ
  have estimate := directedBound r.toList all.nodup_toList r.nodup_toList P
  have deg (i : α) : degree r.toList P.owns i = ((tails P.owns i).card:ℤ) := by
    unfold degree
    rw [finiteTotal]
    simp [r,bit,tails,Finset.sum_boole]
  rw [finiteTotal] at estimate
  simp only [deg,Finset.length_toList,r,Finset.card_univ] at estimate
  let n := (Fintype.card κ : ℝ)
  let p := (all.card:ℝ)
  let m := ∑ i ∈ all, ((tails P.owns i).card:ℝ)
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
  have c : 3 ≤ globalConstant := by unfold globalConstant; linarith [exp_pos (exp 16)]
  change m ≤ globalConstant * (n*√p)
  apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity))
  linarith only [z,b,le_max_left (m-p) (0:ℝ)]

noncomputable def segmentTarget (n p : ℝ) : ℝ :=
  globalConstant * min (n * √p) (n + p * √n * √(rate (p/√n)))

theorem dagAllScales [DecidableEq κ] (all : Finset α) (s t : α → κ)
    (p : α → Route κ) (pos : ∀ x y, G x y → 0 < w (x,y))
    (uniq : ∀ i ∈ all, Unique G w (s i) (t i) (p i))
    (rank : κ → ℕ) (top : ∀ a b, G a b → rank a < rank b)
    (np : 1 ≤ (Fintype.card κ : ℝ)) (cap : (all.card:ℝ) ≤ (Fintype.card κ:ℝ)^2) :
    ((routeUnion all p).card:ℝ) ≤ segmentTarget (Fintype.card κ) all.card := by
  obtain ⟨P,_,le⟩ := assignClaims all s t p pos uniq
  have pn : 0 < (Fintype.card κ : ℝ) := by linarith
  have ratio := div_mul_cancel₀ (all.card:ℝ) (sqrt_pos_of_pos pn).ne'
  apply le.trans
  have positive : 0 ≤ globalConstant := by unfold globalConstant; positivity
  unfold segmentTarget
  rw [mul_min_of_nonneg _ _ positive]
  apply le_min (secondBranch all P cap)
  apply allScale _ _ _ _ np (by positivity) cap ratio
  · exact incBound P.owns all (fun i hi j hj => dagPair P rank top i
      (Finset.mem_toList.mpr hi) j (Finset.mem_toList.mpr hj))
  · exact dagLogarithmic P all (fun _ => Finset.mem_toList.mpr) pos rank top _ pn ratio

#print axioms dagAllScales

def Preserves (G H : κ → κ → Prop) (w : Edge κ → ℝ) (requests : Finset (κ × κ)) :=
  (∀ x y, H x y → G x y) ∧
  ∀ i ∈ requests, ∃ p, Walk H i.1 i.2 p ∧ Optimal G w i.1 i.2 p

def Minimal (G H : κ → κ → Prop) (w : Edge κ → ℝ) (requests : Finset (κ × κ)) :=
  Preserves G H w requests ∧ ∀ J, Preserves G J w requests →
    (∀ x y, J x y → H x y) → ∀ x y, H x y → J x y

noncomputable def arcs (H : κ → κ → Prop) : Finset (κ × κ) := by
  classical
  exact Finset.univ.filter fun e => H e.1 e.2

omit [Fintype κ] in
theorem walkMono {H : κ → κ → Prop} {x y : κ} {p : Route κ}
    (a : Walk G x y p) (sub : ∀ i j, (i,j) ∈ p → H i j) : Walk H x y p := by
  induction a with
  | nil => exact .nil _
  | step _ _ ih =>
    exact .step (sub _ _ (by simp))
      (ih fun i j h => sub i j (List.mem_cons_of_mem _ h))

omit [Fintype κ] in
theorem walked {x y u v : κ} {p : Route κ} (a : Walk G x y p) (mem : (u,v) ∈ p) : G u v := by
  induction a with
  | nil => simp at mem
  | step e _ ih =>
    rcases List.mem_cons.mp mem with eq|eq
    · cases eq; exact e
    · exact ih eq

theorem reduceMinimal [DecidableEq κ] {H : κ → κ → Prop}
    (requests : Finset (κ × κ)) (pos : ∀ x y, G x y → 0 < w (x,y))
    (small : Minimal G H w requests) :
    ∃ W : Edge κ → ℝ, ∃ p : (κ × κ) → Route κ,
      (∀ x y, H x y → 0 < W (x,y)) ∧
      (∀ i ∈ requests, Unique H W i.1 i.2 (p i)) ∧
      arcs H ⊆ routeUnion requests p := by
  classical
  have pos' := fun x y e => pos x y (small.1.1 x y e)
  obtain ⟨W,wp,keep⟩ := breakTies pos'
  have ex (i : κ × κ) : ∃ q, i ∈ requests → Optimal H W i.1 i.2 q := by
    by_cases hi : i ∈ requests
    · obtain ⟨p,hp,_⟩ := small.1.2 i hi
      obtain ⟨q,hq⟩ := existsOptimal (Finset.univ.toList) (by simp) wp hp
      exact ⟨q,fun _ => hq⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  choose p best using ex
  have opt (i : κ × κ) (hi : i ∈ requests) := (keep _ _ _ (best i hi)).1
  let J := fun x y => (x,y) ∈ routeUnion requests p
  have sub : ∀ x y, J x y → H x y := by
    intro x y h
    obtain ⟨i,hi,m⟩ := Finset.mem_biUnion.mp h
    exact walked (opt i hi).1 (List.mem_toFinset.mp m)
  have pres : Preserves G J w requests := by
    refine ⟨fun x y e => small.1.1 x y (sub x y e),?_⟩
    intro i hi
    obtain ⟨r,hr,old⟩ := small.1.2 i hi
    have a := opt i hi
    refine ⟨p i,walkMono a.1 ?_,walkMono a.1 ?_,?_⟩
    · intro x y m
      exact Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr m⟩
    · exact fun x y m => small.1.1 x y (walked a.1 m)
    · exact fun q hq => (a.2 r hr).trans (old.2 q hq)
  refine ⟨W,p,wp,fun i hi => (keep _ _ _ (best i hi)).2,?_⟩
  rintro ⟨x,y⟩ h
  exact small.2 J pres sub x y (Finset.mem_filter.mp h).2

theorem theoremOneDAG {H : κ → κ → Prop} (requests : Finset (κ × κ))
    (pos : ∀ x y, G x y → 0 < w (x,y)) (rank : κ → ℕ)
    (top : ∀ a b, G a b → rank a < rank b)
    (nonempty : 1 ≤ Fintype.card κ) (small : Minimal G H w requests) :
    ((arcs H).card:ℝ) ≤ segmentTarget (Fintype.card κ) requests.card := by
  classical
  obtain ⟨W,p,wp,uniq,sub⟩ := reduceMinimal requests pos small
  have bound : requests.card ≤ Fintype.card κ ^ 2 := by
    simpa [pow_two] using Finset.card_le_univ requests
  exact le_trans (by exact_mod_cast Finset.card_le_card sub :
      ((arcs H).card:ℝ) ≤ ((routeUnion requests p).card:ℝ))
    (dagAllScales requests Prod.fst Prod.snd p wp uniq rank
      (fun x y e => top x y (small.1.1 x y e))
      (by exact_mod_cast nonempty) (by exact_mod_cast bound))

#print axioms theoremOneDAG
end KleinSwap
