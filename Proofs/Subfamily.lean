import KleinWindows
import Mathlib.Data.ZMod.Basic

namespace KleinSwap.Subfamily
open Finset
variable {q : ℕ} [NeZero q]
abbrev Line (q : ℕ) := ZMod q × ZMod q
def val (x : Line q) (i : ℕ) := x.1 + i*x.2
theorem uniqueLine (prime : q.Prime) {i j : ℕ} (hi : i < q) (hj : j < q)
    (ne : i ≠ j) {x y : Line q} (a : val x i = val y i)
    (b : val x j = val y j) : x = y := by
  have cancel : (i:ZMod q) ≠ j := by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at e
    exact ne e
  let z := (i:ZMod q) - j
  have unit : IsUnit z := by
    have nz : z ≠ 0 := sub_ne_zero.mpr cancel
    have cop : Nat.Coprime z.val q := by
      rw [Nat.coprime_comm,prime.coprime_iff_not_dvd]
      intro h
      have pos : 0 < z.val := by
        by_contra! bad
        apply nz
        rw [← ZMod.natCast_zmod_val z, show z.val = 0 by omega, Nat.cast_zero]
      exact (Nat.not_le.mpr (ZMod.val_lt z)) (Nat.le_of_dvd pos h)
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr cop
  have s : z*x.2 = z*y.2 := by
    unfold z
    have e := congrArg₂ (fun u v : ZMod q => u-v) a b
    simp only [val] at e
    calc
      _ = (x.1+i*x.2)-(x.1+j*x.2) := by ring
      _ = (y.1+i*y.2)-(y.1+j*y.2) := e
      _ = _ := by ring
  have eq := unit.mul_right_inj.mp s
  unfold val at a
  rw [eq] at a
  exact Prod.ext (add_right_cancel a) eq

noncomputable def hit (i : ℕ) (x y : Line q) : ℝ :=
  if val x i = val y i then 1 else 0

theorem row (i : ℕ) (y : Line q) : ∑ x, hit i x y = (q:ℝ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have each (b : ZMod q) : ∑ a, hit i (a,b) y = 1 := by
    simp [hit,val,← eq_sub_iff_add_eq]
  simp [each,ZMod.card]

theorem crossing (prime : q.Prime) {i j : ℕ} (hi : i < q) (hj : j < q)
    (ne : i ≠ j) (y z : Line q) : ∑ x, hit i x y * hit j x z = 1 := by
  let f : Line q → Line q := fun x => (val x i, val x j)
  have inj : Function.Injective f := fun x y h =>
    uniqueLine prime hi hj ne (Prod.mk.inj h).1 (Prod.mk.inj h).2
  obtain ⟨x,ex⟩ := Finite.surjective_of_injective inj (val y i,val z j)
  rw [Fintype.sum_eq_single x]
  · simp [hit,(show val x i = val y i from (Prod.mk.inj ex).1),
      (show val x j = val z j from (Prod.mk.inj ex).2)]
  · intro a hx
    by_cases aa : val a i = val y i
    · have no : val a j ≠ val z j := fun h => hx (inj ((Prod.ext aa h).trans ex.symm))
      simp [hit,no]
    · simp [hit,aa]

theorem self (i : ℕ) (y z : Line q) :
    ∑ x, hit i x y * hit i x z = (q:ℝ) * hit i y z := by
  have e (x : Line q) : hit i x y * hit i x z = hit i x y * hit i y z := by
    by_cases h : val x i = val y i <;> simp [hit,h]
  simp only [e,←sum_mul,row]
#print axioms crossing
end KleinSwap.Subfamily
namespace KleinSwap.Subfamily
open Finset
variable {q : ℕ} [NeZero q]
noncomputable def dev (i : ℕ) (x y : Line q) := (q:ℝ) * hit i x y - 1
noncomputable def degDev (S : Finset ℕ) (V : Finset (Line q)) (x : Line q) :=
  ∑ i ∈ S, ∑ y ∈ V, dev i x y

theorem dotDev (prime : q.Prime) {i j : ℕ} (hi : i < q) (hj : j < q)
    (y z : Line q) :
    ∑ x, dev i x y * dev j x z = if i=j then (q:ℝ)^2 * dev i y z else 0 := by
  have e (x : Line q) : dev i x y * dev j x z = (q:ℝ)^2*(hit i x y * hit j x z) -
      q*hit i x y - q*hit j x z + 1 := by unfold dev; ring
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,row,sum_const,card_univ,
    Line,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  by_cases ne : i=j
  · subst j
    rw [self]
    simp [dev]
    ring
  · rw [crossing prime hi hj ne,ite_eq_right ne]
    ring

theorem squareDev (prime : q.Prime) (S : Finset ℕ) (V : Finset (Line q))
    (small : ∀ i ∈ S, i < q) :
    ∑ x, (degDev S V x)^2 = (q:ℝ)^2 * ∑ y ∈ V, degDev S V y := by
  have mix (i : ℕ) (hi : i ∈ S) (y : Line q) :
      ∑ x, dev i x y * degDev S V x = (q:ℝ)^2 * ∑ z ∈ V, dev i y z := by
    simp only [degDev,mul_sum]
    rw [sum_comm]
    rw [sum_eq_single_of_mem i hi]
    · rw [sum_comm]
      exact sum_congr rfl (fun z _ => by rw [dotDev prime (small i hi) (small i hi),ite_eq_left rfl])
    · intro j hj ne
      rw [sum_comm]
      exact sum_eq_zero fun z _ => by rw [dotDev prime (small i hi) (small j hj),ite_eq_right (Ne.symm ne)]
  have expand (x : Line q) :
      (degDev S V x)^2 = ∑ i ∈ S, ∑ y ∈ V, dev i x y * degDev S V x := by
    simp only [←sum_mul]; exact pow_two _
  simp_rw [expand]
  rw [sum_comm]
  conv_rhs => unfold degDev; rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun y _ => mix i hi y)

theorem variance (prime : q.Prime) (S : Finset ℕ) (V : Finset (Line q))
    (small : ∀ i ∈ S, i < q) :
    ∑ x, (degDev S V x)^2 ≤ (q:ℝ)^4 * V.card := by
  have h := sum_nonneg (s:=V) fun y _ => sq_nonneg (degDev S V y - (q:ℝ)^2)
  have e (x : Line q) : (degDev S V x - (q:ℝ)^2)^2 =
      (degDev S V x)^2 - 2*q^2 * degDev S V x + (q:ℝ)^4 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  have le : ∑ y ∈ V, (degDev S V y)^2 ≤ ∑ x, (degDev S V x)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  linarith only [le,h,squareDev prime S V small]
#print axioms variance
end KleinSwap.Subfamily
namespace KleinSwap.Subfamily
open Finset
variable {q : ℕ} [NeZero q]
open scoped Classical

def MeetsAt (S : Finset ℕ) (x y : Line q) := x ≠ y ∧ ∃ i ∈ S, val x i = val y i
noncomputable def friends (S : Finset ℕ) (x : Line q) (V : Finset (Line q)) :=
  V.filter (MeetsAt S x)
noncomputable def bad (S : Finset ℕ) (V : Finset (Line q)) (γ : ℝ) :=
  univ.filter fun x => ((friends S x V).card : ℝ) < γ * V.card / 4

theorem countHits (prime : q.Prime) (S : Finset ℕ) (V : Finset (Line q))
    (small : ∀ i ∈ S, i < q) (x : Line q) :
    ∑ i ∈ S, ∑ y ∈ V, hit i x y ≤ ((friends S x V).card:ℝ) + S.card := by
  have elem (y : Line q) :
      ∑ i ∈ S, hit i x y ≤ (if MeetsAt S x y then (1:ℝ) else 0) +
        (if x = y then (S.card:ℝ) else 0) := by
    by_cases e : x = y
    · subst y; simp [hit,MeetsAt]
    have one : (S.filter fun i => val x i = val y i).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨u,a⟩ := mem_filter.mp hi
      obtain ⟨v,b⟩ := mem_filter.mp hj
      exact of_not_not fun ne => e (uniqueLine prime (small i u) (small j v) ne a b)
    rw [ite_eq_right e,add_zero]
    by_cases m : MeetsAt S x y
    · rw [ite_eq_left m]
      simp only [hit,sum_boole]
      exact_mod_cast one
    · rw [ite_eq_right m]
      exact (sum_eq_zero (fun i hi => ite_eq_right (fun h => m ⟨e,i,hi,h⟩))).le
  rw [sum_comm]
  have h := sum_le_sum (s:=V) fun y _ => elem y
  rw [sum_add_distrib,sum_ite_eq,sum_boole] at h
  apply h.trans
  unfold friends
  split <;> simp

theorem badFew (prime : q.Prime) (S : Finset ℕ) (V : Finset (Line q))
    (small : ∀ i ∈ S, i < q) (γ : ℝ) (gp : 0 < γ) (g1 : γ ≤ 1)
    (size : (S.card:ℝ) = γ*q) (many : 6*(q:ℝ) < γ*V.card) :
    γ * (bad S V γ).card < 2*(q:ℝ) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast prime.pos
  have big : 4*(q:ℝ) ≤ V.card := by
    linarith [mul_le_mul_of_nonneg_right g1 (show 0 ≤ (V.card:ℝ) by positivity)]
  have vp : 0 < (V.card:ℝ) := by linarith
  let a := γ*q*V.card/2
  have ap : 0 < a := by unfold a; positivity
  have low (x : Line q) (hx : x ∈ bad S V γ) : a^2 ≤ (degDev S V x)^2 := by
    have e : degDev S V x = q*(∑ i ∈ S, ∑ y ∈ V, hit i x y) - (S.card:ℝ)*V.card := by
      simp [degDev,dev,sum_sub_distrib,←mul_sum]
    have f := mul_le_mul_of_nonneg_left (countHits prime S V small x) qp.le
    have g := mul_lt_mul_of_pos_left (mem_filter.mp hx).2 qp
    rw [size] at f e
    have h : a ≤ -degDev S V x := by
      unfold a
      linarith only [e,f,g,mul_le_mul_of_nonneg_left big (show 0 ≤ γ*q by positivity)]
    simpa only [even_two.neg_pow] using (pow_le_pow_left₀ ap.le h 2)
  have le := (sum_le_sum low).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans (variance prime S V small))
  rw [sum_const,nsmul_eq_mul] at le
  unfold a at le
  by_contra! no
  have left := mul_le_mul_of_nonneg_right no (show 0 ≤ (γ*V.card) by positivity)
  have right := mul_lt_mul_of_pos_left many (show 0 < 2*(q:ℝ) by positivity)
  have gt : 12*(q:ℝ)^2 < γ*(bad S V γ).card*(γ*V.card) := by linarith only [left,right]
  have b := mul_lt_mul_of_pos_right gt (show 0 < (q:ℝ)^2 * V.card by positivity)
  linarith only [b,le,show 0 < (q:ℝ)^4 * V.card by positivity]

#print axioms badFew
end KleinSwap.Subfamily
namespace KleinSwap.Subfamily
open Finset
variable {q : ℕ} [NeZero q]
open scoped Classical

theorem fourLines (prime : q.Prime) (L : Finset (Line q))
    (S : Fin 3 → Finset ℕ)
    (small : ∀ j, ∀ i ∈ S j, i < q) (γ : ℝ) (gp : 0 < γ) (g1 : γ ≤ 1)
    (size : ∀ j, ((S j).card:ℝ) = γ*q)
    (large : 100*q/γ^3 < (L.card:ℝ)) :
    ∃ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, ∃ t ∈ L,
      MeetsAt (S 0) x y ∧ MeetsAt (S 0) z t ∧ MeetsAt (S 1) x z ∧
      MeetsAt (S 1) y t ∧ MeetsAt (S 2) x t ∧ MeetsAt (S 2) y z := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast prime.pos
  have list (U : Finset (Line q)) (j : Fin 3) (h : 6*(q:ℝ) < γ*U.card) :=
    badFew prime (S j) U (small j) γ gp g1 (size j) h
  have pop (T X Y Z : Finset (Line q)) (ht : 6*(q:ℝ) < γ*T.card)
      (hx : γ*X.card < 2*(q:ℝ)) (hy : γ*Y.card < 2*(q:ℝ)) (hz : γ*Z.card < 2*(q:ℝ)) :
      ∃ x ∈ T, x ∉ X ∧ x ∉ Y ∧ x ∉ Z := by
    have le (u v : Finset (Line q)) : ((u ∪ v).card:ℝ) ≤ u.card + (v.card:ℝ) :=
      by exact_mod_cast card_union_le u v
    have h : ((X ∪ Y ∪ Z).card:ℝ) < T.card := by
      apply lt_of_mul_lt_mul_left _ gp.le
      linarith only [hx,hy,hz,ht,mul_le_mul_of_nonneg_left (le (X ∪ Y) Z) gp.le,
        mul_le_mul_of_nonneg_left (le X Y) gp.le]
    obtain ⟨x,m,a⟩ := exists_mem_notMem_of_card_lt_card
      (by exact_mod_cast h : (X ∪ Y ∪ Z).card < T.card)
    exact ⟨x,m,by simp only [mem_union,not_or] at a; exact ⟨a.1.1,a.1.2,a.2⟩⟩
  have grow (j : Fin 3) (U : Finset (Line q)) (x : Line q) (h : x ∉ bad (S j) U γ) :
      γ*U.card ≤ 4*((friends (S j) x U).card:ℝ) := by
    have e : γ*U.card/4 ≤ ((friends (S j) x U).card:ℝ) :=
      le_of_not_gt (fun a => h (mem_filter.mpr ⟨mem_univ _,a⟩))
    linarith
  have big := (div_lt_iff₀ (pow_pos gp 3)).mp large
  have e1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ γ*(L.card:ℝ) by positivity)
  have e2 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ γ^2*(L.card:ℝ) by positivity)
  have big0 : 6*(q:ℝ) < γ*L.card := by linarith only [big,e1,e2,qp]
  obtain ⟨x,hx,ab,ac,ad⟩ := pop L _ _ _ big0 (list L 0 big0) (list L 1 big0) (list L 2 big0)
  let B := friends (S 0) x L
  let C := friends (S 1) x L
  let D := friends (S 2) x L
  have large1 (U : Finset (Line q)) (h : γ*L.card ≤ 4*(U.card:ℝ)) :
      6*(q:ℝ) < γ*U.card := by
    linarith only [big,e2,qp,mul_le_mul_of_nonneg_left h gp.le]
  have bc := grow 1 L x ac
  have bd := grow 2 L x ad
  have b1 : 6*(q:ℝ) < γ*B.card := large1 _ (grow 0 L x ab)
  have c1 : 6*(q:ℝ) < γ*C.card := large1 _ bc
  have d1 : 6*(q:ℝ) < γ*D.card := large1 _ bd
  obtain ⟨y,hy,cy,dy,_⟩ := pop B _ _ _ b1 (list C 2 c1) (list D 1 d1) (list D 1 d1)
  let E := friends (S 2) y C
  let F := friends (S 1) y D
  have large2 (U V : Finset (Line q)) (u : γ*L.card ≤ 4*(U.card:ℝ))
      (v : γ*U.card ≤ 4*(V.card:ℝ)) : 6*(q:ℝ) < γ*V.card := by
    linarith only [big,qp,mul_le_mul_of_nonneg_left u (sq_nonneg γ),
      mul_le_mul_of_nonneg_left v gp.le]
  have e : 6*(q:ℝ) < γ*E.card := large2 C _ bc (grow 2 C y cy)
  have f : 6*(q:ℝ) < γ*F.card := large2 D _ bd (grow 1 D y dy)
  obtain ⟨z,hz,zt,_⟩ := pop E _ _ _ e (list F 0 f) (list F 0 f) (list F 0 f)
  have a := grow 0 F z zt
  have nz : 0 < ((friends (S 0) z F).card:ℝ) := by linarith
  obtain ⟨t,ht⟩ := card_pos.mp (by exact_mod_cast nz : 0 < (friends (S 0) z F).card)
  simp only [E,F,B,C,D,friends,mem_filter] at hy hz ht
  exact ⟨x,hx,y,hy.1,z,hz.1.1,t,ht.1.1.1,hy.2,ht.2,hz.1.2,ht.1.2,ht.1.1.2,hz.2⟩
#print axioms fourLines
end KleinSwap.Subfamily
namespace KleinSwap.Subfamily
open Finset
open scoped Classical
variable {q k : ℕ} [NeZero q] {V : Type}
def layers (k : ℕ) (j : Fin 3) := Ico (j.val*(k/3)) ((j.val+1)*(k/3))
theorem layerBound {i : ℕ} {j : Fin 3} (h : i ∈ layers k j) : i < k := by
  have hj := j.isLt
  have e := (mem_Ico.mp h).2
  have upper := Nat.mul_le_mul_right (k/3) (show j.val+1 ≤ 3 by omega)
  omega
theorem layersCard (k : ℕ) (j : Fin 3) : (layers k j).card = k/3 := by
  rw [layers,Nat.card_Ico,Nat.add_mul,one_mul]
  omega
theorem picked {i j t k : ℕ} (a : i < j) (b : j < t) (d : t < k) :
    [i,j,t].Sublist (List.range k) := by
  have app {l : List ℕ} {m n : ℕ} (h : l.Sublist (List.range m)) (mn : m ≤ n) :
      (l ++ [n]).Sublist (List.range (n+1)) := by
    rw [List.range_succ]
    exact (h.trans (List.range_sublist.mpr mn)).append (.refl _)
  have one : [i].Sublist (List.range (i+1)) := by
    rw [List.range_succ]; exact List.sublist_append_right _ _
  exact (app (app one a) b).trans (List.range_sublist.mpr d)

variable (φ : ℕ → ZMod q → V)
def node (x : Line q) (i : ℕ) : V := φ i (val x i)
def arc (x : Line q) (i : ℕ) : Edge V := (node φ x i,node φ x (i+1))
def route (k : ℕ) (x : Line q) : Route V := (List.range k).map (arc φ x)
def Grid (k : ℕ) : Prop :=
  ∀ i j, i ≤ k → j ≤ k → ∀ a b, φ i a = φ j b → i=j ∧ a=b
noncomputable def windows (k : ℕ) (x : Line q) (j : Fin 3) :=
  (layers k j).image (node φ x)

theorem noCopy {G : V → V → Prop} {w : Edge V → ℝ}
    (prime : q.Prime) (kq : k < q) (inj : Grid φ k) (L : Finset (Line q))
    (unique : ∀ x ∈ L, Unique G w (node φ x 0) (node φ x k) (route φ k x)) :
    ¬ WindowPattern (windows φ k) L := by
  let see := fun x v => ∃ i, i < k ∧ node φ x i = v
  let next := fun (x : Line q) (v : V) => if h : see x v then node φ x (h.choose+1) else v
  have own (x : Line q) (i : ℕ) (hi : i < k) : see x (node φ x i) := ⟨i,hi,rfl⟩
  have formula (x : Line q) (i : ℕ) (hi : i < k) :
      next x (node φ x i) = node φ x (i+1) := by
    have h := own x i hi
    have eq := (inj _ _ h.choose_spec.1.le hi.le _ _ h.choose_spec.2).1
    unfold next
    rw [dite_eq_left h,eq]
  let P : Claims G w L.toList := {
    src := fun x => node φ x 0
    dst := fun x => node φ x k
    path := route φ k
    unique := fun x h => unique x (mem_toList.mp h)
    owns := fun x v => decide (see x v)
    nextV := next
    occurs := by
      intro x _ v h
      obtain ⟨i,hi,rfl⟩ := of_decide_eq_true h
      rw [formula _ _ hi]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    separate := by
      intro x _ y _ v hx hy eq
      obtain ⟨i,hi,rfl⟩ := of_decide_eq_true hx
      obtain ⟨j,hj,e⟩ := of_decide_eq_true hy
      have ji := (inj _ _ hj.le hi.le _ _ e).1
      subst j
      rw [formula _ _ hi,←e, formula _ _ hj] at eq
      exact uniqueLine prime (show i < q by omega) (show i+1 < q by omega) (by omega)
        (inj _ _ hi.le hj.le _ _ e.symm).2 (inj _ _ hi hj _ _ eq).2 }
  apply noWindowPattern P (windows φ k) L (fun _ => mem_toList.mpr)
  · intro x _ v hv
    obtain ⟨i,h,rfl⟩ := mem_image.mp hv
    exact decide_eq_true (own x i (layerBound h))
  · intro x hx u hu v hv z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    have ij : i < j := lt_of_lt_of_le (mem_Ico.mp hi).2 (mem_Ico.mp hj).1
    have jl : j < l := lt_of_lt_of_le (mem_Ico.mp hj).2 (mem_Ico.mp hl).1
    dsimp only [P]
    rw [formula _ _ (layerBound hi)]
    exact selectedWalk (unique _ hx).1 ((picked ij jl (layerBound hl)).map (arc φ x))

#print axioms noCopy
end KleinSwap.Subfamily
namespace KleinSwap.Subfamily
open Finset
open scoped Classical
variable {q k : ℕ} [NeZero q] {V : Type}

theorem theoremEightUpper (φ : ℕ → ZMod q → V) {G : V → V → Prop} {w : Edge V → ℝ}
    (prime : q.Prime) (hk : 3 ≤ k) (kq : k < q)
    (inj : Grid φ k) (L : Finset (Line q))
    (unique : ∀ x ∈ L, Unique G w (node φ x 0) (node φ x k) (route φ k x)) :
    (L.card:ℝ) ≤ 100*q / (((k/3:ℕ):ℝ) / q)^3 := by
  by_contra! h
  have qp : (0:ℝ) < q := by exact_mod_cast prime.pos
  let γ := ((k/3:ℕ):ℝ)/q
  have gp : 0 < γ := div_pos (by exact_mod_cast Nat.div_pos hk (by decide : 0 < 3)) qp
  have gu : γ ≤ 1 := (div_le_one qp).mpr (by exact_mod_cast (show k/3 ≤ q by omega))
  have small (j) (i) (m : i ∈ layers k j) : i < q := (layerBound m).trans kq
  have size (j) : ((layers k j).card:ℝ) = γ*q := by
    rw [layersCard]; exact (div_mul_cancel₀ _ qp.ne').symm
  obtain ⟨x,hx,y,hy,z,hz,t,ht,xy,zt,xz,yt,xt,yz⟩ :=
    fourLines prime L (layers k) small γ gp gu size h
  have meet {a b : Line q} {j} (e : MeetsAt (layers k j) a b) :
      ∃ v, v ∈ windows φ k a j ∧ v ∈ windows φ k b j := by
    obtain ⟨i,m,g⟩ := e.2
    exact ⟨_,mem_image.mpr ⟨i,m,rfl⟩,mem_image.mpr ⟨i,m,congrArg (φ i) g.symm⟩⟩
  exact noCopy φ prime kq inj L unique
    ⟨x,hx,y,hy,z,hz,t,ht,xy.1,xz.1,xt.1,yz.1,yt.1,zt.1,
      meet xy,meet zt,meet xz,meet yt,meet xt,meet yz⟩
#print axioms theoremEightUpper
end KleinSwap.Subfamily
namespace KleinSwap.Subfamily
open Finset
open scoped Classical
variable {q k : ℕ} [NeZero q] {V : Type}
variable (φ : ℕ → ZMod q → V)

def rung (k : ℕ) (e : Edge V) :=
  ∃ i < k, ∃ b, e = (φ i b,φ (i+1) b) ∨ e = (φ (i+1) b,φ i b)

noncomputable def price (k : ℕ) (e : Edge V) : ℝ :=
  if rung φ k e then 1 else (k:ℝ)+1

theorem symmetricPrice (k : ℕ) (x y : V) : price φ k (x,y) = price φ k (y,x) := by
  have flip (a b : V) : rung φ k (a,b) → rung φ k (b,a) := by
    rintro ⟨j,h,c,e|e⟩
    · exact ⟨j,h,c,.inr (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)⟩
    · exact ⟨j,h,c,.inl (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)⟩
  simp only [price,show rung φ k (x,y) ↔ rung φ k (y,x) from ⟨flip _ _,flip _ _⟩]

theorem nonnegPrice (k : ℕ) (e : Edge V) : 0 < price φ k e := by
  unfold price; split <;> positivity

theorem posRoute (k : ℕ) (p : Route V) : 0 ≤ cost (price φ k) p := by
  induction p with
  | nil => simp [cost]
  | cons a p ih => exact add_nonneg (nonnegPrice φ k a).le ih

theorem moveStep (a : ZMod q) (i : ℕ) :
    arc φ (a,0) i = (φ i a,φ (i+1) a) := by simp [arc,node,val]

theorem horizontal {G : V → V → Prop} (can : ∀ i < k, ∀ a, G (φ i a) (φ (i+1) a))
    (a : ZMod q) (i m : ℕ) (endpt : i+m=k) :
    let p := (List.range' i m).map (arc φ (a,0))
    Walk G (φ i a) (φ k a) p ∧ cost (price φ k) p = (m:ℝ) := by
  induction m generalizing i with
  | zero =>
    simp only [Nat.add_zero] at endpt
    subst i
    exact ⟨.nil _,by simp [cost]⟩
  | succ m ih =>
    dsimp only
    rw [List.range'_succ,List.map_cons,moveStep]
    obtain ⟨p,c⟩ := ih (i+1) (by omega)
    have ok : price φ k (φ i a,φ (i+1) a) = 1 :=
      ite_eq_left (show rung φ k (φ i a,φ (i+1) a) from ⟨i,by omega,a,.inl rfl⟩)
    refine ⟨.step (can i (by omega) a) p,?_⟩
    simp only [cost,List.map_cons,List.sum_cons,ok,Nat.cast_succ] at c ⊢
    linarith

theorem reachCost {G : V → V → Prop} (inj : Grid φ k) (a : ZMod q)
    (p : Route V) (i : ℕ) (hi : i ≤ k) (walk : Walk G (φ i a) (φ k a) p) :
    (k:ℝ) ≤ i + cost (price φ k) p ∧
      ((k:ℝ) = i + cost (price φ k) p →
       p = (List.range' i (k-i)).map (arc φ (a,0))) := by
  induction p generalizing i with
  | nil =>
    have same {x y : V} (g : Walk G x y []) : x=y := by cases g; rfl
    have e := (inj _ _ hi le_rfl _ _ (same walk)).1
    subst i
    simp [cost]
  | cons e p ih =>
    obtain ⟨u,rfl,tail⟩ : ∃ u, e = (φ i a,u) ∧ Walk G u (φ k a) p := by
      have front {s t : V} {l : Route V} {e : Edge V} (w : Walk G s t (e::l)) : ∃ u, e = (s,u) ∧ Walk G u t l := by
        cases w with | step _ h => exact ⟨_,rfl,h⟩
      exact front walk
    have recost : cost (price φ k) ((φ i a,u)::p) =
        price φ k (φ i a,u) + cost (price φ k) p := by simp [cost]
    rw [recost]
    unfold price at recost
    by_cases h : rung φ k (φ i a,u)
    · rw [show price φ k (φ i a,u) = 1 from ite_eq_left h]
      obtain ⟨j,hj,b,g|g⟩ := h
      · obtain ⟨rfl,rfl⟩ := inj i j hi hj.le a b (Prod.mk.inj g).1
        have eq := (Prod.mk.inj g).2
        subst u
        obtain ⟨le,uniq⟩ := ih (i+1) hj tail
        rw [Nat.cast_add,Nat.cast_one] at le uniq
        refine ⟨by linarith,fun e => ?_⟩
        rw [show k-i = k-(i+1)+1 by omega,List.range'_succ,List.map_cons,moveStep]
        exact congrArg _ (uniq (by linarith))
      · obtain ⟨eq,rfl⟩ := inj i (j+1) hi hj a b (Prod.mk.inj g).1
        have ew := (Prod.mk.inj g).2
        subst u
        have le := (ih j hj.le tail).1
        rw [eq,Nat.cast_add,Nat.cast_one]
        exact ⟨by linarith,fun e => by linarith⟩
    · rw [show price φ k (φ i a,u) = k+1 from ite_eq_right h]
      have g := posRoute φ k p
      have i0 : 0 ≤ (i:ℝ) := by positivity
      exact ⟨by linarith,fun e => by linarith⟩

theorem theoremEightLower {G : V → V → Prop} (inj : Grid φ k)
    (can : ∀ i < k, ∀ a, G (φ i a) (φ (i+1) a)) :
    ∃ (L : Finset (Line q)) (w : Edge V → ℝ), L.card = q ∧
      (∀ e, 0 < w e) ∧ (∀ x y, w (x,y) = w (y,x)) ∧
      ∀ x ∈ L, Unique G w (node φ x 0) (node φ x k) (route φ k x) := by
  let f := fun a : ZMod q => (a,(0:ZMod q))
  have inj' : Function.Injective f := fun a b e => (Prod.mk.inj e).1
  refine ⟨univ.image f,price φ k,by rw [card_image_of_injective _ inj',card_univ,ZMod.card],
    nonnegPrice _ _,symmetricPrice _ _,?_⟩
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  simp only [node,val,f,mul_zero,add_zero,route,List.range_eq_range']
  obtain ⟨walk,c⟩ := horizontal φ can a 0 k (by omega)
  refine ⟨walk,fun p hp ne => ?_⟩
  obtain ⟨low,eq⟩ := reachCost φ inj a p 0 (by omega) hp
  simp only [Nat.cast_zero,zero_add,Nat.sub_zero] at low eq
  rw [c]
  exact lt_of_le_of_ne low (fun h => ne (eq h).symm)
#print axioms theoremEightLower
end KleinSwap.Subfamily
