import KleinWindows
import KleinSupport

namespace KleinSwap.Count
open KleinSwap.Support Finset
variable {I : Type} [Fintype I]

abbrev Kernel (I : Type) := I → I → ℝ
def Box (f : I → ℝ) := ∀ i, 0 ≤ f i ∧ f i ≤ 1
def UnitK (A : Kernel I) := ∀ x y, 0 ≤ A x y ∧ A x y ≤ 1

noncomputable def event (S : Set I) (x : I) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

def Cut (m : I → ℝ) (V W : Kernel I) (ε : ℝ) :=
  ∀ S T : Set I, pair m (fun x y => event S x * event T y * (V x y - W x y)) ≤ ε

theorem meanSub (m f g : I → ℝ) :
    mean m (fun x => f x - g x) = mean m f - mean m g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem meanAdd (m f g : I → ℝ) :
    mean m (fun x => f x + g x) = mean m f + mean m g := by
  simp [mean,mul_add,sum_add_distrib]

theorem meanConst {m : I → ℝ} (mass : ∑ i, m i = 1) (c : ℝ) :
    mean m (fun _ => c) = c := by rw [mean,← sum_mul,mass,one_mul]

theorem maximize {m f : I → ℝ} (pos : ∀ i, 0 ≤ m i) (hf : Box f) (g : I → ℝ) :
    ∃ S : Set I, mean m (fun i => f i * g i) ≤ mean m (fun i => event S i * g i) := by
  classical
  refine ⟨{i | 0 ≤ g i},mono pos ?_⟩
  intro i
  by_cases h : 0 ≤ g i
  · simpa [event,h] using mul_le_mul_of_nonneg_right (hf i).2 h
  · simpa [event,h] using mul_nonpos_of_nonneg_of_nonpos (hf i).1 (le_of_not_ge h)

theorem cutFunctions {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) {V W : Kernel I} {ε : ℝ}
    (test : Cut m V W ε) {f g : I → ℝ} (hf : Box f) (hg : Box g) :
    pair m (fun x y => f x * g y * (V x y - W x y)) ≤ ε := by
  let D := fun x y => V x y - W x y
  have row (p q : I → ℝ) (K : Kernel I) :
      pair m (fun x y => p x * q y * K x y) =
      mean m (fun x => p x * mean m (fun y => q y * K x y)) := by
    simp only [pair,mul_assoc,scale]
  have col (p q : I → ℝ) :
      pair m (fun x y => p x * q y * D x y) =
      mean m (fun y => q y * mean m (fun x => p x * D x y)) := by
    rw [commute]
    simp only [show ∀ x y, p x * q y = q y * p x from fun _ _ => mul_comm _ _]
    exact row q p (fun y x => D x y)
  obtain ⟨S,hs⟩ := maximize pos hf (fun x => mean m (fun y => g y * D x y))
  obtain ⟨T,ht⟩ := maximize pos hg (fun y => mean m (fun x => event S x * D x y))
  have h1 : pair m (fun x y => f x * g y * D x y) ≤
      pair m (fun x y => event S x * g y * D x y) := by rw [row,row]; exact hs
  have h2 : pair m (fun x y => event S x * g y * D x y) ≤
      pair m (fun x y => event S x * event T y * D x y) := by rw [col,col]; exact ht
  exact h1.trans (h2.trans (test S T))

noncomputable def quad (m : I → ℝ) (H : I → I → I → I → ℝ) :=
  mean m (fun x => mean m (fun y => mean m (fun z => mean m (fun t => H x y z t))))

theorem quad12 (m : I → ℝ) (H : I → I → I → I → ℝ) :
    quad m H = quad m (fun x y z t => H y x z t) :=
  commute m (fun x y => mean m (fun z => mean m (fun t => H x y z t)))

theorem quad23 (m : I → ℝ) (H : I → I → I → I → ℝ) :
    quad m H = quad m (fun x y z t => H x z y t) := by
  unfold quad
  apply congrArg (mean m)
  funext x
  exact commute m (fun y z => mean m (fun t => H x y z t))

theorem quad34 (m : I → ℝ) (H : I → I → I → I → ℝ) :
    quad m H = quad m (fun x y z t => H x y t z) := by
  unfold quad
  apply congrArg (mean m)
  funext x
  apply congrArg (mean m)
  funext y
  exact commute m (H x y)

noncomputable def Density (m : I → ℝ) (A B C D E F : Kernel I) :=
  quad m (fun x y z t => A x y * B z t * C x z * D y t * E x t * F y z)

theorem replaceLast {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {V W : Kernel I} {ε : ℝ} (test : Cut m V W ε)
    (p q : I → I → I → ℝ) (hp : ∀ a b, Box (p a b)) (hq : ∀ a b, Box (q a b)) :
    quad m (fun a b x y => p a b x * q a b y * V x y) ≤
      quad m (fun a b x y => p a b x * q a b y * W x y) + ε := by
  have h (a b : I) := cutFunctions pos test (hp a b) (hq a b)
  have upper := mono pos (fun a => mono pos (h a))
  simp only [meanConst mass,pair,mul_sub,meanSub] at upper
  unfold quad
  exact sub_le_iff_le_add'.mp upper

theorem prod01 {x y : ℝ} (a : 0 ≤ x ∧ x ≤ 1) (b : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x * y ∧ x*y ≤ 1 :=
  ⟨mul_nonneg a.1 b.1,(mul_le_of_le_one_right a.1 b.2).trans a.2⟩


theorem replaceA {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {V W : Kernel I} {ε : ℝ} (test : Cut m V W ε)
    {B C D E F : Kernel I}
    (hB : UnitK B) (hC : UnitK C) (hD : UnitK D) (hE : UnitK E) (hF : UnitK F) :
    Density m V B C D E F ≤ Density m W B C D E F + ε := by
  let p := fun x y z => B x y * C z x * E z y
  let q := fun x y t => D t y * F t x
  have orient (K : Kernel I) : Density m K B C D E F =
      quad m (fun x y z t => p x y z * q x y t * K z t) := by
    unfold Density
    rw [quad23,quad34,quad12,quad23]
    apply congrArg (quad m)
    funext x y z t
    unfold p q
    ring
  rw [orient,orient]
  exact replaceLast pos mass test p q
    (fun x y z => (prod01 (prod01 (hB x y) (hC z x)) (hE z y)))
    (fun x y t => (prod01 (hD t y) (hF t x)))

theorem replaceB {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {V W : Kernel I} {ε : ℝ} (test : Cut m V W ε)
    {A  C D E F : Kernel I}
    (hA : UnitK A) (hC : UnitK C) (hD : UnitK D) (hE : UnitK E) (hF : UnitK F) :
    Density m A V C D E F ≤ Density m A W C D E F + ε := by
  let p := fun x y z => A x y * C x z * F y z
  let q := fun x y t => D y t * E x t
  have orient (K : Kernel I) : Density m A K C D E F =
      quad m (fun x y z t => p x y z * q x y t * K z t) := by
    unfold Density
    skip
    apply congrArg (quad m)
    funext x y z t
    unfold p q
    ring
  rw [orient,orient]
  exact replaceLast pos mass test p q
    (fun x y z => (prod01 (prod01 (hA x y) (hC x z)) (hF y z)))
    (fun x y t => (prod01 (hD y t) (hE x t)))

theorem replaceC {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {V W : Kernel I} {ε : ℝ} (test : Cut m V W ε)
    {A B  D E F : Kernel I}
    (hA : UnitK A) (hB : UnitK B) (hD : UnitK D) (hE : UnitK E) (hF : UnitK F) :
    Density m A B V D E F ≤ Density m A B W D E F + ε := by
  let p := fun x y z => A z x * D x y * E z y
  let q := fun x y t => B t y * F x t
  have orient (K : Kernel I) : Density m A B K D E F =
      quad m (fun x y z t => p x y z * q x y t * K z t) := by
    unfold Density
    rw [quad34,quad12,quad23]
    apply congrArg (quad m)
    funext x y z t
    unfold p q
    ring
  rw [orient,orient]
  exact replaceLast pos mass test p q
    (fun x y z => (prod01 (prod01 (hA z x) (hD x y)) (hE z y)))
    (fun x y t => (prod01 (hB t y) (hF x t)))

theorem replaceD {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {V W : Kernel I} {ε : ℝ} (test : Cut m V W ε)
    {A B C  E F : Kernel I}
    (hA : UnitK A) (hB : UnitK B) (hC : UnitK C) (hE : UnitK E) (hF : UnitK F) :
    Density m A B C V E F ≤ Density m A B C W E F + ε := by
  let p := fun x y z => A x z * C x y * F z y
  let q := fun x y t => B y t * E x t
  have orient (K : Kernel I) : Density m A B C K E F =
      quad m (fun x y z t => p x y z * q x y t * K z t) := by
    unfold Density
    rw [quad23]
    apply congrArg (quad m)
    funext x y z t
    unfold p q
    ring
  rw [orient,orient]
  exact replaceLast pos mass test p q
    (fun x y z => (prod01 (prod01 (hA x z) (hC x y)) (hF z y)))
    (fun x y t => (prod01 (hB y t) (hE x t)))

theorem replaceE {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {V W : Kernel I} {ε : ℝ} (test : Cut m V W ε)
    {A B C D  F : Kernel I}
    (hA : UnitK A) (hB : UnitK B) (hC : UnitK C) (hD : UnitK D) (hF : UnitK F) :
    Density m A B C D V F ≤ Density m A B C D W F + ε := by
  let p := fun x y z => A z x * C z y * F x y
  let q := fun x y t => B y t * D x t
  have orient (K : Kernel I) : Density m A B C D K F =
      quad m (fun x y z t => p x y z * q x y t * K z t) := by
    unfold Density
    rw [quad12,quad23]
    apply congrArg (quad m)
    funext x y z t
    unfold p q
    ring
  rw [orient,orient]
  exact replaceLast pos mass test p q
    (fun x y z => (prod01 (prod01 (hA z x) (hC z y)) (hF x y)))
    (fun x y t => (prod01 (hB y t) (hD x t)))

theorem replaceF {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {V W : Kernel I} {ε : ℝ} (test : Cut m V W ε)
    {A B C D E : Kernel I}
    (hA : UnitK A) (hB : UnitK B) (hC : UnitK C) (hD : UnitK D) (hE : UnitK E) :
    Density m A B C D E V ≤ Density m A B C D E W + ε := by
  let p := fun x y z => A x z * D z y * E x y
  let q := fun x y t => B t y * C x t
  have orient (K : Kernel I) : Density m A B C D E K =
      quad m (fun x y z t => p x y z * q x y t * K z t) := by
    unfold Density
    rw [quad34,quad23]
    apply congrArg (quad m)
    funext x y z t
    unfold p q
    ring
  rw [orient,orient]
  exact replaceLast pos mass test p q
    (fun x y z => (prod01 (prod01 (hA x z) (hD z y)) (hE x y)))
    (fun x y t => (prod01 (hB t y) (hC x t)))


theorem sixEdges {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {X Y Z A B C : Kernel I} {ε : ℝ}
    (hx : UnitK X) (hy : UnitK Y) (hz : UnitK Z)
    (ha : UnitK A) (hb : UnitK B) (hc : UnitK C)
    (a : Cut m X A ε) (b : Cut m Y B ε) (c : Cut m Z C ε) :
    Density m X X Y Y Z Z ≤ Density m A A B B C C + 6*ε := by
  linarith only [replaceA pos mass a hx hy hy hz hz,replaceB pos mass a ha hy hy hz hz,
    replaceC pos mass b ha ha hy hz hz,replaceD pos mass b ha ha hb hz hz,
    replaceE pos mass c ha ha hb hb hz,replaceF pos mass c ha ha hb hb hc]

variable {α κ : Type}

noncomputable def collide [DecidableEq α] (label : I → α) (x y : I) : ℝ :=
  if label x = label y then 1 else 0

def Four (label : I → α) (A B C : Kernel I) :=
  ∃ x y z t, label x ≠ label y ∧ label x ≠ label z ∧ label x ≠ label t ∧
    label y ≠ label z ∧ label y ≠ label t ∧ label z ≠ label t ∧
    0 < A x y ∧ 0 < A z t ∧ 0 < B x z ∧ 0 < B y t ∧ 0 < C x t ∧ 0 < C y z

theorem collision [DecidableEq α] {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {label : I → α} {s : ℝ} (fibers : ∀ x, mean m (collide label x) = 1/s)
    {A B C : Kernel I} (ha : UnitK A) (hb : UnitK B) (hc : UnitK C)
    (no : ¬ Four label A B C) : Density m A A B B C C ≤ 6/s := by
  let d := collide label
  have nn (x y : I) : 0 ≤ d x y := by unfold d collide; split <;> norm_num
  have cell (x y z t : I) :
      A x y * A z t * B x z * B y t * C x t * C y z ≤
        d x y + d x z + d x t + d y z + d y t + d z t := by
    have box := prod01 (prod01 (prod01 (prod01 (prod01 (ha x y) (ha z t))
      (hb x z)) (hb y t)) (hc x t)) (hc y z)
    by_contra! h
    have ns := nn x y
    have nt := nn x z
    have nu := nn x t
    have nv := nn y z
    have nw := nn y t
    have nz := nn z t
    have high := box.2
    have ne (a b : I) (h1 : d a b < 1) : label a ≠ label b := by
      intro eq
      simp [d,collide,eq] at h1
    have pn : A x y * A z t * B x z * B y t * C x t * C y z ≠ 0 := by linarith
    simp only [mul_ne_zero_iff] at pn
    obtain ⟨⟨⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,p5⟩,p6⟩ := pn
    apply no
    exact ⟨x,y,z,t,ne x y (by linarith),ne x z (by linarith),ne x t (by linarith),
      ne y z (by linarith),ne y t (by linarith),ne z t (by linarith),
      lt_of_le_of_ne (ha x y).1 (Ne.symm p1),lt_of_le_of_ne (ha z t).1 (Ne.symm p2),
      lt_of_le_of_ne (hb x z).1 (Ne.symm p3),lt_of_le_of_ne (hb y t).1 (Ne.symm p4),
      lt_of_le_of_ne (hc x t).1 (Ne.symm p5),lt_of_le_of_ne (hc y z).1 (Ne.symm p6)⟩
  have h := mono pos (fun x => mono pos (fun y => mono pos (fun z => mono pos (cell x y z))))
  refine h.trans ?_
  simp only [d,meanAdd,meanConst mass,fibers]
  exact le_of_eq (by ring)

theorem sizeBound [DecidableEq α] {m : I → ℝ} (pos : ∀ i, 0 ≤ m i) (mass : ∑ i, m i = 1)
    {label : I → α} {s : ℝ} (hs : 0 < s) (fibers : ∀ x, mean m (collide label x) = 1/s)
    {X Y Z A B C : Kernel I} {t : ℝ} (ht : 0 < t)
    (hx : UnitK X) (hy : UnitK Y) (hz : UnitK Z)
    (ha : UnitK A) (hb : UnitK B) (hc : UnitK C)
    (a : Cut m X A (t/12)) (b : Cut m Y B (t/12)) (c : Cut m Z C (t/12))
    (dense : t ≤ Density m X X Y Y Z Z)
    (no : ¬ Four label A B C) : s ≤ 12/t := by
  have h := sixEdges pos mass hx hy hz ha hb hc a b c
  have k := collision pos mass fibers ha hb hc no
  have z : t/2 ≤ 6/s := by linarith
  apply (le_div_iff₀ ht).mpr
  linarith only [(le_div_iff₀ hs).mp z]

theorem noFour {label : I → α} {W : α → Fin 3 → Finset κ} {L : Finset α}
    (incl : ∀ x, label x ∈ L) {A B C : Kernel I}
    (a : ∀ x y, 0 < A x y → ∃ v, v ∈ W (label x) 0 ∧ v ∈ W (label y) 0)
    (b : ∀ x y, 0 < B x y → ∃ v, v ∈ W (label x) 1 ∧ v ∈ W (label y) 1)
    (c : ∀ x y, 0 < C x y → ∃ v, v ∈ W (label x) 2 ∧ v ∈ W (label y) 2)
    (no : ¬ WindowPattern W L) : ¬ Four label A B C := by
  rintro ⟨x,y,z,t,xy,xz,xt,yz,yt,zt,aa,ab,ba,bb,ca,cb⟩
  exact no ⟨label x,incl x,label y,incl y,label z,incl z,label t,incl t,
    xy,xz,xt,yz,yt,zt,a x y aa,a z t ab,b x z ba,b y t bb,c x t ca,c y z cb⟩

#print axioms sixEdges
#print axioms collision
#print axioms sizeBound
#print axioms noFour
end KleinSwap.Count
