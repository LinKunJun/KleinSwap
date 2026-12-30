import EntropyStrict
namespace KleinSwap.Entropy
open BitScale Finset
variable {V : Type} [DecidableEq V]

def full (x y : V) := x ≠ y
def direct (x y : V) : Route V := if x=y then [] else [(x,y)]
def via (x h y : V) : Route V := [(x,h),(h,y)]

theorem lengthBound {w : Edge V → ℝ} {l : ℝ} (base : ∀ e, l ≤ w e) (p : Route V) :
    (p.length:ℝ)*l ≤ cost w p := by
  induction p with
  | nil => simp [cost]
  | cons x p ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith [base x]

theorem priceCheck {w : Edge V → ℝ} {x y : V} {p : Route V} {l : ℝ} {strict : Bool}
    (base : ∀ e, l ≤ w e) (lp : 0 < l) (size : cost w p < 3*l)
    (path : Walk full x y p)
    (nil : x=y → p=[])
    (one : x ≠ y → cost w p ≤ w (x,y) ∧ (strict → p ≠ [(x,y)] → cost w p < w (x,y)))
    (two : ∀ a, full x a → full a y → cost w p ≤ w (x,a)+w (a,y) ∧
      (strict → p ≠ via x a y → cost w p < w (x,a)+w (a,y))) :
    Meets strict full w x y p := by
  have test (q : Route V) (h : Walk full x y q) :
      cost w p ≤ cost w q ∧ (strict → p ≠ q → cost w p < cost w q) := by
    cases h with
    | nil => simp [nil rfl]
    | @step _ a _ r e g =>
      cases g with
      | nil => simpa [cost] using one e
      | @step _ b _ tail f u =>
        cases u with
        | nil => simpa [cost,via] using two _ e f
        | @step _ c _ rest k _ =>
          have high := lengthBound base ((x,a)::(a,b)::(b,c)::rest)
          have len : (3:ℝ) ≤ (((x,a)::(a,b)::(b,c)::rest).length:ℝ) := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one];linarith [Nat.cast_nonneg (α:=ℝ) rest.length]
          have lt := size.trans_le ((mul_le_mul_of_nonneg_right len lp.le).trans high)
          exact ⟨lt.le,fun _ _ => lt⟩
  cases strict
  · exact (show Optimal full w x y p from ⟨path,fun q h => (test q h).1⟩)
  · exact (show Unique full w x y p from ⟨path,fun q h => (test q h).2 rfl⟩)

def starPrice (o : V) (f : V → V → Bool) (e : Edge V) : ℝ :=
  if e.1=o ∨ e.2=o then 2 else if f e.1 e.2 then 5 else 3

def starPath (o : V) (f : V → V → Bool) (x y : V) : Route V :=
  if x=y then [] else if x=o ∨ y=o then [(x,y)] else
    if f x y then via x o y else [(x,y)]

theorem starStrict (o : V) (f : V → V → Bool) :
    ∀ x y, Unique full (starPrice o f) x y (starPath o f x y) := by
  have base (e) : 2 ≤ starPrice o f e := by
    unfold starPrice
    split
    · norm_num
    · split <;> norm_num
  intro x y
  apply priceCheck (strict:=true) base (by norm_num)
  · by_cases e : x=y
    · simp [starPath,e,cost]
    · by_cases h : x=o ∨ y=o
      · simp [starPath,e,h,cost,starPrice]
      · cases a : f x y <;> simp [starPath,e,h,cost,starPrice,via,a] <;> norm_num
  · unfold starPath
    split
    · rename_i h;subst y;exact .nil _
    · rename_i ne
      split
      · exact .step ne (.nil _)
      · rename_i diff
        simp only [not_or] at diff
        split
        · exact .step diff.1 (.step (Ne.symm diff.2) (.nil _))
        · exact .step ne (.nil _)
  · intro e; simp [starPath,e]
  · intro e
    by_cases h : x=o ∨ y=o
    · simp [starPath,e,h,cost]
    · cases g : f x y <;> simp [starPath,e,h,cost,starPrice,via,g] <;> norm_num
  · intro a _ _
    have low := add_le_add (base (x,a)) (base (a,y))
    by_cases e : x=y
    · have z : cost (starPrice o f) (starPath o f x y) = 0 := by simp [starPath,e,cost]
      refine ⟨by linarith,fun _ _ => by linarith⟩
    by_cases h : x=o ∨ y=o
    · have z : cost (starPrice o f) (starPath o f x y) = 2 := by simp [starPath,e,h,cost,starPrice]
      refine ⟨by linarith,fun _ _ => by linarith⟩
    cases g : f x y
    · have z : cost (starPrice o f) (starPath o f x y) = 3 := by simp [starPath,e,h,cost,starPrice,g]
      refine ⟨by linarith,fun _ _ => by linarith⟩
    · have z : cost (starPrice o f) (starPath o f x y) = 4 := by
        norm_num [starPath,e,h,cost,starPrice,g,via]
      refine ⟨by linarith,?_⟩
      intro _ ne
      have ao : a ≠ o := by intro eq;subst a;exact ne (by simp [starPath,e,h,g])
      obtain ⟨xo,yo⟩ := not_or.mp h
      rw [z]
      simp [starPrice,xo,yo,ao]
      split <;> split <;> norm_num
#print axioms starStrict
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset BitScale

abbrev StarV (m : ℕ) (R : Type) := Unit ⊕ Fin m ⊕ Fin m ⊕ R
def crossBits {m : ℕ} {R : Type} (a : Fin m → Fin m → Bool) : StarV m R → StarV m R → Bool
 | .inr (.inl i), .inr (.inr (.inl j)) => a i j
 | .inr (.inr (.inl j)), .inr (.inl i) => a i j
 | _,_ => false

def Reversible {V : Type} (P : Family V) := ∀ x y, P y x = (P x y).reverse.map Prod.swap

theorem strictLower (m : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    Fintype.card (StarV m R) = 1 + 2*m + Fintype.card R ∧
    ∃ A : Finset (Family (StarV m R)), A.card = 2^(m^2) ∧
      ∀ P ∈ A, Reversible P ∧ ∃ w : Edge (StarV m R) → ℝ, (∀ e, 0 < w e) ∧
        (∀ x y, w (x,y) = w (y,x)) ∧ ∀ x y, Unique full w x y (P x y) := by
  classical
  constructor
  · simp [StarV];omega
  let o : StarV m R := .inl ()
  let make := fun a : Fin m → Fin m → Bool => starPath o (crossBits a)
  have sym (a : Fin m → Fin m → Bool) (x y : StarV m R) : crossBits a x y = crossBits a y x := by
    rcases x with _|_|_|_ <;> rcases y with _|_|_|_ <;> rfl
  have inj : Function.Injective make := by
    intro a b eq
    funext i j
    have h := congrArg List.length (congrFun (congrFun eq (.inr (.inl i))) (.inr (.inr (.inl j))))
    cases f : a i j <;> cases g : b i j <;> simp [make,starPath,o,crossBits,via,f,g] at h ⊢
  refine ⟨univ.image make,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ]
    simp [Fintype.card_fun,←pow_mul,pow_two]
  · intro P h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    refine ⟨?_,starPrice o (crossBits a),?_,?_,?_⟩
    · intro x y
      by_cases e : x=y
      · subst y; simp [make,starPath]
      by_cases g : x=o ∨ y=o
      · simp [make,starPath,g,g.symm,e,Ne.symm e]
      have u : ¬(y=o ∨ x=o) := fun h => g h.symm
      cases f : crossBits a x y <;> simp [make,starPath,g,u,e,Ne.symm e,via,sym a y x,f]
    · intro e
      unfold starPrice
      split
      · norm_num
      · split <;> norm_num
    · intro x y
      simp only [starPrice,sym a y x]
      simp only [or_comm]
    · exact starStrict o (crossBits a)
#print axioms strictLower
end KleinSwap.Entropy
