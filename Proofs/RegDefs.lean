import AnalysisBounds

open Finset
namespace KleinSwap.Regularity
variable {α : Type} [DecidableEq α]
variable [Fintype α]

def Equi (P : α → Finset α) (k : ℕ) :=
  ∀ x, x ∈ P x ∧ (P x).card = k ∧ ∀ y ∈ P x, P y = P x
def Refines (Q P : α → Finset α) := ∀ x, Q x ⊆ P x
def blocks (P : α → Finset α) := univ.image P
def Stable (P : α → Finset α) (b : α → Bool) :=
  ∀ x, ∀ y ∈ P x, b x = b y

theorem fiber {P : α → Finset α} {k : ℕ} (eq : Equi P k) (x : α) :
    (univ.filter fun y => P y = P x) = P x := by
  ext y
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun e => e ▸ (eq y).1,(eq x).2.2 y⟩

theorem cardBlocks {P : α → Finset α} {k : ℕ} (eq : Equi P k) :
    (blocks P).card * k = Fintype.card α := by
  have h := card_eq_sum_card_fiberwise (show Set.MapsTo P ↑(univ : Finset α) ↑(blocks P)
    from fun x _ => mem_image_of_mem P (mem_univ _))
  have e (s) (hs : s ∈ blocks P) : (univ.filter fun x => P x = s).card = k := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    rw [fiber eq]; exact (eq x).2.1
  rw [sum_congr rfl e,sum_const,smul_eq_mul,card_univ] at h
  exact h.symm

noncomputable def proj (P : α → Finset α) (w : α → α → ℝ) (x y : α) :=
  (∑ u ∈ P x, ∑ v ∈ P y, w u v) / ((P x).card * (P y).card : ℝ)

noncomputable def normSq (w : α → α → ℝ) := ∑ x, ∑ y, (w x y)^2
def Box (P : α → Finset α) (f : α → α → ℝ) :=
  ∀ x y u v, u ∈ P x → v ∈ P y → f x y = f u v
end KleinSwap.Regularity
