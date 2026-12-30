import EntropySide
import MaskSqueeze
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
def side (E : Finset (V × V)) (u : Bool) :=
  (activeMask E).filter fun i => decide (i.1 < i.2) = u

def manyOn (R : Finset (V × V)) (H : Finset V) (m : ℕ) (P : Interior V) :=
  ∃ D ⊆ R, m ≤ D.card ∧ ∀ i ∈ D, markedBad H P i

theorem pairCode (A : Finset (Interior V)) (E F : Finset (V × V)) (H : Finset V)
    (r : Bool) (ok : ∀ P ∈ A, Proper P ∧ directMask P = E ∧ smallMask P = F)
    (diag : ∀ P ∈ A, ∀ i, P (i,i) = [])
    (rev : r = true → ∀ P ∈ A, ReverseOK P)
    (m : ℕ) (bad : ∀ P ∈ A, if r then ∀ u, manyOn (side E u) H m P
      else manyOn (activeMask E) H m P) :
    A.card^(factor r)*2^m ≤ ∏ i ∈ activeMask E, (available E F H i).card := by
  classical
  have live (P) (h : P ∈ A) (i) : P i ≠ [] ↔ i ∈ activeMask E := by
    rw [←(ok P h).2.1]
    obtain ⟨x,y⟩ := i
    by_cases e : x=y
    · subst y;simp [diag P h,activeMask]
    · simp [activeMask,directMask,e]
  cases r
  · simp only [factor,Bool.false_eq_true,↓reduceIte,pow_one] at *
    refine sideCount A E F H _ ok (fun p h i => (live p h i).mpr) ?_ m bad
    intro p h q g read
    exact decodeNeighbor (orderedTable p (ok _ h).1) (orderedTable q (ok _ g).1)
      (fun i => not_iff_not.mp ((live p h i).trans (live q g i).symm))
      (fun i z => ⟨false,read _ ((live p h i).mp z)⟩)
  · have half (u : Bool) : A.card*2^m ≤ ∏ i ∈ side E u, (available E F H i).card := by
      refine sideCount A E F H _ ok (fun p h i t => (live p h i).mpr (mem_filter.mp t).1) ?_
        m (fun p h => by have z := bad p h;simp only [↓reduceIte] at z;exact z u)
      intro p h q g read
      apply recoverHalf p q (ok _ h).1 (ok _ g).1 (rev rfl _ h) (rev rfl _ g)
        (fun i => not_iff_not.mp ((live p h i).trans (live q g i).symm))
        (fun x y => decide (x < y) = u)
      · intro x y ne
        rcases lt_or_gt_of_ne ne with l|l <;> cases u <;> simp [l,not_lt_of_ge l.le]
      · intro x y t z
        exact ⟨false,read _ (mem_filter.mpr ⟨(live p h _).mp z,t⟩)⟩
    have lo := Nat.mul_le_mul (half true) (half false)
    have eq : side E false = (activeMask E).filter (fun i => ¬decide (i.1 < i.2) = true) := by
      ext i;simp [side]
    rw [eq,side,prod_filter_mul_prod_filter_not] at lo
    apply le_trans _ lo
    simp only [factor,↓reduceIte,pow_two]
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
#print axioms pairCode
end KleinSwap.Entropy
