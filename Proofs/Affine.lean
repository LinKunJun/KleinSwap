import Review
import AnalysisBounds
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Full-translation threshold. Layers are literal finite vertices, and
competitors are arbitrary graph walks. All k consecutive layers are complete. -/
namespace KleinSwap.Affine
open Finset
open scoped Pointwise
variable {q k n : ℕ} [NeZero q]
abbrev V (q k : ℕ) := Fin (k+1) × ZMod q

def graph (und : Bool) (x y : V q k) : Prop :=
  y.1.val = x.1.val + 1 ∨ (und = true ∧ x.1.val = y.1.val + 1)

def pt (k i : ℕ) (x : ZMod q) : V q k := (⟨min i k,by omega⟩,x)

def trip (k : ℕ) : (n : ℕ) → ℕ → ZMod q → (Fin n → ZMod q) → Route (V q k)
| 0, _, _, _ => []
| n+1, i, x, f =>
  (pt k i x, pt k (i+1) (x+f 0)) ::
    trip k n (i+1) (x+f 0) (fun j => f j.succ)

def affine (k : ℕ) (x b : ZMod q) := trip k k 0 x (fun _ => b)

def Good (k : ℕ) (und : Bool) (S : Finset (ZMod q)) :=
  ∃ w : Edge (V q k) → ℝ, (∀ x y, graph und x y → 0 < w (x,y)) ∧
    (und = true → ∀ x y, w (x,y) = w (y,x)) ∧
    ∀ b ∈ S, ∀ x, Unique (graph und) w (pt k 0 x)
      (pt k k (x+k*b)) (affine k x b)

theorem tripWalk (und : Bool) (f : Fin n → ZMod q) (i : ℕ) (x : ZMod q) (le : i+n ≤ k) :
    Walk (graph und) (pt k i x) (pt k (i+n) (x+∑ j, f j)) (trip k n i x f) := by
  induction n generalizing i x with
  | zero => simp [trip]; exact .nil _
  | succ n ih =>
    rw [trip, Fin.sum_univ_succ,←add_assoc x,show i+(n+1)=i+1+n by omega]
    have edge : graph und (pt k i x) (pt k (i+1) (x+f 0)) := by
      left
      simp [pt,min_eq_left (by omega : i+1 ≤ k),min_eq_left (by omega : i ≤ k)]
    exact .step edge (ih (fun j => f j.succ) _ _ (by omega))

theorem sameTrip (k n i : ℕ) (x : ZMod q) (f g : Fin n → ZMod q)
    (e : trip k n i x f = trip k n i x g) : f = g := by
  induction n generalizing i x with
  | zero => funext a; exact Fin.elim0 a
  | succ n ih =>
    rw [trip,trip] at e
    obtain ⟨h,t⟩ := List.cons.inj e
    have eq : f 0 = g 0 := add_left_cancel (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [eq] at t
    have rest := ih (i+1) _ (fun j => f j.succ) (fun j => g j.succ) t
    funext a
    exact Fin.cases eq (fun j => congrFun rest j) a

noncomputable def layer (w : Edge (V q k) → ℝ) (i : ℕ) (b : ZMod q) :=
  ∑ x, w (pt k i x,pt k (i+1) (x+b))

theorem average (w : Edge (V q k) → ℝ) (f : Fin n → ZMod q) (i : ℕ) :
    ∑ x, cost w (trip k n i x f) = ∑ j, layer w (i+j.val) (f j) := by
  induction n generalizing i with
  | zero => simp [trip,cost]
  | succ n ih =>
    have step (x : ZMod q) :
        cost w (trip k (n+1) i x f) = w (pt k i x,pt k (i+1) (x+f 0)) +
          cost w (trip k n (i+1) (x+f 0) (fun j => f j.succ)) := by simp [trip,cost]
    simp only [step,sum_add_distrib]
    rw [Fin.sum_univ_succ]
    have e := Equiv.sum_comp (Equiv.addRight (f 0))
      (fun y => cost w (trip k n (i+1) y (fun j => f j.succ)))
    simp only [Equiv.coe_addRight] at e
    rw [e,ih]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show i+1+j.val = i+j.succ.val by simp [Nat.add_assoc,Nat.add_comm, Nat.add_left_comm]]

#print axioms tripWalk
#print axioms sameTrip
#print axioms average
end KleinSwap.Affine
