import MaskOrdered
import EntropyExceptional

namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [Fintype V] [DecidableEq V]

def allOptions (E : Finset (V × V)) (i : V × V) :=
  (univ.filter fun v => (i.1,v) ∈ E) ∪ (univ.filter fun v => (v,i.2) ∈ E)

theorem allBudget (S E : Finset (V × V)) :
    ∑ i ∈ S, (allOptions E i).card ≤ 2*Fintype.card V*E.card := by
  let a := fun x => univ.filter fun v => (x,v) ∈ E
  let b := fun x => univ.filter fun v => (v,x) ∈ E
  have e : ∑ i : V × V, (if i ∈ E then 1 else 0 : ℕ) = E.card := by simp
  rw [Fintype.sum_prod_type] at e
  have l : ∑ x, (a x).card = E.card := by unfold a; simp only [card_filter];exact e
  have r : ∑ x, (b x).card = E.card := by unfold b; simp only [card_filter];rw [sum_comm];exact e
  have count (i) : (allOptions E i).card ≤ (a i.1).card + (b i.2).card :=
    card_union_le _ _
  apply (sum_le_sum_of_subset (f:=fun i => (allOptions E i).card) (subset_univ S)).trans
  apply (sum_le_sum (fun i _ => count i)).trans
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,smul_eq_mul,←mul_sum,l,r]
  exact le_of_eq (by ring)

omit [Fintype V] in
theorem readDirectAux (P : Interior V) (ok : Proper P) (x y : V) (h : P (x,y) ≠ []) :
    P (x,neighbor P (x,y) false) = [] ∧ x ≠ neighbor P (x,y) false ∧
      P (neighbor P (x,y) true,y) = [] ∧ neighbor P (x,y) true ≠ y := by
  obtain ⟨l,z,e⟩ := lastSplit h
  have a := ok.last _ _ _ _ e
  have last : neighbor P (x,y) true = z := by simp [neighbor,e]
  rw [last]
  cases f : P (x,y) with
  | nil => contradiction
  | cons u r =>
    have b := ok.first _ _ _ _ f
    have first : neighbor P (x,y) false = u := by simp [neighbor,f]
    rw [first]
    exact ⟨b.1,b.2.2,a.1,Ne.symm a.2.2⟩

theorem orderedLarge (A : Finset (Interior V))
    (ok : ∀ P ∈ A, Proper P ∧ (∀ x, P (x,x) = []) ∧ ¬tiny P)
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ exp ((pairsN V:ℝ) * (main (Fintype.card V)-1)) := by
  classical
  by_cases h : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp; exact (exp_pos _).le
  let tab := fun a : ↥A => orderedTable a.val (ok _ a.property).1
  have eq (a : ↥A) : dirs (demand V) (tab a) = directMask a.val := by
    ext i; simp [tab,dirs,directMask,demand,orderedTable]
  have big : 2 ≤ Fintype.card V := by
    by_contra! h'
    have e : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases e with e|e <;> rw [e] at hn <;> norm_num at hn
  have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have size : log (Fintype.card V) ≤ (demand V).card := by
    rw [demandCard]
    have le := Nat.le_mul_of_pos_right (Fintype.card V) (show 0 < Fintype.card V - 1 by omega)
    exact (log_le_sub_one_of_pos pos).trans (by linarith [show (Fintype.card V:ℝ) ≤
        ↑(Fintype.card V * (Fintype.card V - 1)) by exact_mod_cast le])
  letI : Nonempty ↥A := ⟨⟨h.choose,h.choose_spec⟩⟩
  have b := genericExceptional univ tab (fun a => smallMask a.val) (demand V)
    allOptions univ_nonempty hn size
    (fun _ _ _ _ e => Subtype.ext e)
    (by
      rintro a _ ⟨x,y⟩ no
      have xy : x=y := by simpa [demand] using no
      subst y; exact (ok a.val a.property).2.1 x)
    (fun a _ => truncations _ ((ok _ a.property).1))
    (by
      rintro a _ ⟨x,y⟩ _ nd d
      rw [eq]
      obtain ⟨f,fx,l,ly⟩ := readDirectAux _ (ok _ a.property).1 x y nd
      cases d
      · exact mem_union.mpr (.inl (mem_filter.mpr
          ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,fx,f⟩⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr
          ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,ly,l⟩⟩)))
    (fun E _ => allBudget _ E)
    (by
      intro a _
      rw [eq,demandCard]
      have g := (ok _ a.property).2.2
      unfold tiny at g
      exact not_and_or.mp g |>.imp le_of_not_gt le_of_not_gt)
  rw [card_univ,Fintype.card_coe,demandCard] at b
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h))).mp b
#print axioms orderedLarge
end KleinSwap.Entropy
