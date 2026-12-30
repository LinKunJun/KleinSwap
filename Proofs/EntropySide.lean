import EntropyDupBound
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
def markedBad (H : Finset V) (P : Interior V) (i : V × V) : Prop :=
  i.1 ∉ H ∧ i.2 ∉ H ∧ ¬∃ z ∈ H, P i = [z]

theorem sideCount (A : Finset (Interior V)) (E F : Finset (V × V)) (H : Finset V)
    (R : Finset (V × V)) (ok : ∀ P ∈ A, Proper P ∧ directMask P = E ∧ smallMask P = F)
    (live : ∀ P ∈ A, ∀ i ∈ R, P i ≠ [])
    (recover : ∀ P ∈ A, ∀ Q ∈ A, (∀ i ∈ R, neighbor P i false = neighbor Q i false) → P = Q)
    (m : ℕ) (many : ∀ P ∈ A, ∃ D ⊆ R, m ≤ D.card ∧ ∀ i ∈ D, markedBad H P i) :
    A.card * 2^m ≤ ∏ i ∈ R, (available E F H i).card := by
  classical
  choose D sub size bad using fun P : ↥A => many _ P.property
  let X := (P : ↥A) × (↥(D P) → Bool)
  let read := fun (z : V ⊕ V) => Sum.elim id id z
  have ex (x : X) (i : ↥R) :
      ∃ a : ↥(available E F H i.val), read a.val = neighbor x.1.val i.val false ∧
        ∀ h : i.val ∈ D x.1, a.val.isRight = x.2 ⟨i.val,h⟩ := by
    obtain ⟨pr,e,f⟩ := ok _ x.1.property
    have n := live _ x.1.property _ i.property
    have k := (firstOption _ pr _ n).1
    rw [e,f] at k
    by_cases hi : i.val ∈ D x.1
    · obtain ⟨o,_,t⟩ := bad x.1 _ hi
      have u := extraRead _ pr _ n H o t
      rw [e,f] at u
      cases b : x.2 ⟨i.val,hi⟩
      · exact ⟨⟨.inl _,inl_mem_disjSum.mpr k⟩,rfl,fun _ => b.symm⟩
      · exact ⟨⟨.inr _,inr_mem_disjSum.mpr u⟩,rfl,fun _ => b.symm⟩
    exact ⟨⟨.inl _,inl_mem_disjSum.mpr k⟩,rfl,fun h => (hi h).elim⟩
  choose code z using ex
  have inj : Function.Injective code := by
    rintro ⟨p,v⟩ ⟨q,w⟩ eq
    have e : p = q := by
      apply Subtype.ext
      apply recover _ p.property _ q.property
      intro i hi
      have t := (z ⟨p,v⟩ ⟨i,hi⟩).1
      rw [eq] at t
      exact t.symm.trans (z ⟨q,w⟩ ⟨i,hi⟩).1
    subst q
    have h : v = w := by
      funext i
      let j : ↥R := ⟨i.val,sub p i.property⟩
      have t := (z ⟨p,v⟩ j).2 i.property
      rw [eq] at t
      exact t.symm.trans ((z ⟨p,w⟩ j).2 i.property)
    rw [h]
  have c := Fintype.card_le_of_injective _ inj
  simp only [X,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,Fintype.card_pi,Fintype.card_coe] at c
  have low := sum_le_sum (s:=univ) fun p _ => Nat.pow_le_pow_right (by decide : 0 < 2) (size p)
  simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at low
  exact (low.trans c).trans_eq (prod_attach R (fun i => (available E F H i).card))
#print axioms sideCount
end KleinSwap.Entropy
