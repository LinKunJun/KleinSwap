import EntropyTail
import EntropyDelete
namespace KleinSwap.Entropy
open Finset Real BitScale
variable {V : Type} [Fintype V] [LinearOrder V]
theorem abnormalCount (P : Interior V) (H : Finset V) :
    ((demand V).filter fun e => ¬∃ v ∈ H, P e = [v]).card ≤
      (directMask P).card + 2*Fintype.card V*H.card + (away H P).card := by
  classical
  let U := (H ×ˢ (univ : Finset V)) ∪ (univ ×ˢ H)
  have u : U.card ≤ 2*Fintype.card V*H.card :=
    (card_union_le _ _).trans (by rw [card_product,card_product,card_univ];exact le_of_eq (by ring))
  have h : ((demand V).filter fun e => ¬∃ v ∈ H, P e = [v]) ⊆
      (directMask P ∪ U) ∪ away H P := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    by_cases e : i ∈ directMask P ∪ U
    · exact mem_union_left _ e
    have d : i ∉ directMask P := fun t => e (mem_union_left _ t)
    have f : i ∉ U := fun t => e (mem_union_right _ t)
    simp only [U,mem_union,mem_product,mem_univ,and_true,true_and,not_or] at f
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2,d⟩,f.1,f.2,b⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left u _)) _))

theorem structureEnd (P : Family V) (c : Consistent P) (ε : ℝ) (ep : 0 < ε) (es : ε ≤ 1/2)
    (shape : goodShape ε (inside P)) :
    ∃ H : Finset V, let E := directMask (inside P)
      (∀ i ∈ H, (1-2*ε)*(Fintype.card V:ℝ) ≤ incoming (arcVal E) i ∧
         (1-2*ε)*(Fintype.card V:ℝ) ≤ outgoing (arcVal E) i) ∧
      (1/2-4*ε)*E.card ≤ (Fintype.card V:ℝ)*H.card ∧
      (Fintype.card V:ℝ)*H.card ≤ (1/2+2*ε)*E.card ∧
      ((outsideEdges E H).card:ℝ) ≤ 9*ε*E.card ∧
      ∃ drop ⊆ demand V, (drop.card:ℝ) ≤ 4*E.card+200*ε*pairsN V+2 ∧
        ∃ w : Edge V → ℝ, (∀ e, 1 ≤ w e) ∧ (Reversible P → ∀ x y, w (x,y)=w (y,x)) ∧
          ∀ e ∈ demand V \ drop, (∃ v ∈ H, inside P e = [v]) ∧ Optimal full w e.1 e.2 (P e.1 e.2) := by
  classical
  obtain ⟨H,a,b,h,d,e⟩ := shape
  let drop := (demand V).filter fun e => ¬∃ v ∈ H, inside P e = [v]
  refine ⟨H,a,b,h,d,drop,filter_subset _ _,?_,retainW P,?_,retainSym,?_⟩
  · have u := Nat.cast_le (α:=ℝ) |>.mpr (abnormalCount (inside P) H)
    push_cast at u
    dsimp only [drop]
    linarith only [h,e,u,mul_le_mul_of_nonneg_right es (Nat.cast_nonneg (α:=ℝ) (directMask (inside P)).card)]
  · intro x;unfold retainW;split <;> norm_num
  · intro i hi
    obtain ⟨m,t⟩ := mem_sdiff.mp hi
    have z := not_not.mp (fun g => t (mem_filter.mpr ⟨m,g⟩) : ¬¬∃ v ∈ H, inside P i = [v])
    refine ⟨z,retained c _ _ ?_⟩
    obtain ⟨v,_,g⟩ := z
    have len := congrArg List.length g
    simp only [inside,List.length_tail,List.length_map,List.length_cons,List.length_nil] at len
    omega
#print axioms structureEnd
end KleinSwap.Entropy
