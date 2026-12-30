import NearLinear
import RegDefs
import KleinCount

namespace KleinSwap
open ClassicalInputs Finset Regularity
variable {I : Type} [Fintype I]
noncomputable def clone {b : ℕ} (A : I → I → ℝ) (x y : I × Fin b) := A x.1 y.1

theorem clonePSD (A : I → I → ℝ) (ρ : ℝ) (b : ℕ)
    (h : PSD (fun x y => A x y - ρ)) :
    PSD (fun x y : I × Fin b => clone A x y - ρ) := by
  refine ⟨fun i j => h.1 i.1 j.1,?_⟩
  intro f
  have test := h.2 (fun i => ∑ z, f (i,z))
  simp only [Fintype.sum_prod_type,clone]
  apply le_trans test
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (x : Fin b) (j : I) =>
    ∑ y, f (i,x) * f (j,y) * (A i j - ρ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro z _
  rw [mul_sum,sum_mul]

theorem cloneNorm (A : I → I → ℝ) (b : ℕ) (C : ℝ)
    (h : (∑ i, ∑ j, A i j ^ 2) ≤ (Fintype.card I:ℝ)^2*C^2) :
    normSq (clone (b:=b) A) ≤ (Fintype.card (I × Fin b):ℝ)^2*C^2 := by
  simp only [normSq,clone,Fintype.sum_prod_type,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,Fintype.card_prod,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (b:ℝ))]

noncomputable def support {α : Type} (A : α → α → ℝ) (x y : α) : ℝ :=
  if 0 < A x y then 1 else 0

theorem supportUnit {α : Type} (A : α → α → ℝ) : Count.UnitK (support A) := by
  intro x y
  unfold support
  split <;> norm_num

theorem avoidClones (G : Fin 3 → I → I → ℝ) (b : ℕ) (avoids : Avoids G) :
    ¬Count.Four (Prod.fst : I × Fin b → I)
      (support (clone (G 0))) (support (clone (G 1))) (support (clone (G 2))) := by
  have edge (j : Fin 3) (x y : I × Fin b) (h : 0 < support (clone (G j)) x y) :
      0 < G j x.1 y.1 := by
    by_contra e
    simp [support,clone,e] at h
  rintro ⟨x,y,z,t,xy,xz,xt,yz,yt,zt,a,b',c,d,e,f⟩
  exact avoids ⟨x.1,y.1,z.1,t.1,xy,xz,xt,yz,yt,zt,edge 0 _ _ a,edge 0 _ _ b',
    edge 1 _ _ c,edge 1 _ _ d,edge 2 _ _ e,edge 2 _ _ f⟩
#print axioms avoidClones
#print axioms clonePSD
#print axioms cloneNorm
end KleinSwap
