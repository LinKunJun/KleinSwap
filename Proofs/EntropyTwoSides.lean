import EntropyTruncated
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
def mirrored (L : V × V → Finset (Bool × V)) (i : V × V) :=
  (L i.swap).image fun j => (!j.1,j.2)
theorem mirrorCost (L : V × V → Finset (Bool × V)) (N : Finset (V × V)) :
    ∑ i ∈ N, ((mirrored L i).card:ℝ) ≤
      ∑ i ∈ N.image Prod.swap, ((L i).card:ℝ) := by
  rw [sum_image (by intro a _ b _ e;simpa using congrArg Prod.swap e)]
  exact sum_le_sum fun i _ => Nat.cast_le.mpr card_image_le
theorem cheapHalf (E F : Finset (V × V)) (H : Finset V) (N : Finset (V × V))
    (sub : N ⊆ uDemand V) :
    ∃ L : V × V → Finset (Bool × V),
    2*(∑ i ∈ N, ((L i).card:ℝ)) ≤ ∑ i ∈ bothDir N, ((balanced E F H i).card:ℝ) ∧
    ∀ P : Interior V, Proper P → ReverseOK P → directMask P = E → smallMask P = F →
      ∀ i ∈ N, P i ≠ [] → ∃ d, (d,neighbor P i d) ∈ L i := by
  let B := balanced E F H
  have dis : Disjoint N (N.image Prod.swap) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact lt_asymm (mem_filter.mp (sub m)).2 (mem_filter.mp (sub hi)).2
  unfold bothDir
  rw [sum_union dis]
  by_cases lo : (∑ i ∈ N, ((B i).card:ℝ)) ≤ ∑ i ∈ N.image Prod.swap, ((B i).card:ℝ)
  · refine ⟨B,by unfold B at *;linarith,?_⟩
    intro P p _ e f i _ n
    obtain ⟨⟨d,x⟩,h,g⟩ := covering P p H i n
    change neighbor P i d = x at g
    rw [e,f,←g] at h;exact ⟨d,h⟩
  · refine ⟨mirrored B,?_,?_⟩
    · have t := mirrorCost B N
      unfold B at *;linarith
    intro P p r e f i _ n
    obtain ⟨x,y⟩ := i
    obtain ⟨⟨d,z⟩,h,g⟩ := covering P p H (y,x) (by simp [r.2 x y,n])
    change neighbor P (y,x) d = z at g
    rw [e,f] at h
    exact ⟨!d,mem_image.mpr ⟨(d,z),h,Prod.ext rfl (g.symm.trans (readBack P r y x d).symm)⟩⟩
#print axioms cheapHalf
end KleinSwap.Entropy
