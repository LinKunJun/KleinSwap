import EntropyPair
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
noncomputable def away (H : Finset V) (P : Interior V) := by
  classical
  exact (activeMask (directMask P)).filter (markedBad H P)
theorem badSides (H : Finset V) (P : Interior V) (r : ReverseOK P)
    (m : ℕ) (size : 2*m ≤ (away H P).card) (u : Bool) :
    manyOn (side (directMask P) u) H m P := by
  classical
  let S := away H P
  have off : ∀ i ∈ S, i.1 ≠ i.2 := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.1
  have sym : ∀ i ∈ S, i.swap ∈ S := by
    rintro ⟨x,y⟩ h
    obtain ⟨a,b,c,d⟩ := mem_filter.mp h
    have ne := (nonMask P r _).mpr a
    refine mem_filter.mpr ⟨(nonMask P r _).mp ?_,c,b,?_⟩
    · change P (y,x) ≠ [];simp [r.2 x y,ne]
    · rintro ⟨z,hz,e⟩
      apply d
      exact ⟨z,hz,by rw [r.2 y x];change P (y,x) = [z] at e;rw [e];rfl⟩
  have z := congrArg Finset.card (bisect S off sym)
  rw [halves _ inter_subset_right] at z
  have k : m ≤ (S ∩ uDemand V).card := by change 2*m ≤ S.card at size;omega
  cases u
  · refine ⟨(S ∩ uDemand V).image Prod.swap,?_,?_,?_⟩
    · intro i h
      obtain ⟨⟨x,y⟩,t,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_inter.mp t
      have l : x < y := (mem_filter.mp b).2
      exact mem_filter.mpr ⟨(mem_filter.mp (sym _ a)).1,by simp [not_lt_of_ge l.le]⟩
    · rwa [card_image_of_injective _ (fun _ _ e => by simpa using congrArg Prod.swap e)]
    · intro i h
      obtain ⟨j,t,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp (sym _ (mem_inter.mp t).1)).2
  · refine ⟨S ∩ uDemand V,?_,k,fun i h => (mem_filter.mp (mem_inter.mp h).1).2⟩
    intro i h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,decide_eq_true (mem_filter.mp b).2⟩

theorem maskScore (A : Finset (Interior V)) (E F : Finset (V × V)) (H : Finset V)
    (r : Bool) (ok : ∀ P ∈ A, Proper P ∧ directMask P = E ∧ smallMask P = F)
    (diag : ∀ P ∈ A, ∀ i, P (i,i) = [])
    (rev : r = true → ∀ P ∈ A, ReverseOK P)
    (ha : A.Nonempty) (nk : E.card < pairsN V)
    (m : ℕ) (bad : ∀ P ∈ A, 2*m ≤ (away H P).card) :
    let N := ((pairsN V:ℝ)-E.card)
    (factor r:ℝ)*log A.card + m*log 2 ≤ N*log ((turns (arcVal E) +
      Fintype.card V*((outsideEdges E H).card+2*(F.card:ℝ)))/N) := by
  classical
  have cd := pairCode A E F H r ok diag rev m (by
    intro p h
    rw [←(ok p h).2.1]
    split
    · exact badSides H p (rev (by assumption) p h) m (bad p h)
    · exact ⟨away H p,filter_subset _ _,by have := bad p h;omega, fun _ t => (mem_filter.mp t).2⟩)
  have subset : E ⊆ demand V := by
    obtain ⟨P,h⟩ := ha
    rw [←(ok P h).2.1]
    exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have count : (activeMask E).card = pairsN V - E.card := by
    have eq : activeMask E = demand V \ E := by ext;simp [activeMask,demand]
    rw [eq,card_sdiff_of_subset subset,demandCard]
  have le := dupEntropy (activeMask E) (fun i => (available E F H i).card)
    A.card m (factor r) (card_pos.mpr ha) (card_pos.mp (by omega)) cd _ (listTotal E F H _)
  rw [count,Nat.cast_sub nk.le] at le
  exact le
#print axioms maskScore
end KleinSwap.Entropy
