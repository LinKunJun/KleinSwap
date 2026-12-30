import EntropyShapeEnd
namespace KleinSwap.Entropy
open Real Finset Filter Topology BitScale
open scoped Classical
noncomputable section
theorem projectedMember {V : Type} [Fintype V] (r t : Bool) (P : Family V) (h : P ∈ validTable r t V) : inside P ∈ imageAll V r t := mem_image.mpr ⟨P,h,rfl⟩
def misses (n : ℕ) (ε : ℝ) (P : Family (Labels n)) :=
  letI := labelOrder n
  Outlier ε (inside P) ∨ ¬goodShape ε (inside P)
def exceptions (r t : Bool) (n : ℕ) (ε : ℝ) :=
  (validTable r t (Labels n)).filter (misses n ε)
theorem compareEvents (r t : Bool) (n : ℕ) (ε : ℝ) (es : ε ≤ 1/2) :
    (exceptions r t n ε).card ≤ (farTables r t n ε).card + (atypical r t n ε).card := by
  classical
  have eq : ((exceptions r t n ε).image inside).card = (exceptions r t n ε).card := by
    apply card_image_of_injOn
    intro x a y b h
    exact insideInj (validIff.mp (mem_filter.mp a).1).1 (validIff.mp (mem_filter.mp b).1).1 h
  rw [←eq]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i m
  obtain ⟨p,h,rfl⟩ := mem_image.mp m
  obtain ⟨a,z⟩ := mem_filter.mp h
  have u : inside p ∈ imageAll (Labels n) r t := projectedMember r t p a
  by_cases e : Outlier ε (inside p)
  · exact mem_union_left _ (mem_filter.mpr ⟨u,e⟩)
  · have f : ¬Outlier (1/2) (inside p) := fun h => e (le_trans es h)
    exact mem_union_right _ (mem_filter.mpr ⟨u,z.resolve_left e,f⟩)

theorem jointLimit (r t : Bool) {ε : ℝ} (ep : 0 < ε) (es : ε ≤ 1/2) :
    Tendsto (fun n : ℕ => ((exceptions r t n ε).card:ℝ)/(countAll r t n:ℝ)) atTop (𝓝 0) := by
  have h := (concentration r t ep (by linarith)).add (tailProbability r t ep es)
  rw [add_zero] at h
  apply squeeze_zero (fun _ => by positivity) _ h
  intro n
  simp only [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast compareEvents r t n ε es) (by positivity)

theorem typicalSystems (r t : Bool) {ε : ℝ} (ep : 0 < ε) (es : ε ≤ 1/2) :
    ∃ B : ∀ n : ℕ, Finset (Family (Labels n)),
      Tendsto (fun n : ℕ => ((B n).card:ℝ)/(countAll r t n:ℝ)) atTop (𝓝 0) ∧
      ∀ n, letI := labelOrder n
        ∀ P ∈ validTable r t (Labels n) \ B n, let E := directMask (inside P)
          |log (Fintype.card (Labels n))*((E.card:ℝ)/pairsN (Labels n))-1| < ε ∧
          ∃ H : Finset (Labels n),
          (∀ i ∈ H, (1-2*ε)*(Fintype.card (Labels n):ℝ) ≤ incoming (arcVal E) i ∧
           (1-2*ε)*(Fintype.card (Labels n):ℝ) ≤ outgoing (arcVal E) i) ∧
          (1/2-4*ε)*E.card ≤ (Fintype.card (Labels n):ℝ)*H.card ∧
          (Fintype.card (Labels n):ℝ)*H.card ≤ (1/2+2*ε)*E.card ∧
          ((outsideEdges E H).card:ℝ) ≤ 9*ε*E.card ∧
          ∃ drop ⊆ demand (Labels n), (drop.card:ℝ) ≤ 4*E.card+200*ε*pairsN (Labels n)+2 ∧
            ∃ w : Edge (Labels n) → ℝ, (∀ e, 1 ≤ w e) ∧
              (r=true → ∀ x y, w (x,y)=w (y,x)) ∧
              ∀ e ∈ demand (Labels n) \ drop, (∃ v ∈ H, inside P e = [v]) ∧
                Optimal full w e.1 e.2 (P e.1 e.2) := by
  refine ⟨fun n => exceptions r t n ε,jointLimit r t ep es,?_⟩
  intro n
  let d0 : DecidableEq (Labels n) := inferInstance
  letI := labelOrder n
  intro P h
  obtain ⟨a,b⟩ := (@Finset.mem_sdiff _ (Classical.decEq _) _ _ _).mp h
  have f : ¬misses n ε P := fun t => b (mem_filter.mpr ⟨a,t⟩)
  obtain ⟨c,s,_⟩ := validIff.mp a
  have g : goodShape ε (inside P) := not_not.mp (fun z => f (.inr z))
  obtain ⟨H,x,y,z,u,D,d,l,w,p,q,m⟩ := structureEnd P c ε ep es g
  have eq : (labelOrder n).toDecidableEq = d0 := Subsingleton.elim _ _
  rw [eq] at x y z u d l m
  exact ⟨lt_of_not_ge (fun k => f (.inl k)),H,x,y,z,u,D,d,l,w,p,fun e => q (s e),m⟩
#print axioms typicalSystems
end
end KleinSwap.Entropy
