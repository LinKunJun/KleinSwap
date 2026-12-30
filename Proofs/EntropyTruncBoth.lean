import EntropyTwoSides
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]
theorem truncBoth (A : Finset (Interior V)) (E F : Finset (V × V))
    (r : Bool) (ok : ∀ P ∈ A, Proper P ∧ directMask P = E ∧ smallMask P = F)
    (diag : ∀ P ∈ A, ∀ i, P (i,i) = [])
    (rev : r = true → ∀ P ∈ A, ReverseOK P)
    (ha : A.Nonempty) (nk : E.card < pairsN V)
    (b τ : ℝ) (bp : 1 ≤ b) (tp : 0 < τ) (np : 0 < (Fintype.card V:ℝ)) :
    let n := (Fintype.card V:ℝ)
    let N := (pairsN V:ℝ)-E.card
    let W := n*(E.card+(2*E.card/τ)^2)/2 + 2*τ*(E.card+F.card)
    ∃ t : ℕ, F.card ≤ 54*(t+2) ∧
      (factor r:ℝ)*log A.card + t*(log n-6*log b) ≤ N*log ((W+N*(5*n/b^2))/N) := by
  classical
  let n := (Fintype.card V:ℝ)
  let M := activeMask E
  let W := n*(E.card+(2*E.card/τ)^2)/2 + 2*τ*(E.card+F.card)
  have subset : E ⊆ demand V := by
    obtain ⟨P,h⟩ := ha
    rw [←(ok P h).2.1]
    exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have count : M.card = pairsN V - E.card := by
    have eq : M = demand V \ E := by ext;simp [M,activeMask,demand]
    rw [eq,card_sdiff_of_subset subset,demandCard]
  have live (P : ↥A) (i) : P.val i ≠ [] ↔ i ∈ M := by
    unfold M
    rw [←(ok _ P.property).2.1]
    obtain ⟨x,y⟩ := i
    by_cases e : x=y
    · subst y;simp [diag _ P.property,activeMask]
    · simp [activeMask,directMask,e]
  have non : (univ : Finset ↥A).Nonempty := by obtain ⟨p,h⟩ := ha;exact ⟨⟨p,h⟩,mem_univ _⟩
  cases r
  · let tab := fun p : ↥A => orderedTable p.val (ok _ p.property).1
    have z := truncScore univ tab M F (fun _ _ _ _ e => Subtype.ext e)
      (fun p _ => by rw [←(ok _ p.property).2.2];exact truncations _ _)
      (fun p _ => live p) (balanced E F (high E τ)) (by
        intro p _ i hi
        obtain ⟨⟨d,x⟩,h,g⟩ := covering p.val (ok _ p.property).1 (high E τ) i ((live p i).mpr hi)
        change neighbor p.val i d = x at g
        rw [(ok _ p.property).2.1,(ok _ p.property).2.2,←g] at h
        exact ⟨d,h⟩) b bp np non (card_pos.mp (by omega)) W (finiteBudget E F M τ tp)
    rw [card_univ,Fintype.card_coe,count,Nat.cast_sub nk.le] at z
    exact ⟨F.card/54,by omega,by simpa [factor] using z⟩
  · let R := M ∩ uDemand V
    let J := F ∩ uDemand V
    have sub : R ⊆ uDemand V := inter_subset_right
    have s : M = bothDir R := by
      apply bisect M (fun _ h => (mem_filter.mp h).2.1)
      obtain ⟨p,h⟩ := ha
      rintro ⟨x,y⟩ m
      have ne := (live ⟨p,h⟩ _).mpr m
      change p (x,y) ≠ [] at ne
      exact (live ⟨p,h⟩ _).mp (by change p (y,x) ≠ [];simp [(rev rfl p h).2 x y,ne])
    have eq := (congrArg Finset.card s).trans (halves R sub)
    have f : F.card = 2*J.card := by
      obtain ⟨p,h⟩ := ha
      unfold J;rw [←(ok p h).2.2]
      exact (congrArg Finset.card (smallBoth p (ok p h).1 (rev rfl p h))).trans (halves _ inter_subset_right)
    obtain ⟨L,c,offer⟩ := cheapHalf E F (high E τ) R sub
    let tab := fun p : ↥A => uTable p.val (ok _ p.property).1 (rev rfl _ p.property)
    have z := truncScore univ tab R J (fun p _ q _ e =>
      Subtype.ext (uInjective _ _ (rev rfl _ p.property) (rev rfl _ q.property) e))
      (fun p _ => by unfold J;rw [←(ok _ p.property).2.2];exact uTruncations _ _ _)
      (by
        intro p _ i
        change uPath p.val i ≠ [] ↔ _
        by_cases h : i.1 < i.2 <;> simp [R,uPath,uDemand,h,live p]) L
      (fun p _ i hi => offer _ (ok _ p.property).1 (rev rfl _ p.property) (ok _ p.property).2.1
        (ok _ p.property).2.2 i hi ((live p i).mpr (mem_inter.mp hi).1))
      b bp np non (card_pos.mp (by omega)) (W/2)
      (by have h := finiteBudget E F (bothDir R) τ tp;unfold W n;linarith)
    rw [card_univ,Fintype.card_coe] at z
    refine ⟨2*(J.card/54),by omega,?_⟩
    have v : (pairsN V:ℝ)-E.card = 2*R.card := by
      rw [←Nat.cast_sub nk.le,←count,eq];push_cast;rfl
    rw [v]
    have h : (W + 2*(R.card:ℝ)*(5*n/b^2))/(2*R.card) =
        (W/2+R.card*(5*n/b^2))/R.card := by ring
    simp only [factor,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
    unfold W n at h z
    rw [h]
    linarith only [z]
#print axioms truncBoth
end KleinSwap.Entropy
