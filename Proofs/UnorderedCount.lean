import EntropyBalanced
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]

def ReverseOK (P : Interior V) :=
  (∀ x, P (x,x) = []) ∧ ∀ x y, P (y,x) = (P (x,y)).reverse

theorem readBack (P : Interior V) (ok : ReverseOK P) (x y : V) (d : Bool) :
    neighbor P (y,x) (!d) = neighbor P (x,y) d := by
  cases d <;> simp [neighbor,ok.2 x y]

theorem recoverHalf (P Q : Interior V) (p : Proper P) (q : Proper Q) (r : ReverseOK P)
    (s : ReverseOK Q) (direct : ∀ i, P i = [] ↔ Q i = [])
    (K : V → V → Prop) (half : ∀ x y, x ≠ y → K x y ∨ K y x)
    (read : ∀ x y, K x y → P (x,y) ≠ [] → ∃ d, neighbor P (x,y) d = neighbor Q (x,y) d) :
    P = Q := by
  refine decodeNeighbor (orderedTable P p) (orderedTable Q q) direct ?_
  rintro ⟨x,y⟩ h
  change P (x,y) ≠ [] at h
  have ne : x ≠ y := by intro e;subst y;exact h (r.1 x)
  rcases half x y ne with a|b
  · exact read x y a h
  · have u : P (y,x) ≠ [] := by simp [r.2 x y,h]
    obtain ⟨d,e⟩ := read y x b u
    exact ⟨!d,(readBack P r y x d).trans (e.trans (readBack Q s y x d).symm)⟩

def activeMask (E : Finset (V × V)) :=
  univ.filter (fun i : V × V => i.1 ≠ i.2 ∧ i ∉ E)

theorem nonMask (P : Interior V) (r : ReverseOK P) (i : V × V) :
    P i ≠ [] ↔ i ∈ activeMask (directMask P) := by
  obtain ⟨x,y⟩ := i
  by_cases e : x=y
  · subst y; simp [activeMask,r.1]
  · simp [activeMask,directMask,e]

/-- The first table owns strict upper-triangle entries and the second owns
strict lower-triangle entries. No symmetry of the candidate list is needed. -/
theorem doubleCode (A : Finset (Interior V)) (E F : Finset (V × V)) (H : Finset V)
    (ok : ∀ P ∈ A, Proper P) (rev : ∀ P ∈ A, ReverseOK P)
    (direct : ∀ P ∈ A, directMask P = E) (small : ∀ P ∈ A, smallMask P = F) :
    A.card * A.card ≤ ∏ i ∈ activeMask E, (balanced E F H i).card := by
  classical
  let N := activeMask E
  let B := balanced E F H
  have m (p : ↥A) (i : V × V) : p.val i ≠ [] ↔ i ∈ N := by
    rw [nonMask p.val (rev _ p.property) i,direct _ p.property]
  have choice (p : ↥A) (i : ↥N) : ∃ a : ↥(B i.val), neighbor p.val i.val a.val.1 = a.val.2 := by
    have e := covering p.val (ok _ p.property) H i.val ((m p i.val).mpr i.property)
    rw [direct _ p.property,small _ p.property] at e
    obtain ⟨a,ha,eq⟩ := e
    exact ⟨⟨a,ha⟩,eq⟩
  choose f read using choice
  let code := fun (p : ↥A × ↥A) (i : ↥N) => if i.val.1 < i.val.2 then f p.1 i else f p.2 i
  have recover (p q : ↥A) (K : V → V → Prop) (half : ∀ x y, x ≠ y → K x y ∨ K y x)
      (rec : ∀ i : ↥N, K i.val.1 i.val.2 → f p i = f q i) : p=q := by
    apply Subtype.ext
    apply recoverHalf _ _ (ok _ p.property) (ok _ q.property) (rev _ p.property) (rev _ q.property)
      (fun i => not_iff_not.mp ((m p i).trans (m q i).symm)) K half
    intro x y h ne
    let i : ↥N := ⟨(x,y),(m p _).mp ne⟩
    have e := read p i
    rw [rec i h] at e
    exact ⟨_,e.trans (read q i).symm⟩
  have inj : Function.Injective code := by
    intro p q e
    apply Prod.ext
    · refine recover _ _ (· < ·) (fun _ _ ne => lt_or_gt_of_ne ne) ?_
      intro i h
      simpa only [code,h,↓reduceIte] using congrFun e i
    · refine recover _ _ (fun x y => ¬ x < y) (fun x y _ => by rcases le_total x y with z|z; exact .inr (not_lt.mpr z);exact .inl (not_lt.mpr z)) ?_
      intro i h
      simpa only [code,h,↓reduceIte] using congrFun e i
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_pi,Fintype.card_prod,Fintype.card_coe] at le
  exact le.trans_eq (prod_attach N (fun i => (B i).card))
#print axioms doubleCode
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]

theorem fixedMaskUnordered (A : Finset (Interior V)) (E F : Finset (V × V))
    (τ : ℝ) (tp : 0 < τ) (ha : A.Nonempty)
    (ok : ∀ P ∈ A, Proper P ∧ ReverseOK P ∧ directMask P = E ∧ smallMask P = F)
    (nk : E.card < (Fintype.card V)*(Fintype.card V-1)) :
    let N := ((Fintype.card V)*(Fintype.card V-1)-E.card:ℕ)
    2*log (A.card:ℝ) ≤ (N:ℝ)*log (((Fintype.card V:ℝ)*(E.card+(2*E.card/τ)^2)/2 +
      2*τ*(E.card+F.card))/(N:ℝ)) := by
  classical
  let R := activeMask E
  have subset : E ⊆ demand V := by
    obtain ⟨P,h⟩ := ha
    rw [←(ok P h).2.2.1]
    exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have size : R.card = (Fintype.card V)*(Fintype.card V-1)-E.card := by
    have eq : R = demand V \ E := by ext; simp [demand,R,activeMask]
    rw [eq,card_sdiff_of_subset subset,demandCard]
  have bound := doubleCode A E F (high E τ) (fun i h => (ok i h).1)
    (fun i h => (ok i h).2.1) (fun i h => (ok i h).2.2.1) (fun i h => (ok i h).2.2.2)
  let f := fun i => ((balanced E F (high E τ) i).card:ℝ)
  have p (i : ↥R) : 0 < f i := by
    obtain ⟨a,m⟩ := ha
    obtain ⟨pr,rev,e,g⟩ := ok a m
    have ne : a i.val ≠ [] := (nonMask a rev _).mpr (by rw [e]; exact i.property)
    obtain ⟨d,h,_⟩ := covering a pr (high E τ) i.val ne
    rw [e,g] at h
    unfold f
    exact_mod_cast (show 0 < (balanced E F (high E τ) i.val).card from card_pos.mpr ⟨d,h⟩)
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have b : (A.card:ℝ)*A.card ≤ ∏ i ∈ R,f i := by unfold f R; exact_mod_cast bound
  have low := log_le_log (mul_pos hp hp) b
  rw [log_mul hp.ne' hp.ne',←two_mul] at low
  have q := listCost (fun i : ↥R => f i) _ p
    ((sum_attach R f).le.trans (finiteBudget E F R τ tp)) (by rw [Fintype.card_coe];exact_mod_cast (show 0 < R.card by omega))
  rw [Fintype.card_coe,size] at q
  have e : (∏ i : ↥R, f i) = ∏ i ∈ R, f i := prod_attach R f
  rw [e] at q
  exact low.trans q
#print axioms fixedMaskUnordered
end KleinSwap.Entropy
