import EntropyOrdered
import UnorderedLayout
import EntropyExceptional
import MaskOrdered
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]

def bothDir (E : Finset (V × V)) := E ∪ E.image Prod.swap
def friends (E : Finset (V × V)) (x : V) := univ.filter fun y => (x,y) ∈ bothDir E
def uLists (E : Finset (V × V)) (i : V × V) := friends E i.1 ∪ friends E i.2

theorem halves (E : Finset (V × V)) (sub : E ⊆ uDemand V) :
    (bothDir E).card = 2*E.card := by
  have inj : Function.Injective (Prod.swap : V × V → V × V) :=
    fun _ _ e => by simpa using congrArg Prod.swap e
  have dis : Disjoint E (E.image Prod.swap) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact lt_asymm (mem_filter.mp (sub hj)).2 (mem_filter.mp (sub hi)).2
  rw [bothDir,card_union_of_disjoint dis,card_image_of_injective _ inj,two_mul]

theorem bisect (E : Finset (V × V))
    (diag : ∀ i ∈ E, i.1 ≠ i.2) (sym : ∀ i ∈ E, i.swap ∈ E) :
    E = bothDir (E ∩ uDemand V) := by
  ext i
  constructor
  · intro h
    rcases lt_or_gt_of_ne (diag i h) with l|g
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,l⟩⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨i.swap,
        mem_inter.mpr ⟨sym _ h,mem_filter.mpr ⟨mem_univ _,g⟩⟩,rfl⟩))
  · intro h
    rcases mem_union.mp h with g|g
    · exact (mem_inter.mp g).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp g
      exact sym _ (mem_inter.mp hy).1

theorem uDemandCard : 2*(uDemand V).card = pairsN V := by
  have e : demand V = bothDir (uDemand V) := by
    have h := bisect (demand V) (fun i hi => (mem_filter.mp hi).2)
      (fun i hi => mem_filter.mpr ⟨mem_univ _,Ne.symm (mem_filter.mp hi).2⟩)
    have sub : uDemand V ⊆ demand V :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.ne⟩
    rwa [inter_eq_right.mpr sub] at h
  rw [←halves (uDemand V) (Subset.refl _),←e,demandCard]

theorem uBudget (E : Finset (V × V)) (_ : E ⊆ uDemand V) :
    ∑ i ∈ uDemand V, (uLists E i).card ≤ 2*Fintype.card V*E.card := by
  classical
  let d := fun x => (friends E x).card
  have cnt : ∑ x, d x ≤ 2*E.card := by
    have e : ∑ x, d x = (bothDir E).card := by
      have eq (x : V) : d x = ∑ y : V, if (x,y) ∈ bothDir E then 1 else 0 := by
        simp [d,friends,sum_boole]
      simp_rw [eq]
      rw [←Fintype.sum_prod_type' (f:=fun x y => if (x,y) ∈ bothDir E then (1:ℕ) else 0)]
      simp
    rw [e]
    exact (card_union_le _ _).trans (by rw [two_mul];exact Nat.add_le_add_left card_image_le _)
  let f := fun i : V × V => d i.1+d i.2
  have double : 2*(∑ i ∈ uDemand V, f i) ≤ ∑ i : V × V, f i := by
    have dis : Disjoint (uDemand V) ((uDemand V).image Prod.swap) := by
      apply disjoint_left.mpr
      intro i hi m
      obtain ⟨y,hy,rfl⟩ := mem_image.mp m
      exact lt_asymm (mem_filter.mp hi).2 (mem_filter.mp hy).2
    have inj : Function.Injective (Prod.swap : V × V → V × V) :=
      fun _ _ e => by simpa using congrArg Prod.swap e
    have h := sum_le_sum_of_subset (subset_univ (bothDir (uDemand V))) (f:=f)
    rw [bothDir,sum_union dis,sum_image inj.injOn] at h
    have swap (i) : f i.swap = f i := Nat.add_comm _ _
    simp only [swap] at h
    rwa [two_mul]
  have cost : ∑ i : V × V, f i = 2*(Fintype.card V * ∑ i, d i) := by
    rw [Fintype.sum_prod_type]
    simp [f,sum_add_distrib,←mul_sum,two_mul]
  rw [cost] at double
  have bound := Nat.le_of_mul_le_mul_left double (by decide : 0 < 2)
  refine (sum_le_sum (s:=uDemand V) (fun i _ => card_union_le (friends E i.1) (friends E i.2))).trans ?_
  exact bound.trans ((Nat.mul_le_mul_left _ cnt).trans_eq (by ring))
end KleinSwap.Entropy
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [LinearOrder V] [Fintype V]

theorem directBoth (P : Interior V) (rev : ReverseOK P) :
    directMask P = bothDir (directMask P ∩ uDemand V) := by
  apply bisect
  · exact fun _ h => (mem_filter.mp h).2.1
  · rintro ⟨x,y⟩ h
    obtain ⟨ne,e⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,Ne.symm ne,by simp [rev.2 x y,show P (x,y) = [] from e]⟩

theorem smallBoth (P : Interior V) (pr : Proper P) (rev : ReverseOK P) :
    smallMask P = bothDir (uMask P) := by
  apply bisect
  · intro i m e
    obtain ⟨j,d,big,eq⟩ := (mem_filter.mp m).2
    have z : P i = [] := by obtain ⟨x,y⟩ := i; change x=y at e;subst y; exact rev.1 x
    rw [←eq] at z
    obtain ⟨_,_,_,a,b,_⟩ := ends P pr j big
    cases d
    · exact a z
    · exact b z
  · intro i m
    obtain ⟨j,d,big,eq⟩ := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,j.swap,!d,?_,by rw [reverseChild P rev,eq]⟩
    obtain ⟨x,y⟩ := j
    simpa [rev.2 x y] using big

theorem dirU (P : Interior V) (pr : Proper P) (rev : ReverseOK P) :
    dirs (uDemand V) (uTable P pr rev) = directMask P ∩ uDemand V := by
  ext i
  constructor
  · intro h
    obtain ⟨m,e⟩ := mem_filter.mp h
    have lt := (mem_filter.mp m).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt.ne,by simpa [uTable,uPath,lt] using e⟩,m⟩
  · intro h
    obtain ⟨a,m⟩ := mem_inter.mp h
    have b := (mem_filter.mp a).2.2
    exact mem_filter.mpr ⟨m,by simp [uTable,uPath,(mem_filter.mp m).2,b]⟩

theorem uSizes (P : Interior V) (pr : Proper P) (rev : ReverseOK P) :
    2*(dirs (uDemand V) (uTable P pr rev)).card = (directMask P).card ∧
    2*(uMask P).card = (smallMask P).card := by
  rw [dirU]
  exact ⟨(halves _ inter_subset_right).symm.trans (congrArg Finset.card (directBoth P rev).symm),
    (halves _ (show uMask P ⊆ uDemand V from inter_subset_right)).symm.trans (congrArg Finset.card (smallBoth P pr rev).symm)⟩

theorem unorderedLarge (A : Finset (Interior V))
    (ok : ∀ P ∈ A, Proper P ∧ ReverseOK P ∧ ¬tiny P)
    (hn : 2000 ≤ log (Fintype.card V)) :
    (A.card:ℝ) ≤ exp ((pairsN V:ℝ)/2 * (main (Fintype.card V)-1)) := by
  classical
  by_cases h : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp; exact (exp_pos _).le
  let tab := fun a : ↥A => uTable a.val (ok _ a.property).1 (ok _ a.property).2.1
  have big : 3 ≤ Fintype.card V := by
    by_contra! h'
    by_cases e : Fintype.card V = 0
    · rw [e] at hn;norm_num at hn
    have l := log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e) : (0:ℝ)<Fintype.card V)
    linarith [show (Fintype.card V:ℝ) ≤ 2 by exact_mod_cast (show Fintype.card V ≤ 2 by omega)]
  have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have card : 2*((uDemand V).card:ℝ) = pairsN V := by exact_mod_cast (uDemandCard (V:=V))
  have size : log (Fintype.card V) ≤ (uDemand V).card := by
    have b : 2*Fintype.card V ≤ pairsN V := by
      unfold pairsN;rw [mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)
    have c : 2*(Fintype.card V:ℝ) ≤ pairsN V := by exact_mod_cast b
    linarith only [card,c,log_le_sub_one_of_pos pos]
  letI : Nonempty ↥A := ⟨⟨h.choose,h.choose_spec⟩⟩
  have b := genericExceptional univ tab (fun a => uMask a.val) (uDemand V)
    uLists univ_nonempty hn size
    (fun a _ b _ e => Subtype.ext (uInjective _ _ (ok _ a.property).2.1 (ok _ b.property).2.1 e))
    (by
      intro p _ i m
      have no : ¬i.1 < i.2 := fun e => m (mem_filter.mpr ⟨mem_univ _,e⟩)
      simp [tab,uTable,uPath,no])
    (fun a _ => uTruncations _ (ok _ a.property).1 (ok _ a.property).2.1)
    (by
      rintro a _ ⟨x,y⟩ m nd d
      obtain ⟨pr,rev,_⟩ := ok _ a.property
      have ne : a.val (x,y) ≠ [] := by simpa [tab,uTable,uPath,(mem_filter.mp m).2] using nd
      obtain ⟨f,fx,l,ly⟩ := readDirectAux _ pr x y ne
      have e : bothDir (dirs (uDemand V) (tab a)) = directMask a.val := by
        rw [show tab a = uTable a.val pr rev from rfl,dirU,←directBoth _ rev]
      cases d
      · apply mem_union.mpr;left
        apply mem_filter.mpr
        rw [e]
        exact ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,fx,f⟩⟩
      · apply mem_union.mpr;right
        apply mem_filter.mpr
        rw [e]
        exact ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,Ne.symm ly,by
          change a.val (y,neighbor a.val (x,y) true) = []
          rw [rev.2 _ y,l];rfl⟩⟩)
    uBudget
    (by
      intro a _
      obtain ⟨pr,rev,g⟩ := ok _ a.property
      obtain ⟨x,y⟩ := uSizes _ pr rev
      have l : 2*((dirs (uDemand V) (tab a)).card:ℝ) = (directMask a.val).card := by exact_mod_cast x
      have r : 2*((uMask a.val).card:ℝ) = (smallMask a.val).card := by exact_mod_cast y
      unfold tiny at g
      rw [←l,←r,←card] at g
      rcases not_and_or.mp g with f|f
      · left;linarith only [f]
      · right;linarith only [f])
  rw [card_univ,Fintype.card_coe] at b
  rw [show (pairsN V:ℝ)/2 = (uDemand V).card by linarith]
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h))).mp b
#print axioms uSizes
#print axioms unorderedLarge
end KleinSwap.Entropy
