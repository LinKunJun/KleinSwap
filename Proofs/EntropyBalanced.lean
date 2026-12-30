import EntropyLayout
namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [DecidableEq V] [Fintype V]

def directMask (P : Interior V) : Finset (V × V) :=
  univ.filter (fun i => i.1 ≠ i.2 ∧ P i = [])
def arcVal (E : Finset (V × V)) (x y : V) : ℝ := if (x,y) ∈ E then 1 else 0
def marked (H : Finset V) (v : V) : ℝ := if v ∈ H then 1 else 0

def leftMarked (E : Finset (V × V)) (H : Finset V) (i : V × V) :=
  univ.filter (fun v => (i.1,v) ∈ E ∧ v ∈ H)
def rightMarked (E : Finset (V × V)) (H : Finset V) (i : V × V) :=
  univ.filter (fun v => (v,i.2) ∈ E ∧ v ∈ H)
def leftLight (E F : Finset (V × V)) (H : Finset V) (i : V × V) :=
  univ.filter (fun v => v ∉ H ∧ (i.1,v) ∈ E ∧ ((v,i.2) ∈ E ∨ (v,i.2) ∈ F))
def rightLight (E F : Finset (V × V)) (H : Finset V) (i : V × V) :=
  univ.filter (fun v => v ∉ H ∧ (v,i.2) ∈ E ∧ ((i.1,v) ∈ E ∨ (i.1,v) ∈ F))

def heavySet (E : Finset (V × V)) (H : Finset V) (i : V × V) :=
  let l := leftMarked E H i
  let r := rightMarked E H i
  if l.card ≤ r.card then l.image (fun x => (false,x)) else r.image (fun x => (true,x))
def balanced (E F : Finset (V × V)) (H : Finset V) (i : V × V) :=
  heavySet E H i ∪ ((leftLight E F H i).image (fun x => (false,x)) ∪
                    (rightLight E F H i).image (fun x => (true,x)))

theorem covering (P : Interior V) (ok : Proper P) (H : Finset V)
    (i : V × V) (non : P i ≠ []) :
    ∃ a ∈ balanced (directMask P) (smallMask P) H i, readAt (orderedTable P ok) i a := by
  obtain ⟨x,y⟩ := i
  obtain ⟨l,z,r⟩ := lastSplit non
  cases g : P (x,y) with
  | nil => contradiction
  | cons u q =>
    obtain ⟨head,tail,xu⟩ := ok.first _ _ _ _ g
    obtain ⟨last,init,yz⟩ := ok.last _ _ _ _ r
    have ux : (x,u) ∈ directMask P := by simp [directMask,head,xu]
    have zy : (z,y) ∈ directMask P := by simp [directMask,last,Ne.symm yz]
    have a : neighbor P (x,y) false = u := by simp [neighbor,g]
    have b : neighbor P (x,y) true = z := by simp [neighbor,r]
    have pre : (x,z) ∈ directMask P ∨ (x,z) ∈ smallMask P := by
      by_cases h : l = []
      · rw [h] at r init
        have f := ok.first x y z [] r
        left;exact mem_filter.mpr ⟨mem_univ _,f.2.2,init⟩
      · right
        refine mem_filter.mpr ⟨mem_univ _,(x,y),false,?_,?_⟩
        · rw [r,List.length_append]; have := List.length_pos_of_ne_nil h; simp;omega
        · simp [omitChild,leftTrunc,b]
    have suf : (u,y) ∈ directMask P ∨ (u,y) ∈ smallMask P := by
      by_cases h : q = []
      · rw [h] at g tail
        have f := ok.last x y u [] g
        left;exact mem_filter.mpr ⟨mem_univ _,Ne.symm f.2.2,tail⟩
      · right
        refine mem_filter.mpr ⟨mem_univ _,(x,y),true,?_,?_⟩
        · rw [g]; have := List.length_pos_of_ne_nil h; simp; omega
        · simp [omitChild,rightTrunc,a]
    by_cases h : u ∈ H
    · by_cases k : z ∈ H
      · unfold balanced heavySet; dsimp only; split
        · exact ⟨(false,u),mem_union.mpr (.inl (mem_image.mpr
            ⟨u,mem_filter.mpr ⟨mem_univ _,ux,h⟩,rfl⟩)),a⟩
        · exact ⟨(true,z),mem_union.mpr (.inl (mem_image.mpr
            ⟨z,mem_filter.mpr ⟨mem_univ _,zy,k⟩,rfl⟩)),b⟩
      · exact ⟨(true,z),mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr
          ⟨z,mem_filter.mpr ⟨mem_univ _,k,zy,pre⟩,rfl⟩)))),b⟩
    · exact ⟨(false,u),mem_union.mpr (.inr (mem_union.mpr (.inl (mem_image.mpr
        ⟨u,mem_filter.mpr ⟨mem_univ _,h,ux,suf⟩,rfl⟩)))),a⟩

theorem individual (E F : Finset (V × V)) (H : Finset V) (x y : V) :
    ((balanced E F H (x,y)).card:ℝ) ≤ costList (arcVal E) (arcVal F) (marked H) x y := by
  have left : (∑ v, arcVal E x v*marked H v) = (leftMarked E H (x,y)).card := by
    unfold leftMarked
    rw [←sum_boole]
    apply sum_congr rfl;intro v _
    by_cases hy : v ∈ H <;> simp [arcVal,marked,hy]
  have right : (∑ v, arcVal E v y*marked H v) = (rightMarked E H (x,y)).card := by
    unfold rightMarked
    rw [←sum_boole]
    apply sum_congr rfl;intro v _
    by_cases hy : v ∈ H <;> simp [arcVal,marked,hy]
  have cheap : ((heavySet E H (x,y)).card:ℝ) ≤
      min ((leftMarked E H (x,y)).card:ℝ) ((rightMarked E H (x,y)).card:ℝ) := by
    unfold heavySet;dsimp only;split
    · rename_i h
      exact_mod_cast le_min (card_image_le) (card_image_le.trans h)
    · rename_i h
      exact_mod_cast le_min (card_image_le.trans (le_of_not_ge h)) card_image_le
  unfold costList
  rw [left,right]
  unfold balanced
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add]
  apply add_le_add cheap
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add]
  apply le_trans (add_le_add (Nat.cast_le.mpr card_image_le) (Nat.cast_le.mpr card_image_le))
  unfold leftLight rightLight
  rw [←sum_boole,←sum_boole,←sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases h : v ∈ H
  · simp [marked,h]
  · by_cases l : (x,v) ∈ E <;> by_cases r : (v,y) ∈ E <;>
      by_cases lc : (x,v) ∈ F <;> by_cases rc : (v,y) ∈ F <;>
      norm_num [arcVal,marked,h,l,r,lc,rc]
#print axioms covering
#print axioms individual
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset Real
variable {V : Type} [Fintype V] [DecidableEq V]

theorem totalMask (E : Finset (V × V)) : vol (arcVal E) = E.card := by
  have eq : vol (arcVal E) = ∑ i : V × V, if i ∈ E then (1:ℝ) else 0 := by
    rw [Fintype.sum_prod_type];rfl
  rw [eq,sum_boole]
  simp

noncomputable def high (E : Finset (V × V)) (τ : ℝ) : Finset V :=
  univ.filter fun x => τ/2 ≤ degree (arcVal E) x

theorem finiteBudget (E F N : Finset (V × V)) (τ : ℝ) (tp : 0 < τ) :
    (∑ i ∈ N, ((balanced E F (high E τ) i).card:ℝ)) ≤
      (Fintype.card V:ℝ)*(E.card+(2*E.card/τ)^2)/2 + 2*τ*(E.card+F.card) := by
  let H := high E τ
  have d (x y) : 0 ≤ arcVal E x y ∧ arcVal E x y ≤ 1 := by unfold arcVal;split <;> norm_num
  have f (x y) : 0 ≤ arcVal F x y := by unfold arcVal;split <;> norm_num
  have m (x) : marked H x = 0 ∨ marked H x = 1 := by unfold marked;split <;> simp
  have hb := markedSize (arcVal E) (marked H) (τ/2) d m (by
    intro i hi
    have e : i ∈ H := by simpa [marked] using hi
    exact (mem_filter.mp e).2)
  have hm : ∑ i, marked H i = H.card := by simp [marked]
  rw [hm,totalMask] at hb
  have size : (H.card:ℝ) ≤ 2*E.card/τ := (le_div_iff₀ tp).mpr (by linarith)
  have light (i) (h : marked H i = 0) :
      incoming (arcVal E) i ≤ τ ∧ outgoing (arcVal E) i ≤ τ := by
    have e : i ∉ H := by simpa [marked] using h
    have lt : degree (arcVal E) i < τ/2 :=
      lt_of_not_ge (fun a => e (mem_filter.mpr ⟨mem_univ _,a⟩))
    unfold degree at lt
    have a : 0 ≤ incoming (arcVal E) i := sum_nonneg (fun j _ => (d j i).1)
    have b : 0 ≤ outgoing (arcVal E) i := sum_nonneg (fun j _ => (d i j).1)
    constructor <;> linarith
  have bound := listBudget (arcVal E) (arcVal F) (marked H) τ d f m light tp.le
  rw [totalMask,totalMask,hm] at bound
  have h : (∑ i ∈ N, ((balanced E F H i).card:ℝ)) ≤
      ∑ i : V × V, ((balanced E F H i).card:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [Fintype.sum_prod_type] at h
  apply (h.trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => individual E F H i j)))).trans
  apply bound.trans
  have s2 := pow_le_pow_left₀ (by positivity) size 2
  linarith only [mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ (Fintype.card V:ℝ))]

def demand (V : Type) [Fintype V] [DecidableEq V] :=
  univ.filter fun p : V × V => p.1 ≠ p.2

theorem demandCard : (demand V).card = Fintype.card V * (Fintype.card V - 1) := by
  have eq : (univ : Finset (V × V)).filter (fun p => p.1=p.2) = univ.image fun x : V => (x,x) := by
    ext ⟨x,y⟩;simp
  have h := card_filter_add_card_filter_not (s:=univ) (fun p : V × V => p.1=p.2)
  rw [eq,card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).1),
    card_univ,card_univ,Fintype.card_prod] at h
  rw [Nat.mul_sub,Nat.mul_one]
  unfold demand;unfold Ne;omega

theorem fixedMaskEntropy (A : Finset (Interior V)) (E F : Finset (V × V))
    (τ : ℝ) (tp : 0 < τ) (ha : A.Nonempty)
    (ok : ∀ P ∈ A, Proper P ∧ (∀ x, P (x,x) = []) ∧ directMask P = E ∧ smallMask P = F)
    (nk : E.card < (Fintype.card V)*(Fintype.card V-1)) :
    let N := ((Fintype.card V)*(Fintype.card V-1)-E.card:ℕ)
    log (A.card:ℝ) ≤ (N:ℝ)*log (((Fintype.card V:ℝ)*(E.card+(2*E.card/τ)^2)/2 +
      2*τ*(E.card+F.card))/(N:ℝ)) := by
  classical
  let make := fun P : ↥A => orderedTable P.val (ok P.val P.property).1
  let S := univ.image make
  have inj : Function.Injective make := fun P Q e => Subtype.ext (congrArg Table.path e)
  have card : S.card = A.card := by
    unfold S;rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  let R := demand V \ E
  have subset : E ⊆ demand V := by
    obtain ⟨P,h⟩ := ha
    rw [←(ok P h).2.2.1]
    exact fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have size : R.card = (Fintype.card V)*(Fintype.card V-1)-E.card := by
    unfold R;rw [card_sdiff_of_subset subset,demandCard]
  have g (T) (m : T ∈ S) (i : V × V) : T.path i ≠ [] ↔ i ∈ R := by
    obtain ⟨P,_,rfl⟩ := mem_image.mp m
    obtain ⟨_,diag,eq,_⟩ := ok _ P.property
    obtain ⟨x,y⟩ := i
    change P.val (x,y) ≠ [] ↔ (x,y) ∈ demand V \ E
    rw [←eq]
    by_cases e : x=y
    · subst y; simp [demand,diag]
    · simp [demand,directMask,e]
  have enc (P) (m : P ∈ S) (Q) (h : Q ∈ S) (eq : P.path = Q.path) : P=Q := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp m
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact congrArg make (Subtype.ext eq)
  have cov (T) (m : T ∈ S) (i) (hi : i ∈ R) :
      ∃ d ∈ balanced E F (high E τ) i, readAt T i d := by
    have non := (g T m i).mpr hi
    obtain ⟨P,_,rfl⟩ := mem_image.mp m
    obtain ⟨pr,_,e,f⟩ := ok _ P.property
    have h := covering P.val pr (high E τ) i non
    rw [e,f] at h;exact h
  have b := maskEntropy S R (balanced E F (high E τ)) enc g cov
    (card_pos.mp (card ▸ card_pos.mpr ha)) (card_pos.mp (by omega))
    _ (finiteBudget E F R τ tp)
  rw [size,card] at b
  exact b
#print axioms finiteBudget
#print axioms fixedMaskEntropy
end KleinSwap.Entropy
