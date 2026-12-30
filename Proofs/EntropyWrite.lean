import EntropyWeight
namespace KleinSwap.Entropy
open Real Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {L : Layout I V}
def actOf {s : Finset (Bool × V)} : Symbol s → Instr
  | .inl j => .ordinary j.val.1
  | .inr (.inl (false,d,_)) => .ordinary d
  | .inr (.inl (true,d,_)) => .parent d
  | .inr (.inr _) => .skipped
def entryOf {s : Finset (Bool × V)} (v : V) : Symbol s → V
  | .inl j => j.val.2
  | .inr (.inl (_,_,u)) => u
  | .inr (.inr _) => v

theorem shortRecord (S : Table I V L) (R F : Finset I) (tr : Truncations S F)
    (live : ∀ i, S.path i ≠ [] ↔ i ∈ R)
    (lists : I → Finset (Bool × V))
    (cover : ∀ i ∈ R, ∃ d, (d,S.nbr i d) ∈ lists i)
    (v : V) (b : ℝ) (bp : 1 ≤ b) (np : 0 < (Fintype.card V:ℝ)) :
    ∃ c : ∀ i : ↥R, Symbol (lists i.val),
    Valid S (fun i => if h : i ∈ R then actOf (c ⟨i,h⟩) else .direct)
      (fun i => if h : i ∈ R then entryOf v (c ⟨i,h⟩) else v) ∧
    ((F.card/54:ℕ):ℝ)*(log (Fintype.card V)-6*log b) ≤
      ∑ i : ↥R, log (wt (Fintype.card V) b (c i)) := by
  classical
  have bp' : 0 < b := by linarith
  choose usual hu using fun i : ↥R => cover i.val i.property
  let d := fun i => if h : i ∈ R then usual ⟨i,h⟩ else false
  obtain ⟨a,e,P,B,D,valid,_,count,p,b1,skip,norm⟩ := encode S F tr d
  have ex (i : ↥R) : ∃ c : Symbol (lists i.val), actOf c = a i.val ∧
      (a i.val ≠ .skipped → entryOf v c = e i.val) ∧
      (if i.val ∈ D then log (Fintype.card V) else 0) -
        (if i.val ∈ P ∪ B ∪ D then 2*log b else 0) ≤ log (wt (Fintype.card V) b c) := by
    have ne := (live i.val).mpr i.property
    by_cases hd : i.val ∈ D
    · refine ⟨.inr (.inr ()),((skip _).mpr hd).symm,by simp [(skip _).mpr hd],?_⟩
      simp [hd,wt,log_div np.ne' (pow_pos bp' 2).ne',log_pow]
    have ns := mt (skip i.val).mp hd
    by_cases t : i.val ∈ P ∪ B ∪ D
    · have bound : (0:ℝ) - 2*log b ≤ log (1/b^2) := by
        rw [log_div one_ne_zero (pow_pos bp' 2).ne',log_pow];simp
      cases h : a i.val with
      | direct => exact (ne ((valid.direct _).mpr h)).elim
      | skipped => contradiction
      | ordinary q =>
        exact ⟨.inr (.inl (false,q,e i.val)),rfl,fun _ => rfl,by simpa only [hd,t,↓reduceIte,wt] using bound⟩
      | parent q =>
        exact ⟨.inr (.inl (true,q,e i.val)),rfl,fun _ => rfl,by simpa only [hd,t,↓reduceIte,wt] using bound⟩
    have h := norm i.val (fun m => t (mem_union_left _ (mem_union_left _ m)))
      (fun m => t (mem_union_left _ (mem_union_right _ m))) hd ne
    simp only [d,dite_eq_left i.property] at h
    refine ⟨.inl ⟨_,hu i⟩,h.symm,fun _ => valid.ordinary _ _ h,?_⟩
    simp only [hd,t,↓reduceIte,wt,log_one,sub_zero,le_refl]
  choose c hc using ex
  refine ⟨c,?_,?_⟩
  · have eq : (fun i => if h : i ∈ R then actOf (c ⟨i,h⟩) else .direct) = a := by
      funext i
      split
      · exact (hc _).1
      · exact ((valid.direct _).mp (not_not.mp (mt (live i).mp (by assumption)))).symm
    rw [eq]
    apply entryRelabel valid
    intro i u h
    have mem := (live i).mp (mt (valid.direct i).mp u)
    rw [dite_eq_left mem]
    exact ((hc ⟨i,mem⟩).2.1 h).symm
  · apply le_trans _ (sum_le_sum (s:=univ) fun i _ => (hc i).2.2)
    let U := P ∪ B ∪ D
    have sub : D ⊆ R := fun i m => (live i).mp (fun z => by
      have q := (valid.direct i).mp z;rw [(skip i).mpr m] at q;contradiction)
    have card : (R ∩ U).card ≤ 3*D.card :=
      (card_le_card inter_subset_right).trans (by unfold U;have := card_union_le P B
                                                  have := card_union_le (P ∪ B) D
                                                  omega)
    have eq (f : I → ℝ) : ∑ i : ↥R,f i = ∑ i ∈ R,f i := sum_attach R f
    rw [sum_sub_distrib,eq (fun i => if i ∈ D then log (Fintype.card V) else 0),
      eq (fun i => if i ∈ U then 2*log b else 0),←sum_filter,←sum_filter]
    simp only [sum_const,nsmul_eq_mul,filter_mem_eq_inter,inter_eq_right.mpr sub,←count]
    have h : ((R ∩ U).card:ℝ) ≤ 3*D.card := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_right h (log_nonneg bp)]
#print axioms shortRecord
end KleinSwap.Entropy
