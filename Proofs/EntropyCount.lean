import EntropyHubs
namespace KleinSwap.Entropy
open Finset Real

variable {I V : Type} [Fintype I] [DecidableEq I] {L : Layout I V}

/-- Cost of a family of finite lists. A log-tangent proof of AM-GM avoids
any external entropy bound. -/
theorem listCost (f : I → ℝ) (M : ℝ) (mf : ∀ i, 0 < f i)
    (size : ∑ i, f i ≤ M) (pos : 0 < (Fintype.card I : ℝ)) :
    log (∏ i,f i) ≤ (Fintype.card I:ℝ)*log (M / (Fintype.card I:ℝ)) := by
  let t := M / (Fintype.card I:ℝ)
  have ne : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ];exact_mod_cast pos)
  have gt := (sum_pos (fun i _ => mf i) ne).trans_le size
  have tp : 0 < t := div_pos gt pos
  have b (i) : log (f i) ≤ log t + f i / t - 1 := by
    have g := log_le_sub_one_of_pos (div_pos (mf i) tp)
    rw [log_div (mf i).ne' tp.ne'] at g
    linarith
  rw [log_prod (fun i _ => (mf i).ne')]
  apply (sum_le_sum fun i _ => b i).trans
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one]
  have eq : ∑ i, f i/t = (∑ i,f i)/t := by simp [div_eq_mul_inv,sum_mul]
  have e : ∑ i,f i/t ≤ (Fintype.card I:ℝ) := by
    rw [eq]
    apply (div_le_iff₀ tp).mpr
    simpa [t,mul_div_cancel₀ _ pos.ne'] using size
  change _ ≤ _*log t
  linarith

def readAt (S : Table I V L) (i : I) (d : Bool × V) := S.nbr i d.1 = d.2

theorem maskCount (A : Finset (Table I V L)) (N : Finset I)
    (lists : I → Finset (Bool × V))
    (inj : ∀ S ∈ A, ∀ T ∈ A, S.path = T.path → S = T)
    (mask : ∀ S ∈ A, ∀ i, S.path i ≠ [] ↔ i ∈ N)
    (cover : ∀ S ∈ A, ∀ i ∈ N, ∃ d ∈ lists i, readAt S i d) :
    A.card ≤ ∏ i ∈ N, (lists i).card := by
  classical
  have g (a : ↥A) (i : ↥N) : ∃ d : ↥(lists i.val), readAt a.val i.val d.val := by
    obtain ⟨d,m,e⟩ := cover _ a.property _ i.property
    exact ⟨⟨d,m⟩,e⟩
  choose e h using g
  have mon : Function.Injective e := by
    intro a b eq
    refine Subtype.ext (inj _ a.property _ b.property (decodeNeighbor _ _ ?_ ?_))
    · intro i
      exact not_iff_not.mp ((mask _ a.property i).trans (mask _ b.property i).symm)
    · intro i ne
      let j : ↥N := ⟨i,(mask _ a.property i).mp ne⟩
      have ea := h a j
      rw [eq] at ea
      exact ⟨_,ea.trans (h b j).symm⟩
  have t := Fintype.card_le_of_injective e mon
  simp only [Fintype.card_pi,Fintype.card_coe] at t
  exact t.trans_eq (prod_attach N (fun i => (lists i).card))

theorem maskEntropy (A : Finset (Table I V L)) (N : Finset I)
    (lists : I → Finset (Bool × V))
    (inj : ∀ S ∈ A, ∀ T ∈ A, S.path = T.path → S = T)
    (mask : ∀ S ∈ A, ∀ i, S.path i ≠ [] ↔ i ∈ N)
    (cover : ∀ S ∈ A, ∀ i ∈ N, ∃ d ∈ lists i, readAt S i d)
    (aa : A.Nonempty) (nn : N.Nonempty)
    (W : ℝ) (budget : ∑ i ∈ N, ((lists i).card:ℝ) ≤ W) :
    log (A.card:ℝ) ≤ (N.card:ℝ)*log (W / (N.card:ℝ)) := by
  have bound : (A.card:ℝ) ≤ ∏ i ∈ N, ((lists i).card:ℝ) := by
    exact_mod_cast maskCount A N lists inj mask cover
  have pos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr aa
  apply (log_le_log pos bound).trans
  let f := fun i => ((lists i).card:ℝ)
  have p (i : ↥N) : 0 < f i := by
    obtain ⟨a,m⟩ := aa
    obtain ⟨d,h,_⟩ := cover _ m _ i.property
    unfold f
    exact_mod_cast (show 0 < (lists i).card from card_pos.mpr ⟨d,h⟩)
  have q := listCost (fun i : ↥N => f i) W p
    ((sum_attach N f).le.trans budget) (by rw [Fintype.card_coe]; exact_mod_cast card_pos.mpr nn)
  rw [Fintype.card_coe] at q
  have e : (∏ i : ↥N, f i) = ∏ i ∈ N, f i := prod_attach N f
  rw [e] at q
  exact q
#print axioms maskEntropy
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset Real
variable {I V : Type} [Fintype I] [DecidableEq I] {L : Layout I V}

theorem duplicated (A : Finset (Table I V L)) (N : Finset I)
    (lists aux : I → Finset (Bool × V))
    (inj : ∀ S ∈ A, ∀ T ∈ A, S.path = T.path → S = T)
    (mask : ∀ S ∈ A, ∀ i, S.path i ≠ [] ↔ i ∈ N)
    (cover : ∀ S ∈ A, ∀ i ∈ N, ∃ d ∈ lists i, readAt S i d)
    (many : ℕ) (special : ∀ S ∈ A, ∃ D ⊆ N, many ≤ D.card ∧
      ∀ i ∈ D, ∃ d ∈ aux i, readAt S i d) :
    A.card * 2^many ≤ ∏ i ∈ N, ((lists i).card + (aux i).card) := by
  classical
  choose D sub size marks using fun S : ↥A => special _ S.property
  let Key := fun i : ↥N => ↥(lists i.val) ⊕ ↥(aux i.val)
  let Ent := (S : ↥A) × (↥(D S) → Bool)
  let val := fun i (d : Key i) => Sum.elim Subtype.val Subtype.val d
  have offer (z : Ent) (i : ↥N) :
      ∃ d : Key i, readAt z.1.val i.val (val i d) ∧
        ∀ h : i.val ∈ D z.1, d.isRight = z.2 ⟨i.val,h⟩ := by
    obtain ⟨d,m,ok⟩ := cover _ z.1.property _ i.property
    by_cases h : i.val ∈ D z.1
    · obtain ⟨a,w,g⟩ := marks _ _ h
      cases e : z.2 ⟨i.val,h⟩
      · exact ⟨.inl ⟨d,m⟩,ok,fun _ => e.symm⟩
      · exact ⟨.inr ⟨a,w⟩,g,fun _ => e.symm⟩
    · exact ⟨.inl ⟨d,m⟩,ok,fun g => (h g).elim⟩
  choose code hc using offer
  have mon : Function.Injective code := by
    rintro ⟨S,u⟩ ⟨T,v⟩ eq
    have same : S=T := by
      refine Subtype.ext (inj _ S.property _ T.property (decodeNeighbor _ _ ?_ ?_))
      · intro i
        exact not_iff_not.mp ((mask _ S.property i).trans (mask _ T.property i).symm)
      · intro i ne
        let j : ↥N := ⟨i,(mask _ S.property i).mp ne⟩
        have e := (hc ⟨S,u⟩ j).1
        rw [eq] at e
        exact ⟨_,e.trans (hc ⟨T,v⟩ j).1.symm⟩
    subst T
    have ff : u=v := by
      funext i
      let j : ↥N := ⟨i.val, sub S i.property⟩
      have e := (hc ⟨S,u⟩ j).2 i.property
      rw [eq] at e
      exact e.symm.trans ((hc ⟨S,v⟩ j).2 i.property)
    rw [ff]
  have t := Fintype.card_le_of_injective code mon
  simp only [Ent,Key,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Fintype.card_pi,Fintype.card_sum] at t
  have lower := sum_le_sum (s:=univ) fun S _ => Nat.pow_le_pow_right (by decide : 0 < 2) (size S)
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at lower
  exact (lower.trans t).trans_eq (prod_attach N (fun i => (lists i).card + (aux i).card))

theorem ratioBound {A B S δ : ℝ} (ap : 0 < A) (bp : 0 < B)
    (loss : log A ≤ log B - δ*S) :
    A/B ≤ exp (-δ*S) := by
  rw [← log_le_iff_le_exp (div_pos ap bp),log_div ap.ne' bp.ne']
  linarith
#print axioms duplicated
#print axioms ratioBound
end KleinSwap.Entropy
