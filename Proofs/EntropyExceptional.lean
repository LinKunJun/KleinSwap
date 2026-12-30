import EntropyBalanced
namespace KleinSwap.Entropy
open Finset Real

def dig (a : Instr) : Fin 8 := match a with
 | .ordinary false => 0
 | .ordinary true => 1
 | .parent false => 2
 | .parent true => 3
 | .direct => 4
 | .skipped => 5

theorem digInj : Function.Injective dig := by
  rintro (_ | (_ | _) | (_ | _) | _) (_ | (_ | _) | (_ | _) | _) h <;> simp_all [dig]

theorem upperSlope {n x : ℝ} (np : 0 < n) (b : 2000 ≤ log n) (xp : 0 < x) :
    log x ≤ log n - log (log n) + 5 + x*log n/(64*n) := by
  have bp : 0 < log n := by linarith
  have t := log_le_sub_one_of_pos (by positivity : 0 < x*log n/(64*n))
  rw [log_div (by positivity) (by positivity),log_mul xp.ne' bp.ne',
      log_mul (by norm_num : (64:ℝ) ≠ 0) np.ne'] at t
  have l := log_pow 2 6
  norm_num at l
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith

theorem numerical {n s k f t q z : ℝ} (np : 0 < n) (b : 2000 ≤ log n) (size : log n ≤ s)
    (kp : 0 ≤ k) (tp : 0 ≤ t) (qp : 0 ≤ q)
    (eq : k+t+q=s) (rounded : f ≤ 54*(t+1))
    (large : 1000*s ≤ k*log n ∨ 1000*s ≤ f*log n)
    (one : z ≤ q*(log n - log (log n) + 5) + k*log n/32) :
    z + s*log 8 ≤ s * (main n - 1) := by
  have bp : 0 < log n := by linarith
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl := log_pow 2 3
  norm_num at hl
  have ln : log (log n) ≤ log n/4 := by
    have r := log_le_sub_one_of_pos (show 0 < log n / 8 by positivity)
    rw [log_div bp.ne' (by norm_num : (8:ℝ) ≠ 0)] at r
    linarith only [r,b,l,hl]
  have pen : 12*s ≤ (k+t)*(log n-log (log n)+5)-k*log n/32 := by
    have weak : 12*s ≤ 11/16*((k+t)*log n) := by
      rcases large with leg|leg
      · linarith only [leg,mul_nonneg tp bp.le,size,b]
      · linarith only [leg,mul_nonneg kp bp.le,size,b,mul_le_mul_of_nonneg_right rounded bp.le]
    linarith only [weak,kp,tp,mul_le_mul_of_nonneg_left ln (add_nonneg kp tp),mul_nonneg tp bp.le,mul_nonneg kp bp.le]
  unfold main
  have sp : 0 ≤ s := by linarith
  linarith only [one,pen,sp,mul_le_mul_of_nonneg_left l sp,
    congrArg (fun a : ℝ => s*a) hl,
    congrArg (fun a : ℝ => a*(log n-log (log n)+5)) eq]

variable {I V X : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
variable {L : Layout I V}
def dirs (S : Finset I) (T : Table I V L) := S.filter fun i => T.path i = []
def live (S : Finset I) (a : I → Instr) :=
  S.filter fun i => a i ≠ .direct ∧ a i ≠ .skipped

omit [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem entryRelabel {S : Table I V L} {a : I → Instr} {e f : I → V} (h : Valid S a e)
    (same : ∀ i, a i ≠ .direct → a i ≠ .skipped → e i = f i) :
    Valid S a f := by
  refine ⟨h.direct,?_,?_,h.skipped⟩
  · intro i d g
    rw [←same i (by simp [g]) (by simp [g])]
    exact h.ordinary i d g
  · intro i d g
    rw [←same i (by simp [g]) (by simp [g])]
    exact h.parent i d g

theorem exceptionalFiber (A : Finset X) (tab : X → Table I V L)
    (F : X → Finset I) (S : Finset I) (lists : Finset I → I → Finset V)
    (ha : A.Nonempty) (hn : 2000 ≤ log (Fintype.card V:ℝ)) (size : log (Fintype.card V:ℝ) ≤ S.card)
    (inj : ∀ a ∈ A, ∀ b ∈ A, (tab a).path=(tab b).path → a=b)
    (outside : ∀ a ∈ A, ∀ i, i ∉ S → (tab a).path i = [])
    (cover : ∀ a ∈ A, ∀ i ∈ S, (tab a).path i ≠ [] → ∀ d, (tab a).nbr i d ∈ lists (dirs S (tab a)) i)
    (budget : ∀ E ⊆ S, ∑ i ∈ S, (lists E i).card ≤ 2*Fintype.card V*E.card)
    (large : ∀ a ∈ A, 1000*(S.card:ℝ) ≤ ((dirs S (tab a)).card:ℝ)*log (Fintype.card V:ℝ) ∨
       1000*(S.card:ℝ) ≤ ((F a).card:ℝ)*log (Fintype.card V:ℝ))
    (act : I → Instr)
    (code : ∀ a ∈ A, ∃ e, Valid (tab a) act e ∧ (S.filter fun i => act i = .skipped).card = (F a).card/54) :
    log (A.card:ℝ) + S.card*log 8 ≤ S.card * (main (Fintype.card V)-1) := by
  classical
  let n := (Fintype.card V:ℝ)
  have np : 0 < n := by
    by_contra! h
    have g : n = 0 := le_antisymm h (by unfold n;positivity)
    change 2000 ≤ log n at hn
    norm_num [g] at hn
  have bp : 0 < log n := by unfold n; linarith
  let E := S.filter fun i => act i = .direct
  let T := S.filter fun i => act i = .skipped
  let Q := live S act
  have sub : Q ⊆ S := filter_subset _ _
  have inv (a : X) (m : a ∈ A) : dirs S (tab a) = E := by
    obtain ⟨e,h,_⟩ := code a m
    unfold dirs E;exact filter_congr fun i _ => h.direct i
  choose e valid using fun a : ↥A => code _ a.property
  have hm (a : ↥A) (i : ↥Q) : e a i ∈ lists E i := by
    have h := (valid a).1
    obtain ⟨mem,d,f⟩ := mem_filter.mp i.property
    have ne := mt (h.direct i.val).mp d
    have g := cover _ a.property _ mem ne
    rw [inv _ a.property] at g
    cases ha : act i.val with
    | direct => contradiction
    | skipped => contradiction
    | ordinary t => exact (h.ordinary i.val t ha) ▸ g t
    | parent t => exact (h.parent i.val t ha).1 ▸ g t
  let z := fun a (i : ↥Q) => (⟨e a i, hm a i⟩ : ↥(lists E i))
  have mon : Function.Injective z := by
    intro a b h
    have same (i) (hd : act i ≠ .direct) (hs : act i ≠ .skipped) : e a i = e b i := by
      have m : i ∈ S := by
        by_contra no
        exact hd (((valid a).1.direct i).mp (outside _ a.property i no))
      let j : ↥Q := ⟨i,mem_filter.mpr ⟨m,hd,hs⟩⟩
      exact congrArg Subtype.val (congrFun h j)
    exact Subtype.ext (inj _ a.property _ b.property
      (decodeAll _ _ _ _ (entryRelabel (valid a).1 same) (valid b).1))
  have cardinal := Fintype.card_le_of_injective _ mon
  simp only [Fintype.card_coe,Fintype.card_pi] at cardinal
  rw [show (∏ i : ↥Q, (lists E i).card) = ∏ i ∈ Q, (lists E i).card from prod_attach Q (fun i => (lists E i).card)] at cardinal
  let v := fun i => ((lists E i).card:ℝ)
  obtain ⟨x,m⟩ := ha
  have vp (i) (q : i ∈ Q) : 0 < v i :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,hm ⟨x,m⟩ ⟨i,q⟩⟩)
  have upper := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (show A.Nonempty from ⟨x,m⟩)))
    (show (A.card:ℝ) ≤ ∏ i ∈ Q, v i by unfold v;exact_mod_cast cardinal)
  rw [log_prod (fun i hi => (vp i hi).ne')] at upper
  have small := sum_le_sum (s:=Q) fun i hi => upperSlope np hn (vp i hi)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at small
  have vbudget : ∑ i ∈ Q, v i ≤ 2*n*E.card := by
    have q := sum_le_sum_of_subset (f:=fun i => (lists E i).card) sub
    unfold n v; exact_mod_cast q.trans (budget E (filter_subset _ _))
  have portion : (∑ i ∈ Q, v i*log n/(64*n)) ≤ E.card * log n/32 := by
    simp only [div_eq_mul_inv,←sum_mul]
    have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right vbudget bp.le)
      (show 0 ≤ (64*n)⁻¹ by positivity)
    apply t.trans
    apply le_of_eq; field_simp; ring
  have partition : (E.card:ℝ)+T.card+Q.card=S.card := by
    have d : Disjoint E T := disjoint_left.mpr fun i u v => by
      have h := (mem_filter.mp u).2; have h' := (mem_filter.mp v).2;rw [h] at h';contradiction
    have g : Disjoint (E ∪ T) Q := by
      apply disjoint_left.mpr
      intro i h q
      rcases mem_union.mp h with h|h
      · exact (mem_filter.mp q).2.1 (mem_filter.mp h).2
      · exact (mem_filter.mp q).2.2 (mem_filter.mp h).2
    have un : (E ∪ T) ∪ Q = S := by ext; simp [E,T,Q,live];tauto
    exact_mod_cast (show E.card+T.card+Q.card=S.card by rw [←card_union_of_disjoint d,
      ←card_union_of_disjoint g,un])
  have count : T.card = (F x).card/54 := by obtain ⟨_,_,y⟩ := code _ m;exact y
  have rounded : ((F x).card:ℝ) ≤ 54*(T.card+1:ℝ) := by
    exact_mod_cast (show (F x).card ≤ 54*(T.card+1) by omega)
  have lg := large _ m
  rw [inv _ m] at lg
  exact numerical np hn size (by positivity) (by positivity) (by positivity) partition
    rounded lg (by linarith only [upper,small,portion])
#print axioms exceptionalFiber
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset Real
variable {I V X : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
variable {L : Layout I V}

theorem genericExceptional (A : Finset X) (tab : X → Table I V L)
    (F : X → Finset I) (S : Finset I) (lists : Finset I → I → Finset V)
    (ha : A.Nonempty) (hn : 2000 ≤ log (Fintype.card V:ℝ)) (size : log (Fintype.card V:ℝ) ≤ S.card)
    (inj : ∀ a ∈ A, ∀ b ∈ A, (tab a).path=(tab b).path → a=b)
    (outside : ∀ a ∈ A, ∀ i, i ∉ S → (tab a).path i = [])
    (trunc : ∀ a ∈ A, Nonempty (Truncations (tab a) (F a)))
    (cover : ∀ a ∈ A, ∀ i ∈ S, (tab a).path i ≠ [] → ∀ d, (tab a).nbr i d ∈ lists (dirs S (tab a)) i)
    (budget : ∀ E ⊆ S, ∑ i ∈ S, (lists E i).card ≤ 2*Fintype.card V*E.card)
    (large : ∀ a ∈ A, 1000*(S.card:ℝ) ≤ ((dirs S (tab a)).card:ℝ)*log (Fintype.card V:ℝ) ∨
       1000*(S.card:ℝ) ≤ ((F a).card:ℝ)*log (Fintype.card V:ℝ)) :
    log (A.card:ℝ) ≤ S.card * (main (Fintype.card V)-1) := by
  classical
  have ex (a : ↥A) : ∃ act entry, Valid (tab a) act entry ∧
      (S.filter fun i => act i = .skipped).card = (F a).card/54 := by
    obtain ⟨T⟩ := trunc _ a.property
    obtain ⟨act,e,_,_,D,valid,_,sz,_,_,om,_⟩ := encode (tab a) (F a) T (fun _ => false)
    have eq : S.filter (fun i => act i = .skipped) = D := by
      ext i
      rw [mem_filter,om]
      exact and_iff_right_of_imp fun m => by
        by_contra no
        have g := (valid.direct _).mp (outside _ a.property i no)
        rw [(om _).mpr m] at g;contradiction
    exact ⟨act,e,valid,eq ▸ sz⟩
  choose act entry hc using ex
  let key := fun a (i : ↥S) => dig (act a i)
  let part := fun w : (↥S → Fin 8) => univ.filter fun a : ↥A => key a = w
  have grand : (∑ w, (part w).card) = A.card := by
    simpa [part] using sum_card_fiberwise_eq_card_filter univ univ key
  obtain ⟨x,m⟩ := ha
  obtain ⟨z,_,best⟩ := exists_max_image univ (fun w => (part w).card) ⟨key ⟨x,m⟩,mem_univ _⟩
  have pos : 0 < (part z).card := lt_of_lt_of_le
    (card_pos.mpr (show (part (key ⟨x,m⟩)).Nonempty from ⟨⟨x,m⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
    (best _ (mem_univ _))
  obtain ⟨a,g⟩ := card_pos.mp pos
  have same (b) (hb : b ∈ part z) : act b = act a := by
    funext i
    by_cases h : i ∈ S
    · exact digInj (congrFun ((mem_filter.mp hb).2.trans (mem_filter.mp g).2.symm) ⟨i,h⟩)
    · exact (((hc b).1.direct _).mp (outside _ b.property i h)).trans
        (((hc a).1.direct _).mp (outside _ a.property i h)).symm
  have upper := exceptionalFiber (part z) (fun a : ↥A => tab a) (fun a => F a) S lists
    ⟨a,g⟩ hn size
    (fun i _ j _ eq => Subtype.ext (inj _ i.property _ j.property eq))
    (fun i _ => outside _ i.property) (fun i _ => cover _ i.property) budget
    (fun i _ => large _ i.property) (act a) (by
      intro i m
      rw [←same _ m]
      exact ⟨entry i,hc i⟩)
  have total := sum_le_sum best
  rw [grand,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,smul_eq_mul] at total
  have count : (A.card:ℝ) ≤ 8^S.card * ((part z).card:ℝ) := by exact_mod_cast total
  have logBound := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (show A.Nonempty from ⟨x,m⟩))) count
  rw [log_mul (by positivity) (by exact_mod_cast pos.ne'),log_pow] at logBound
  linarith
#print axioms genericExceptional
end KleinSwap.Entropy
