import Affine
namespace KleinSwap.Affine
open Finset
open scoped Pointwise
variable {q k n : ℕ} [NeZero q]

def choices (S : Finset (ZMod q)) : ℕ → Finset (ZMod q)
  | 0 => {0}
  | n+1 => S + choices S n

theorem realize (S : Finset (ZMod q)) {a : ZMod q} (h : a ∈ choices S n) :
    ∃ f : Fin n → ZMod q, (∀ i, f i ∈ S) ∧ ∑ i, f i = a := by
  induction n generalizing a with
  | zero =>
    simp [choices] at h
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [h]⟩
  | succ n ih =>
    rw [choices] at h
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp h
    obtain ⟨f,mem,sum⟩ := ih hc
    let g : Fin (n+1) → ZMod q := Fin.cons b f
    refine ⟨g,fun i => ?_,?_⟩
    · cases i using Fin.cases with
      | zero => simpa [g] using hb
      | succ i => simpa [g] using mem i
    · rw [Fin.sum_univ_succ]; simp [g,sum]

theorem growth (hp : q.Prime) (S : Finset (ZMod q)) (ne : S.Nonempty) (n : ℕ) :
    min q (1+n*(S.card-1)) ≤ (choices S n).card := by
  have pp := hp.pos
  have sp := card_pos.mpr ne
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    have nh : (choices S n).Nonempty := card_pos.mp (by omega)
    rw [choices,Nat.succ_mul]
    exact le_trans (by omega) (ZMod.cauchy_davenport hp ne nh)

noncomputable def lineSum (w : Edge (V q k) → ℝ) (b : ZMod q) :=
  ∑ i : Fin k, layer w i.val b

theorem noAlternative [NeZero k] {und : Bool} {S : Finset (ZMod q)}
    (w : Edge (V q k) → ℝ) (b : ZMod q)
    (best : ∀ d ∈ S, lineSum w d ≤ lineSum w b)
    (short : ∀ x, Unique (graph und) w (pt k 0 x) (pt k k (x+k*b)) (affine k x b))
    (f : Fin k → ZMod q) (mem : ∀ i, f i ∈ S) (same : ∑ i, f i = (k:ZMod q)*b) :
    ∀ i, f i = b := by
  intro a
  by_contra h
  let alt := fun d : Fin k => fun i : Fin k => f (i+d)
  have strict (d : Fin k) : lineSum w b < ∑ i : Fin k, layer w i.val (alt d i) := by
    have point (x : ZMod q) : cost w (affine k x b) < cost w (trip k k 0 x (alt d)) := by
      apply (short x).2
      · have eq : ∑ j, alt d j = (k:ZMod q)*b :=
          (Equiv.sum_comp (Equiv.addRight d) f).trans same
        simpa [eq] using tripWalk und (alt d) 0 x (k:=k) (by simp)
      · intro eq
        have hf := sameTrip k k 0 x (fun _ => b) (alt d) eq
        have t := congrFun hf (a-d)
        apply h
        simpa [alt] using t.symm
    have u := Finset.sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun x _ => point x)
    unfold affine at u
    rw [average,average] at u
    simpa only [Nat.zero_add,lineSum] using u
  have total := Finset.sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun d _ => strict d)
  have cyclic (i : Fin k) :
      ∑ d, layer w i.val (alt d i) = ∑ d, layer w i.val (f d) :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => layer w i.val (f j))
  apply (not_le.mpr total)
  rw [Finset.sum_comm]
  simp_rw [cyclic]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun d _ => best _ (mem d))

theorem upper (hp : q.Prime) (hk : 2 ≤ k) {und : Bool} {S : Finset (ZMod q)}
    (h : Good k und S) : S.card ≤ 1 + (q-1)/k := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨w,_,_,short⟩ := h
    by_cases hs : S.card ≤ 1
    · exact hs.trans (Nat.le_add_right _ _)
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨b,hb,best⟩ := Finset.exists_max_image S (lineSum w) ne
    let rem := fun u : ZMod q => ((n+1:ℕ):ZMod q)*b-u
    have dis : Disjoint (choices S n) ((S.erase b).image rem) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
      obtain ⟨f,hf,eq⟩ := realize S hx
      obtain ⟨diff,ok⟩ := mem_erase.mp hyy
      let g : Fin (n+1) → ZMod q := Fin.cons y f
      have mem (i : Fin (n+1)) : g i ∈ S := by
        cases i using Fin.cases with
        | zero => simpa [g] using ok
        | succ i => simpa [g] using hf i
      have same : ∑ i, g i = ((n+1:ℕ):ZMod q)*b := by
        rw [Fin.sum_univ_succ]
        simp [g,eq,rem]
      exact diff (by simpa [g] using noAlternative w b best (short _ hb) g mem same 0)
    have cap := card_le_univ (choices S n ∪ (S.erase b).image rem)
    have inj : Function.Injective rem := by intro x y eq; unfold rem at eq; exact sub_right_inj.mp eq
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_erase_of_mem hb,ZMod.card] at cap
    have lo := growth hp S ne n
    have q1 := hp.pos
    have on : S.card-1 ≤ (q-1)/(n+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<n+1)).mpr
      rw [Nat.mul_succ,mul_comm (S.card-1) n]
      omega
    omega
#print axioms upper
end KleinSwap.Affine
