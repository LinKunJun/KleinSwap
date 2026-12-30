import EntropyFamily
namespace KleinSwap.Entropy
open BitScale Finset
variable {V : Type} [DecidableEq V] {P : Family V}

def retainW (P : Family V) (e : Edge V) : ℝ := if P e.1 e.2 = [e] then 1 else 3

theorem retainSym (r : Reversible P) (x y : V) : retainW P (x,y) = retainW P (y,x) := by
  have eq : P x y = [(x,y)] ↔ P y x = [(y,x)] :=
    ⟨fun h => by simp [r x y,h], fun h => by rw [r y x,h];rfl⟩
  simp only [retainW,eq]

theorem retainMin (P : Family V) (p : Route V) : (p.length:ℝ) ≤ cost (retainW P) p := by
  induction p with
  | nil => simp [cost]
  | cons e l ih =>
    have u : 1 ≤ retainW P e := by unfold retainW;split <;> norm_num
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith

theorem retained (c : Consistent P) (x y : V) (h : (P x y).length ≤ 2) :
    Optimal full (retainW P) x y (P x y) := by
  refine ⟨c.walk x y, fun q w => ?_⟩
  have mn := retainMin P q
  have aux (p : Route V) (a : Walk full x y p) (e : P x y = p) (l : p.length ≤ 2) :
      cost (retainW P) p ≤ cost (retainW P) q := by
    cases a with
    | nil => simp [cost]; exact le_trans (by positivity) mn
    | @step _ u _ s f g =>
      cases g with
      | nil =>
        have nz : q ≠ [] := by intro z;subst q;cases w;exact f rfl
        have k : (1:ℝ) ≤ q.length := by exact_mod_cast List.length_pos_iff.mpr nz
        simpa [cost,retainW,e] using k.trans mn
      | @step _ v _ t i j =>
        have z : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at l;omega)
        subst t;cases j
        have b := c.subs x y x u [] [(x,u)] [(u,y)] (.nil _) (.step f (.nil _)) (.step i (.nil _)) e
        have d := c.subs x y u y [(x,u)] [(u,y)] [] (.step f (.nil _)) (.step i (.nil _)) (.nil _) e
        have bd : cost (retainW P) [(x,u),(u,y)] = 2 := by norm_num [cost,retainW,b,d]
        rw [bd]
        cases w with
        | nil => exact False.elim (((nontrivial c x x).mp (by rw [e];simp)) rfl)
        | step _ w' =>
          cases w' with
          | nil => norm_num [cost,retainW,e]
          | step _ _ => apply le_trans _ mn;simp;norm_num;linarith
  exact aux _ (c.walk x y) rfl h
#print axioms retained

theorem deleteLong (c : Consistent P) (S : Finset (V × V)) (H : Finset V) :
    ∃ drop : Finset (V × V), drop ⊆ S ∧
    drop.card ≤ (S.filter fun e => ¬ ∃ v ∈ H, inside P e = [v]).card ∧
    ∃ w : Edge V → ℝ, (∀ e, 1 ≤ w e) ∧ (Reversible P → ∀ x y, w (x,y) = w (y,x)) ∧
      ∀ e ∈ S \ drop, Optimal full w e.1 e.2 (P e.1 e.2) := by
  let drop := S.filter fun e => 2 < (P e.1 e.2).length
  refine ⟨drop,filter_subset _ _,card_le_card ?_,retainW P,?_,retainSym,?_⟩
  · intro e he
    obtain ⟨mem,len⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem,?_⟩
    rintro ⟨v,_,eq⟩
    have z := congrArg List.length eq
    simp only [inside,List.length_tail,List.length_map,List.length_cons,List.length_nil] at z
    omega
  · intro e;unfold retainW;split <;> norm_num
  · intro e he
    obtain ⟨mem,ok⟩ := mem_sdiff.mp he
    exact retained c _ _ (le_of_not_gt fun gt => ok (mem_filter.mpr ⟨mem,gt⟩))
#print axioms deleteLong
end KleinSwap.Entropy
