import SharedWalk
import Undirected

namespace KleinSwap.Grid
open Finset BitScale
abbrev Vertex (L : ℕ) := Fin L × Fin L
abbrev Table (L : ℕ) := Vertex L → Vertex L → Route (Vertex L)
variable {L : ℕ}

def side (s t : Vertex L) : Prop :=
  (s.1 = t.1 ∧ (s.2.val + 1 = t.2.val ∨ t.2.val + 1 = s.2.val)) ∨
  (s.2 = t.2 ∧ (s.1.val + 1 = t.1.val ∨ t.1.val + 1 = s.1.val))

def label (s t : Vertex L) : Fin 4 :=
  if s.1 = t.1 then if s.2.val < t.2.val then 0 else 1
  else if s.1.val < t.1.val then 2 else 3

theorem labelInj {s t u : Vertex L} (a : side s t) (b : side s u)
    (h : label s t = label s u) : t = u := by
  unfold label at h
  unfold side at a b
  split_ifs at h <;> apply Prod.ext <;> omega

structure Consistent (T : Table L) : Prop where
  walk : ∀ s t, Walk side s t (T s t)
  simple : ∀ s t, (vertices t (T s t)).Nodup
  segment : ∀ s t x y a b c, T s t = a ++ b ++ c →
    Walk side s x a → Walk side x y b → Walk side y t c → T x y = b

def Strict (T : Table L) := ∃ w : Edge (Vertex L) → ℝ,
  (∀ a b, side a b → 0 < w (a,b)) ∧ ∀ s t, Unique side w s t (T s t)

def Reversible (T : Table L) := ∀ s t, T s t = revPath (T t s)

def direction (T : Table L) (st : Vertex L × Vertex L) : Fin 4 :=
  match T st.1 st.2 with | [] => 0 | (x,y)::_ => label x y

theorem noCircuit {T : Table L} (c : Consistent T) (s : Vertex L) :
    T s s = [] := by
  have w := c.walk s s
  have nd := c.simple s s
  generalize T s s = p at *
  cases w with
  | nil => rfl
  | step e tail => simp [vertices] at nd

theorem readHead {T : Table L} (c : Consistent T) {s t : Vertex L} (ne : s ≠ t) :
    ∃ x, side s x ∧ T s t = (s,x)::T x t ∧ direction T (s,t) = label s x := by
  have walk := c.walk s t
  generalize h : T s t = p at walk
  cases walk with
  | nil => contradiction
  | @step _ x _ p e tail =>
    have eq := c.segment s t x t [(s,x)] p [] (by simpa using h) (.step e (.nil _)) tail (.nil _)
    refine ⟨x,e,by rw [eq],?_⟩
    simp [direction,h]

theorem recover {T U : Table L} (a : Consistent T) (b : Consistent U)
    (h : direction T = direction U) : T = U := by
  have aux (n : ℕ) (x t : Vertex L) (hx : (T x t).length ≤ n) : T x t = U x t := by
    induction n generalizing x with
    | zero =>
      have eq : T x t = [] := List.eq_nil_of_length_eq_zero (by omega)
      have w := a.walk x t
      rw [eq] at w
      cases w
      exact eq.trans (noCircuit b _).symm
    | succ n ih =>
      by_cases e : x = t
      · subst x; rw [noCircuit a,noCircuit b]
      obtain ⟨y,g,k,d⟩ := readHead a e
      obtain ⟨z,g',k',d'⟩ := readHead b e
      have yz := labelInj g g' (by rw [←d,←d',h])
      subst z
      rw [k,k']
      rw [k,List.length_cons] at hx
      rw [ih y (by omega)]
  funext x t
  exact aux _ _ _ le_rfl

theorem consistentCount {A : Type} [Fintype A] (T : A → Table L)
    (ok : ∀ a, Consistent (T a)) (inj : Function.Injective T) :
    Fintype.card A ≤ 4^((L^2)^2) := by
  have code : Function.Injective (fun a => direction (T a)) :=
    fun a b h => inj (recover (ok a) (ok b) h)
  simpa [Vertex,Fintype.card_fun,pow_two] using Fintype.card_le_of_injective _ code

abbrev Arc (L : ℕ) := {e : Edge (Vertex L) // side e.1 e.2}
instance sideDec (s t : Vertex L) : Decidable (side s t) := by unfold side; infer_instance
instance arcFinite (L : ℕ) : Fintype (Arc L) := by unfold Arc; infer_instance

theorem arcBound (L : ℕ) : Fintype.card (Arc L) ≤ (L^2)*4 := by
  let tag := fun e : Arc L => (e.val.1,label e.val.1 e.val.2)
  have inj : Function.Injective tag := by
    rintro ⟨⟨a,b⟩,p⟩ ⟨⟨x,y⟩,q⟩ eq
    obtain ⟨ax,e⟩ := Prod.mk.inj eq
    change a=x at ax
    subst x
    exact Subtype.ext (Prod.ext rfl (labelInj p q e))
  simpa [Vertex,pow_two] using Fintype.card_le_of_injective _ inj
#print axioms consistentCount
#print axioms arcBound
end KleinSwap.Grid

namespace KleinSwap.Grid
open Finset BitScale
variable {L : ℕ}
def useCount (T : Table L) (e : Edge (Vertex L)) : ℕ :=
  ∑ i : Edge (Vertex L), (T i.1 i.2).count e

theorem costInc (w : Edge (Vertex L) → ℝ) (p : Route (Vertex L)) :
    cost w p = ∑ e, w e * ((p.count e : ℕ):ℝ) := by
  induction p with
  | nil => simp [cost]
  | cons x p ih =>
    change w x + cost w p = _
    rw [ih]
    simp [List.count_cons,mul_add,mul_ite,sum_add_distrib,add_comm]

theorem costTotal (w : Edge (Vertex L) → ℝ) (T : Table L) :
    (∑ i : Edge (Vertex L), cost w (T i.1 i.2)) = ∑ e, w e * (useCount T e:ℝ) := by
  simp only [costInc,useCount,Nat.cast_sum,mul_sum]
  rw [sum_comm]

theorem bounded {T : Table L} (u : Strict T) (e : Edge (Vertex L)) :
    useCount T e ≤ (L^2)^2 := by
  obtain ⟨w,pos,best⟩ := u
  have h (i : Edge (Vertex L)) (_ : i ∈ (univ : Finset _)) : (T i.1 i.2).count e ≤ 1 := by
    have nd := ((simpleEquiv pos).mpr (best i.1 i.2)).2.1.of_append_left
    have small (p : Route (Vertex L)) (hp : p.Nodup) : p.count e ≤ 1 := by
      induction p with
      | nil => simp
      | cons x p ih =>
        obtain ⟨no,n⟩ := List.nodup_cons.mp hp
        by_cases ax : x = e
        · subst x; simp [List.count_eq_zero_of_not_mem no]
        · simpa [List.count_cons,ax,Ne.symm ax] using ih n
    exact small _ (List.Nodup.of_map Prod.fst nd)
  simpa [useCount,Edge,Vertex,pow_two] using sum_le_sum h

theorem uniqueRecover {T U : Table L} (a : Strict T) (b : Strict U)
    (eq : ∀ e : Arc L, useCount T e.val = useCount U e.val) : T = U := by
  obtain ⟨w,pos,best⟩ := a
  obtain ⟨v,pv,other⟩ := b
  have all (e : Edge (Vertex L)) : useCount T e = useCount U e := by
    by_cases h : side e.1 e.2
    · exact eq ⟨e,h⟩
    · unfold useCount
      apply sum_congr rfl
      intro i _
      have l : e ∉ T i.1 i.2 := fun he => h (walked (best _ _).1 he)
      have r : e ∉ U i.1 i.2 := fun he => h (walked (other _ _).1 he)
      simp [List.count_eq_zero_of_not_mem l,List.count_eq_zero_of_not_mem r]
  have total := costTotal w T
  simp_rw [all] at total
  rw [←costTotal] at total
  have le (i : Edge (Vertex L)) (_ : i ∈ (univ : Finset _)) :
      cost w (T i.1 i.2) ≤ cost w (U i.1 i.2) :=
    (uniqueByOpt.mp (best _ _)).1.2 _ (other _ _).1
  funext x y
  by_contra ne
  have strict := (best x y).2 _ (other x y).1 ne
  exact (sum_lt_sum le ⟨(x,y),mem_univ _,strict⟩).ne total

theorem strictCount {A : Type} [Fintype A] (T : A → Table L)
    (ok : ∀ a, Strict (T a)) (inj : Function.Injective T) :
    Fintype.card A ≤ ((L^2)^2+1)^(L^2*4) := by
  let enc := fun (a : A) (e : Arc L) =>
    (⟨useCount (T a) e.val,Nat.lt_succ_of_le (bounded (ok a) _)⟩ : Fin ((L^2)^2+1))
  have code : Function.Injective enc := by
    intro a b h
    apply inj
    apply uniqueRecover (ok a) (ok b)
    exact fun e => congrArg Fin.val (congrFun h e)
  have le := Fintype.card_le_of_injective _ code
  rw [Fintype.card_fun,Fintype.card_fin] at le
  exact le.trans (Nat.pow_le_pow_right (by omega) (arcBound L))
#print axioms strictCount
end KleinSwap.Grid
