import Review
import EntropyBounds
namespace KleinSwap.Entropy
open Finset BitScale
variable {V : Type} {G : V → V → Prop}
abbrev Family (V : Type) := V → V → Route V

def Strict (G : V → V → Prop) (P : Family V) :=
   ∃ w : Edge V → ℝ, (∀ x y, G x y → 0 < w (x,y)) ∧ ∀ x y, Unique G w x y (P x y)

def Split (P : Family V) (a : V × V → V) :=
  ∀ x y, P x y = P x (a (x,y)) ++ P (a (x,y)) y ∧
    (1 < (P x y).length → 0 < (P x (a (x,y))).length ∧ 0 < (P (a (x,y)) y).length)

theorem selfEmpty {P : Family V} {w : Edge V → ℝ}
    (positive : ∀ x y, G x y → 0 < w (x,y)) (best : ∀ x y, Unique G w x y (P x y))
    (x : V) : P x x = [] := by
  have nd := ((simpleEquiv positive).mpr (best x x)).2.1
  have h : ∀ p, Walk G x x p → (vertices x p).Nodup → p = [] := by
    intro p walk simple
    cases walk with
    | nil => rfl
    | step e _ => simp [vertices] at simple
  exact h _ (best x x).1 nd

theorem existence {P : Family V} (h : Strict G P) : ∃ a, Split P a := by
  obtain ⟨w,pos,best⟩ := h
  have each (q : V × V) : ∃ v, P q.1 q.2 = P q.1 v ++ P v q.2 ∧
      (1 < (P q.1 q.2).length → 0 < (P q.1 v).length ∧ 0 < (P v q.2).length) := by
    obtain ⟨x,y⟩ := q
    dsimp
    by_cases small : (P x y).length ≤ 1
    · exact ⟨y,by rw [selfEmpty pos best y,List.append_nil],by omega⟩
    · have aux (p : Route V) (eq : P x y = p) (walk : Walk G x y p) :
          ∃ v, P x y = P x v ++ P v y ∧
            (1 < (P x y).length → 0 < (P x v).length ∧ 0 < (P v y).length) := by
        cases walk with
        | nil => rw [eq] at small; simp at small
        | @step i v j rest e tail =>
          have direct : Walk G x v [(x,v)] := .step e (.nil _)
          have first := uniqueSegment (.nil x) direct tail (show Unique G w x y
            ([] ++ [(x,v)] ++ rest) by simpa only [eq,List.nil_append,List.cons_append] using best x y)
          have second := uniqueSegment direct tail (.nil y) (by simpa only [eq,List.append_nil,List.cons_append,List.nil_append] using best x y)
          have f := (uniqueByOpt.mp (best x v)).2 _ (uniqueByOpt.mp first).1
          have s := (uniqueByOpt.mp (best v y)).2 _ (uniqueByOpt.mp second).1
          refine ⟨v,by rw [f,s];exact eq,?_⟩
          rw [eq,f,s]
          simp
      exact aux _ rfl (best x y).1
  choose a h using each
  exact ⟨a,fun x y => h (x,y)⟩

variable [Fintype V] [DecidableEq V]
def left (a : V × V → V) (p : V × V) := (p.1,a p)
def right (a : V × V → V) (p : V × V) := (a p,p.2)
def hist (a : V × V → V) (e : V × V) :=
   ∑ p, ((if left a p = e then 1 else 0) + (if right a p = e then 1 else 0) : ℕ)

theorem histValue (a : V × V → V) (f : V × V → ℝ) :
    ∑ e, (hist a e : ℝ)*f e = ∑ p, (f (left a p) + f (right a p)) := by
  simp only [hist,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp [add_mul,ite_mul,sum_add_distrib]

theorem histMass (a : V × V → V) :
    ∑ e, hist a e = 2*Fintype.card (V × V) := by
  unfold hist
  rw [sum_comm]
  simp [sum_add_distrib,mul_comm]

theorem splitTransfer {P : Family V} {a b : V × V → V}
    (s : Strict G P) (t : Split P a) (eq : hist a = hist b) : ∀ x y,
      P x y = P x (b (x,y)) ++ P (b (x,y)) y := by
  obtain ⟨w,pos,best⟩ := s
  let d := fun i : V × V => cost w (P i.1 i.2)
  have h (i : V × V) : d i = d (left a i) + d (right a i) := by
    exact (congrArg (cost w) (t i.1 i.2).1).trans (cost_join w _ _)
  have e : ∑ i,d i = ∑ i, (d (left b i)+d (right b i)) := by
    rw [sum_congr rfl (fun i _ => h i),←histValue,eq,histValue]
  have le (i : V × V) (_ : i ∈ univ) : d i ≤ d (left b i)+d (right b i) :=
    ((uniqueByOpt.mp (best i.1 i.2)).1.2 _
      ((best i.1 (b i)).1.join (best (b i) i.2).1)).trans_eq (cost_join w _ _)
  intro x y
  have win := (sum_eq_sum_iff_of_le le).mp e (x,y) (mem_univ _)
  by_contra ne
  have lt := (best x y).2 _ ((best x (b (x,y))).1.join (best (b (x,y)) y).1) ne
  rw [cost_join] at lt
  exact (ne_of_lt lt) win
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset BitScale
variable {V : Type} {G : V → V → Prop} [Fintype V] [DecidableEq V]

def shortMask (P : Family V) (q : V × V) : Bool := decide ((P q.1 q.2).length ≤ 1)
omit [Fintype V] [DecidableEq V] in
theorem shortEq {P : Family V} (s : Strict G P) (x y : V) (h : (P x y).length ≤ 1)
    (ne : x ≠ y) : P x y = [(x,y)] := by
  obtain ⟨w,_,best⟩ := s
  have aux (l : Route V) (h : l.length ≤ 1) (walk : Walk G x y l) : l = [(x,y)] := by
    cases walk with
    | nil => exact (ne rfl).elim
    | step e tail =>
      cases tail with
      | nil => rfl
      | step _ _ => simp at h
  exact aux _ h (best x y).1

theorem strictRecover {P Q : Family V} {a b : V × V → V}
    (s : Strict G P) (u : Strict G Q) (t : Split P a) (v : Split Q b)
    (eq : hist a = hist b) (mask : shortMask P = shortMask Q) : P = Q := by
  have other := splitTransfer s t eq
  have aux (m : ℕ) (x y) (h : (Q x y).length ≤ m) : P x y = Q x y := by
    induction m generalizing x y with
    | zero =>
      have q : Q x y = [] := by simpa using h
      obtain ⟨w,pos,win⟩ := u
      have both := (win x y).1
      rw [q] at both
      cases both
      obtain ⟨z,positive,best⟩ := s
      exact (selfEmpty positive best _).trans q.symm
    | succ m ih =>
      by_cases short : (Q x y).length ≤ 1
      · by_cases same : x=y
        · subst y
          obtain ⟨w,pos,win⟩ := u
          obtain ⟨z,positive,best⟩ := s
          exact (selfEmpty positive best _).trans (selfEmpty pos win _).symm
        have sp : (P x y).length ≤ 1 := by
          have r := congrFun mask (x,y)
          simpa [shortMask,short] using r
        exact (shortEq s x y sp same).trans (shortEq u x y short same).symm
      · have g := (v x y).2 (by omega)
        have eqLen := congrArg List.length (v x y).1
        rw [List.length_append] at eqLen
        have f := ih x (b (x,y)) (by omega)
        have r := ih (b (x,y)) y (by omega)
        exact (other x y).trans ((congrArg₂ List.append f r).trans (v x y).1.symm)
  exact funext fun x => funext fun y => aux _ x y le_rfl

def unary : List ℕ → List Bool
| [] => []
| x::xs => List.replicate x true ++ false::unary xs

theorem unaryLength (l : List ℕ) : (unary l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [unary,ih];omega

theorem chunk {x y : ℕ} {a b : List Bool}
    (h : List.replicate x true ++ false::a = List.replicate y true ++ false::b) :
    x=y ∧ a=b := by
  induction x generalizing y with
  | zero => cases y <;> simp_all [List.replicate_succ]
  | succ x ih =>
    cases y with
    | zero => simp [List.replicate_succ] at h
    | succ y =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1,(ih h).2⟩

theorem unaryInj : Function.Injective unary := by
  intro a b
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons x l => cases x <;> simp [unary,List.replicate_succ]
  | cons x l ih =>
    cases b with
    | nil => cases x <;> simp [unary,List.replicate_succ]
    | cons y r =>
      intro h
      obtain ⟨e,f⟩ := chunk (show List.replicate x true ++ false::unary l =
        List.replicate y true ++ false::unary r from h)
      rw [e,ih f]

theorem strictCount (A : Finset (Family V)) (strict : ∀ P ∈ A, Strict G P) :
    A.card ≤ 2^(4*(Fintype.card V)^2) := by
  classical
  let k := Fintype.card (V × V)
  let index := (Fintype.equivFin (V × V)).symm
  choose mid chosen using fun P : ↥A => existence (strict _ P.property)
  let row := fun P : ↥A => List.ofFn (fun i => hist (mid P) (index i))
  let data := fun P => unary (row P)
  have len (P) : (data P).length = 3*k := by
    rw [show data P = unary (row P) from rfl,unaryLength]
    unfold row
    rw [List.sum_ofFn,List.length_ofFn,Equiv.sum_comp index,histMass]
    unfold k
    omega
  let bits := fun P (j : Fin (3*k)) => (data P).get (Fin.cast (len P).symm j)
  let record := fun P : ↥A => (shortMask P.val, bits P)
  have inj : Function.Injective record := by
    intro P Q h
    have first := (Prod.mk.inj h).1
    have same := (Prod.mk.inj h).2
    have read (R : ↥A) : List.ofFn (bits R) = data R := by
      apply List.ext_get
      · rw [List.length_ofFn]; exact (len R).symm
      · intro i hi hj
        simp [bits]
    have un : row P = row Q := unaryInj ((read P).symm.trans
      ((congrArg List.ofFn same).trans (read Q)))
    have agree : hist (mid P) = hist (mid Q) := by
      have hh := List.ofFn_injective un
      funext x
      obtain ⟨j,rfl⟩ := index.surjective x
      exact congrFun hh j
    exact Subtype.ext (strictRecover (strict _ P.property) (strict _ Q.property)
      (chosen P) (chosen Q) agree first)
  have h := Fintype.card_le_of_injective record inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,←pow_add,k] at h
  convert h using 1
  congr 1
  ring
#print axioms strictRecover
#print axioms strictCount
end KleinSwap.Entropy
