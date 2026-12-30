import EntropyLower
namespace KleinSwap.Entropy
open Finset BitScale
variable {V O H : Type} [DecidableEq O] [DecidableEq H]

def Closed (P : Family V) :=
   ∀ x y u v a b c, Walk full x u a → Walk full u v b → Walk full v y c →
     P x y = a ++ b ++ c → P u v = b

def hubCost (e : Edge (O ⊕ H)) : ℝ :=
  match e with
  | (.inl _,.inl _) => 3
  | _ => 1

def hubPath (f : O → O → H) : Family (O ⊕ H)
  | .inl x,.inl y => if x=y then [] else via (.inl x) (.inr (f x y)) (.inl y)
  | .inr i,y => direct (.inr i) y
  | .inl x,.inr i => direct (.inl x) (.inr i)

theorem hubPricePos (e : Edge (O ⊕ H)) : 1 ≤ hubCost e := by
  rcases e with ⟨a|a,b|b⟩ <;> norm_num [hubCost]

theorem hubOptimal (f : O → O → H) (x y : O ⊕ H) :
    Optimal full hubCost x y (hubPath f x y) := by
  have bound : cost hubCost (hubPath f x y) ≤ 2 := by
    rcases x with x|x <;> rcases y with y|y
    · by_cases h : x=y <;> norm_num [hubPath,h,hubCost,cost,via]
    · norm_num [hubPath,hubCost,cost,direct]
    · norm_num [hubPath,hubCost,cost,direct]
    · by_cases h : x=y <;> norm_num [hubPath,h,hubCost,cost,direct]
  apply priceCheck (strict:=false) hubPricePos one_pos (by linarith)
  · rcases x with x|x <;> rcases y with y|y
    · by_cases h : x=y
      · subst y; simp [hubPath];exact .nil _
      · simp only [hubPath,ite_eq_right h,via]
        exact .step (by simp [full]) (.step (by simp [full]) (.nil _))
    · simp [hubPath,direct];exact .step (by simp [full]) (.nil _)
    · simp [hubPath,direct];exact .step (by simp [full]) (.nil _)
    · by_cases h : x=y
      · subst y;simp [hubPath,direct];exact .nil _
      · simp [hubPath,direct,h];exact .step (by simp [full,h]) (.nil _)
  · intro e;subst y;cases x <;> simp [hubPath,direct]
  · intro ne
    rcases x with x|x <;> rcases y with y|y <;>
      simp [hubPath,direct,hubCost,cost,via] at ne ⊢ <;> simp_all [hubPath,direct,hubCost,cost,via] <;> norm_num
  · intro a _ _
    exact ⟨by linarith [hubPricePos (x,a),hubPricePos (a,y)],by simp⟩

omit [DecidableEq O] [DecidableEq H] in
theorem shortPieces {x y u v : V} {a b c : Route V} (l : Walk full x u a) (m : Walk full u v b)
    (r : Walk full v y c) (size : (a ++ b ++ c).length ≤ 2) :
    (b=[] ∧ u=v) ∨ (b=[(u,v)] ∧ u≠v ∧ (u,v) ∈ a ++ b ++ c) ∨
      (a=[] ∧ c=[] ∧ x=u ∧ v=y) := by
  cases m with
  | nil => exact .inl ⟨rfl,rfl⟩
  | step e h =>
    cases h with
    | nil => exact .inr (.inl ⟨rfl,e,by simp⟩)
    | step _ _ =>
      simp only [List.length_append,List.length_cons] at size
      have emp : a=[] := List.length_eq_zero_iff.mp (by omega)
      have end0 : c=[] := List.length_eq_zero_iff.mp (by omega)
      subst a c
      cases l; cases r;exact .inr (.inr ⟨rfl,rfl,rfl,rfl⟩)

theorem hubDirect (f : O → O → H) (x y u v : O ⊕ H) (mem : (u,v) ∈ hubPath f x y)
    (ne : u ≠ v) : hubPath f u v = [(u,v)] := by
  rcases u with u|u <;> rcases v with v|v
  · rcases x with x|x <;> rcases y with y|y <;> simp [hubPath,direct,via] at mem
    all_goals split at mem <;> simp at mem
  all_goals simp_all [hubPath,direct]

theorem hubClosed (f : O → O → H) : Closed (hubPath f) := by
  intro x y u v a b c l m r p
  have size : (a ++ b ++ c).length ≤ 2 := by
    rw [←p]
    rcases x with x|x <;> rcases y with y|y <;> simp [hubPath,direct,via]
    all_goals split <;> simp
  rcases shortPieces l m r size with ⟨rfl,rfl⟩|⟨h,ne,mem⟩|⟨rfl,rfl,rfl,rfl⟩
  · cases u <;> simp [hubPath,direct]
  · rw [←p] at mem
    exact (hubDirect f x y u v mem ne).trans h.symm
  · simpa using p

theorem hubReversible (f : O → O → H) (sym : ∀ x y, f x y = f y x) :
    Reversible (hubPath f) := by
  intro x y
  rcases x with x|x <;> rcases y with y|y
  · by_cases h : x=y
    · subst y;simp [hubPath]
    · simp [hubPath,via,h,Ne.symm h,sym y x]
  · simp [hubPath,direct]
  · simp [hubPath,direct]
  · by_cases h : x=y
    · subst y;simp [hubPath,direct]
    · simp [hubPath,direct,h,Ne.symm h]
#print axioms hubOptimal
#print axioms hubClosed
#print axioms hubReversible
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset BitScale
abbrev Arcs (n : ℕ) := { p : Fin n × Fin n // p.1 ≠ p.2 }
abbrev Pairs (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }
theorem arcsCard (n : ℕ) : Fintype.card (Arcs n) = n*(n-1) := by
  let e : Fin n ≃ {p : Fin n × Fin n // p.1=p.2} :=
    ⟨fun i => ⟨(i,i),rfl⟩, fun p => p.val.1,fun _ => rfl,
      by rintro ⟨⟨i,j⟩,h⟩;exact Subtype.ext (Prod.ext rfl h)⟩
  have t := Fintype.card_congr e
  rw [Fintype.card_fin] at t
  unfold Arcs
  rw [Fintype.card_subtype_compl (fun p : Fin n × Fin n => p.1 = p.2),←t,
    Fintype.card_prod,Fintype.card_fin,Nat.mul_sub,Nat.mul_one]

theorem pairsCard (n : ℕ) : Fintype.card (Pairs n) = n*(n-1)/2 := by
  let P := fun p : Fin n × Fin n => p.1 < p.2
  let Q := fun p : Fin n × Fin n => p.2 < p.1
  let e : Pairs n ≃ {p // Q p} := Equiv.subtypeEquiv (Equiv.prodComm _ _) (fun _ => Iff.rfl)
  have eq := Fintype.card_congr e
  let S := (univ : Finset (Fin n × Fin n)).filter P
  let T := (univ : Finset (Fin n × Fin n)).filter Q
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun _ h1 h2 =>
    lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have ne : S ∪ T = univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext p; simp only [S,T,P,Q,mem_union,mem_filter,mem_univ,true_and]; omega
  have a : Fintype.card (Arcs n) = S.card + T.card := by
    rw [←card_union_of_disjoint dis,ne]
    exact Fintype.card_subtype _
  have b : Fintype.card (Pairs n) = S.card := Fintype.card_subtype _
  have c : Fintype.card {p // Q p} = T.card := Fintype.card_subtype _
  rw [arcsCard] at a
  omega

theorem distinguishHub {O H : Type} [DecidableEq O] [DecidableEq H]
    {f g : O → O → H} (eq : hubPath f = hubPath g)
    {x y : O} (ne : x ≠ y) : f x y = g x y := by
  have h := congrFun (congrFun eq (.inl x)) (.inl y)
  simpa [hubPath,ne,via] using h

theorem orderedLower (n h : ℕ) (hp : 0 < h) :
    ∃ A : Finset (Family (Fin n ⊕ Fin h)), A.card = h^(n*(n-1)) ∧
     ∀ P ∈ A, Closed P ∧ ∀ x y, Optimal full hubCost x y (P x y) := by
  classical
  let pick (a : Arcs n → Fin h) (x y : Fin n) := if e : x ≠ y then a ⟨(x,y),e⟩ else ⟨0,hp⟩
  let make := fun a => hubPath (pick a)
  have inj : Function.Injective make := by
    intro a b eq; funext j
    obtain ⟨⟨x,y⟩,ne⟩ := j
    have neq : x ≠ y := ne
    simpa [pick,neq] using distinguishHub (f:=pick a) (g:=pick b) eq neq
  refine ⟨univ.image make,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,arcsCard]
  · intro p m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact ⟨hubClosed _,hubOptimal _⟩

theorem unorientedLower (n h : ℕ) (hp : 0 < h) :
    ∃ A : Finset (Family (Fin n ⊕ Fin h)), A.card = h^(n*(n-1)/2) ∧
     ∀ P ∈ A, Reversible P ∧ Closed P ∧ ∀ x y, Optimal full hubCost x y (P x y) := by
  classical
  let pick (a : Pairs n → Fin h) (x y : Fin n) :=
    if l : x < y then a ⟨(x,y),l⟩ else if r : y < x then a ⟨(y,x),r⟩ else ⟨0,hp⟩
  let make := fun a => hubPath (pick a)
  have sym (a : Pairs n → Fin h) (x y : Fin n) : pick a x y = pick a y x := by
    rcases lt_trichotomy x y with h|h|h
    · simp [pick,h,not_lt.mpr h.le]
    · subst x; rfl
    · simp [pick,h,not_lt.mpr h.le]
  have inj : Function.Injective make := by
    intro a b eq;funext j
    obtain ⟨⟨x,y⟩,e⟩ := j
    have lt : x < y := e
    simpa [pick,lt] using distinguishHub (f:=pick a) (g:=pick b) eq lt.ne
  refine ⟨univ.image make,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,pairsCard]
  · intro p m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact ⟨hubReversible _ (sym a),hubClosed _,hubOptimal _⟩
#print axioms orderedLower
#print axioms unorientedLower
end KleinSwap.Entropy
