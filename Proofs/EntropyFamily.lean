import EntropyTies
import UnorderedCount
import MaskLimit

namespace KleinSwap.Entropy
open Finset Real BitScale
variable {V : Type} {P : Family V} {x y : V} {a : Route V}

def inside (P : Family V) : Interior V := fun i => ((P i.1 i.2).map Prod.fst).tail

structure Consistent (P : Family V) : Prop where
  walk : ∀ s t, Walk full s t (P s t)
  nd : ∀ s t, (vertices t (P s t)).Nodup
  subs : Closed P

theorem nontrivial (c : Consistent P) (x y : V) : P x y ≠ [] ↔ x ≠ y := by
  constructor
  · intro ne e;subst y
    have nd := c.nd x x
    have aux (p) (h : Walk full x x p) (n : (vertices x p).Nodup) : p=[] := by
      cases h with
      | nil => rfl
      | step _ _ => simp [vertices] at n
    exact ne (aux _ (c.walk x x) nd)
  · intro ne eq
    have h := c.walk x y
    rw [eq] at h;cases h;contradiction

theorem properHead (c : Consistent P) (x y z : V) (l : List V)
    (e : inside P (x,y) = z::l) : inside P (x,z)=[] ∧ inside P (z,y)=l ∧ x ≠ z := by
  have aux (p) (h : Walk full x y p) (eq : P x y = p)
      (v : (p.map Prod.fst).tail = z::l) : inside P (x,z)=[] ∧ inside P (z,y)=l ∧ x ≠ z := by
    cases h with
    | nil => contradiction
    | @step _ u _ q first rest =>
      have init := c.subs x y x u [] [(x,u)] q (.nil _) (.step first (.nil _)) rest eq
      have rem := c.subs x y u y [(x,u)] q [] (.step first (.nil _)) rest (.nil _)
        (by simpa using eq)
      have a : q.map Prod.fst = z::l := v
      cases rest with
      | nil => contradiction
      | step e' more =>
        simp only [List.map_cons,List.cons.injEq] at a
        obtain ⟨rfl,rfl⟩ := a
        simp only [inside,init,rem,List.map_cons,List.map_nil,List.tail_cons]
        exact ⟨trivial,trivial,first⟩
  exact aux _ (c.walk x y) rfl e

def backwards (p : Route V) := p.reverse.map Prod.swap
def reverseTable (P : Family V) : Family V := fun x y => backwards (P y x)
theorem reverseAppend (p q : Route V) :
    backwards (p++q) = backwards q ++ backwards p := by simp [backwards]
theorem twice (p : Route V) : backwards (backwards p) = p := by
  simp [backwards,List.map_map,Function.comp_def]

theorem reversePath (h : Walk full x y a) : Walk full y x (backwards a) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih =>
    simp only [backwards,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact ih.join (.step (Ne.symm e) (.nil _))

theorem nodes (h : Walk full x y a) (ne : a ≠ []) :
    vertices y a = x :: ((a.map Prod.fst).tail ++ [y]) := by
  cases h
  · contradiction
  · rfl

theorem reverseNodes (h : Walk full x y a) :
    vertices x (backwards a) = (vertices y a).reverse := by
  induction h with
  | nil => rfl
  | @step x u t p e tail ih =>
    change vertices x (backwards ([(x,u)] ++ p)) = _
    rw [reverseAppend]
    change (backwards p ++ [(u,x)]).map Prod.fst ++ [x] = (x::vertices t p).reverse
    rw [List.map_append,List.append_assoc,List.reverse_cons,←ih]
    exact (List.append_assoc _ [u] [x]).symm

theorem reverseInterior (h : Walk full x y a) :
    ((backwards a).map Prod.fst).tail = (a.map Prod.fst).tail.reverse := by
  by_cases ne : a = []
  · subst a;rfl
  have neq : backwards a ≠ [] := by simpa [backwards]
  have eq := reverseNodes h
  rw [nodes (reversePath h) neq,nodes h ne,List.reverse_cons,List.reverse_append] at eq
  exact List.append_cancel_right (List.cons.inj eq).2

theorem reverseConsistent (c : Consistent P) : Consistent (reverseTable P) := by
  refine ⟨fun x y => reversePath (c.walk y x),fun x y => ?_,?_⟩
  · unfold reverseTable
    rw [reverseNodes (c.walk y x),List.nodup_reverse]
    exact c.nd y x
  · intro x y u v a b d l m r e
    have eq := congrArg backwards e
    unfold reverseTable at eq
    rw [twice,reverseAppend,reverseAppend,←List.append_assoc] at eq
    have same := c.subs y x v u _ _ _ (reversePath r) (reversePath m) (reversePath l) eq
    unfold reverseTable
    rw [same,twice]

theorem actualProper (c : Consistent P) : Proper (inside P) := by
  refine ⟨properHead c,?_⟩
  intro x y z l e
  have rev (u v) : inside (reverseTable P) (u,v) = (inside P (v,u)).reverse :=
    reverseInterior (c.walk v u)
  have g := properHead (reverseConsistent c) y x z l.reverse (by rw [rev,e];simp)
  rw [rev,rev] at g
  simpa using g

theorem diagonal (c : Consistent P) (x) : inside P (x,x) = [] := by
  have e := not_not.mp (mt (nontrivial c x x).mp (not_not.mpr rfl))
  simp [inside,e]

theorem actualReverse (c : Consistent P) (r : Reversible P) : ReverseOK (inside P) := by
  refine ⟨diagonal c,fun x y => ?_⟩
  change (List.map Prod.fst (P y x)).tail = _
  rw [r x y];exact reverseInterior (c.walk x y)

theorem firstFromNodes (h : Walk full x y a) : (vertices y a).head? = some x := by
  cases h <;> rfl

theorem nodesInj {b : Route V} (h : Walk full x y a) (g : Walk full x y b)
    (eq : vertices y a = vertices y b) : a=b := by
  induction h generalizing b with
  | nil =>
    cases g with
    | nil => rfl
    | step _ _ => have z := congrArg List.length eq;simp [vertices] at z
  | @step x u t p e tail ih =>
    cases g with
    | nil => have z := congrArg List.length eq;simp [vertices] at z
    | @step _ v _ q f rest =>
      have z : vertices t p = vertices t q := (List.cons.inj eq).2
      have same : u=v := Option.some.inj ((firstFromNodes tail).symm.trans
        ((congrArg List.head? z).trans (firstFromNodes rest)))
      subst v;rw [ih rest z]

theorem insideInj {Q : Family V} (cp : Consistent P) (cq : Consistent Q)
    (eq : inside P = inside Q) : P=Q := by
  funext x y
  by_cases ne : x=y
  · subst y
    have emp (R : Family V) (c : Consistent R) : R x x = [] :=
      not_not.mp (mt (nontrivial c x x).mp (not_not.mpr rfl))
    rw [emp P cp,emp Q cq]
  apply nodesInj (cp.walk x y) (cq.walk x y)
  rw [nodes (cp.walk x y) ((nontrivial cp _ _).mpr ne),
      nodes (cq.walk x y) ((nontrivial cq _ _).mpr ne)]
  change x :: (inside P (x,y) ++ [y]) = x :: (inside Q (x,y) ++ [y])
  rw [eq]
#print axioms actualProper
#print axioms insideInj
end KleinSwap.Entropy
