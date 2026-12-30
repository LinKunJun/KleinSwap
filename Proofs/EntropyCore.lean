import AnalysisBounds
namespace KleinSwap.Entropy
open Finset
abbrev Role := Fin 3
variable {I : Type} [Fintype I] [DecidableEq I]
omit [Fintype I] in
def scramble (i : I) (x y : Role) (f : I → Role) : I → Role :=
  fun a => if a = i then Equiv.swap x y (f a) else f a
omit [Fintype I] in
theorem scramble_inv (i : I) (x y : Role) :
    Function.Involutive (scramble i x y) := by
  intro f
  funext a
  by_cases h : a=i <;> simp [scramble,h]

def pins (a b c : I) (f : I → Role) := (f a,f b,f c)

theorem uniform (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u v : Role × Role × Role) :
    (∑ f : I → Role, if pins a b c f = u then 1 else 0 : ℕ) =
    (∑ f : I → Role, if pins a b c f = v then 1 else 0 : ℕ) := by
  let flip (i : I) (x y : Role) := Function.Involutive.toPerm _ (scramble_inv i x y)
  let e := ((flip a u.1 v.1).trans (flip b u.2.1 v.2.1)).trans (flip c u.2.2 v.2.2)
  rw [←Equiv.sum_comp e (fun f => if pins a b c f = v then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro f _
  change _ = if pins a b c (scramble c u.2.2 v.2.2
    (scramble b u.2.1 v.2.1 (scramble a u.1 v.1 f))) = v then 1 else 0
  obtain ⟨u1,u2,u3⟩ := u
  obtain ⟨v1,v2,v3⟩ := v
  simp only [pins,scramble,Ne.symm hab,Ne.symm hac,Ne.symm hbc,hab,hac,hbc,
    ↓reduceIte,Prod.mk.injEq,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]

theorem prob27 (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    27 * (∑ f : I → Role, if pins a b c f = (0,1,2) then 1 else 0 : ℕ) =
      Fintype.card (I → Role) := by
  let z (u : Role × Role × Role) := ∑ f : I → Role, if pins a b c f = u then (1:ℕ) else 0
  have h : ∑ u, z u = ∑ _u : Role × Role × Role, z (0,1,2) :=
    sum_congr rfl fun u _ => uniform a b c hab hac hbc u _
  rw [sum_const,card_univ,show Fintype.card (Role × Role × Role) = 27 by decide,
    smul_eq_mul] at h
  change 27 * z _ = _
  rw [←h]
  unfold z
  rw [sum_comm]
  simp

theorem omit54 (F : Finset I) (parent other : I → I) (read : I → Bool)
    (distinct : ∀ i ∈ F, parent i ≠ other i ∧ parent i ≠ i ∧ other i ≠ i) :
    ∃ (lbl : I → Role) (endB : Bool) (D : Finset I), D ⊆ F ∧ D.card = F.card / 54 ∧
      ∀ i ∈ D, lbl (parent i) = 0 ∧ lbl (other i) = 1 ∧ lbl i = 2 ∧ read i = endB := by
  classical
  let hit := fun (f : (I → Role) × Bool) (i : I) =>
     pins (parent i) (other i) i f.1 = (0,1,2) ∧ read i = f.2
  let chosen := fun f => F.filter (hit f)
  have row (i : I) (hi : i ∈ F) : 27 * (∑ f, if hit f i then (1:ℕ) else 0) =
      Fintype.card (I → Role) := by
    obtain ⟨a,b,c⟩ := distinct i hi
    rw [Fintype.sum_prod_type]
    have simple (f : I → Role) :
        (∑ x : Bool, if hit (f,x) i then (1:ℕ) else 0) =
        if pins (parent i) (other i) i f = (0,1,2) then 1 else 0 := by
      by_cases h : pins (parent i) (other i) i f = (0,1,2) <;> simp [hit,h]
    simp_rw [simple]
    exact prob27 _ _ _ a b c
  have lower : 27 * (∑ f, (chosen f).card) = F.card * Fintype.card (I → Role) := by
    simp only [chosen,card_filter]
    rw [sum_comm,mul_sum,sum_congr rfl row,sum_const,smul_eq_mul]
  obtain ⟨f,_,h⟩ := exists_max_image univ (fun f => (chosen f).card)
    ⟨(fun _ => 0,false),mem_univ _⟩
  have bound := sum_le_sum h
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,smul_eq_mul] at bound
  have hp : 0 < Fintype.card (I → Role) := Fintype.card_pos
  have g : F.card ≤ 54 * (chosen f).card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [lower,bound]
  obtain ⟨D,sub,size⟩ := exists_subset_card_eq (show F.card / 54 ≤ (chosen f).card by omega)
  refine ⟨f.1,f.2,D,sub.trans (filter_subset _ _),size,fun i hi => ?_⟩
  obtain ⟨h1,h2⟩ := (mem_filter.mp (sub hi)).2
  simp only [pins,Prod.mk.injEq] at h1
  exact ⟨h1.1,h1.2.1,h1.2.2,h2⟩
#print axioms omit54
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I]

/-- pair p read at side d reports y. The other truncation and the end at
which to read it depend only on p,d,y. In particular they need no stored index. -/
structure Layout (I V : Type) where
  other : I → Bool → V → I × Bool
  child : I → Bool → V → V → I × Bool
  orient : I → Bool → V → List V → List V

/-- Interiors are stored in a fixed orientation for each pair. orient
turns the residual interior back to the correct reading direction. -/
structure Table (I V : Type) (L : Layout I V) where
  path : I → List V
  nbr : I → Bool → V
  decode : ∀ i d, path i ≠ [] →
    path i = L.orient i d (nbr i d)
      (path (L.other i d (nbr i d)).1)
  shorter : ∀ i d, path i ≠ [] →
    (path (L.other i d (nbr i d)).1).length < (path i).length

variable {L : Layout I V}

omit [Fintype I] [DecidableEq I] in
theorem decodeNeighbor (S T : Table I V L)
    (direct : ∀ i, S.path i = [] ↔ T.path i = [])
    (read : ∀ i, S.path i ≠ [] → ∃ d, S.nbr i d = T.nbr i d) :
    S.path = T.path := by
  have aux (m : ℕ) (i : I) (h : (S.path i).length ≤ m) : S.path i = T.path i := by
    induction m generalizing i with
    | zero =>
      have emp : S.path i = [] := by simpa using h
      exact emp.trans ((direct i).mp emp).symm
    | succ m ih =>
      by_cases emp : S.path i = []
      · exact emp.trans ((direct i).mp emp).symm
      obtain ⟨d,e⟩ := read i emp
      have sub := S.shorter i d emp
      have lower := ih _ (show (S.path (L.other i d (S.nbr i d)).1).length ≤ m by omega)
      rw [S.decode i d emp,T.decode i d (mt (direct i).mpr emp),lower,e]
  exact funext fun i => aux _ i le_rfl

inductive Instr where
| direct
| ordinary (d : Bool)
| parent (d : Bool)
| skipped
deriving DecidableEq

def children (S : Table I V L) (i : I) (d : Bool) :=
  let y := S.nbr i d
  let b := L.other i d y
  L.child i d y (S.nbr b.1 b.2)

structure Valid (S : Table I V L) (act : I → Instr) (entry : I → V) : Prop where
  direct : ∀ i, S.path i = [] ↔ act i = .direct
  ordinary : ∀ i d, act i = .ordinary d → S.nbr i d = entry i
  parent : ∀ i d, act i = .parent d →
    S.nbr i d = entry i ∧
    act (L.other i d (entry i)).1 = .ordinary (L.other i d (entry i)).2 ∧
    S.nbr (children S i d).1 (children S i d).2 = entry i
  skipped : ∀ j, act j = .skipped → ∃ i d, act i = .parent d ∧ (children S i d).1 = j

omit [Fintype I] [DecidableEq I] in
theorem decodeAll (S T : Table I V L) (act : I → Instr) (entry : I → V)
    (hs : Valid S act entry) (ht : Valid T act entry) :
    S.path = T.path := by
  refine decodeNeighbor S T (fun i => (hs.direct i).trans (ht.direct i).symm) ?_
  intro j ne
  cases a : act j with
  | direct => exact (ne ((hs.direct j).mpr a)).elim
  | ordinary d => exact ⟨d,(hs.ordinary j d a).trans (ht.ordinary j d a).symm⟩
  | parent d => exact ⟨d,(hs.parent j d a).1.trans (ht.parent j d a).1.symm⟩
  | skipped =>
    obtain ⟨i,d,ap,eq⟩ := hs.skipped j a
    obtain ⟨sm,bo,vs⟩ := hs.parent i d ap
    obtain ⟨tm,_,vt⟩ := ht.parent i d ap
    have same : children S i d = children T i d := by
      unfold children
      dsimp only
      rw [sm,tm,hs.ordinary _ _ bo,ht.ordinary _ _ bo]
    rw [←same] at vt
    rw [eq] at vs vt
    exact ⟨_,vs.trans vt.symm⟩
#print axioms decodeAll
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] {L : Layout I V}

/-- Chosen parent and sibling of each truncation. The two valid deletions
of one parent exchange sibling and child. -/
structure Truncations (S : Table I V L) (F : Finset I) where
  p : I → I
  d : I → Bool
  distinct : ∀ i ∈ F,
    let b := L.other (p i) (d i) (S.nbr (p i) (d i))
    p i ≠ b.1 ∧ p i ≠ i ∧ b.1 ≠ i
  nondirect : ∀ i ∈ F,
    let b := L.other (p i) (d i) (S.nbr (p i) (d i))
    S.path (p i) ≠ [] ∧ S.path b.1 ≠ [] ∧ S.path i ≠ []
  child : ∀ i ∈ F, (children S (p i) (d i)).1 = i
  forced : ∀ i ∈ F, S.nbr (children S (p i) (d i)).1 (children S (p i) (d i)).2 =
    S.nbr (p i) (d i)
  cross : ∀ i ∈ F, ∀ j ∈ F, p i = p j → d i ≠ d j →
    (L.other (p i) (d i) (S.nbr (p i) (d i))).1 = j

theorem encode (S : Table I V L) (F : Finset I) (T : Truncations S F)
    (usual : I → Bool) :
    ∃ (act : I → Instr) (entry : I → V) (P B D : Finset I),
      Valid S act entry ∧ D ⊆ F ∧ D.card = F.card / 54 ∧
      P.card ≤ D.card ∧ B.card ≤ D.card ∧
      (∀ i, act i = .skipped ↔ i ∈ D) ∧
      ∀ i, i ∉ P → i ∉ B → i ∉ D → S.path i ≠ [] → act i = .ordinary (usual i) := by
  classical
  let sib := fun i => L.other (T.p i) (T.d i) (S.nbr (T.p i) (T.d i))
  obtain ⟨lbl,db,D,sub,size,paint⟩ :=
    omit54 F T.p (fun i => (sib i).1) (fun i => (sib i).2) T.distinct
  let P := D.image T.p
  let B := D.image (fun i => (sib i).1)
  have pcolor (i) (hi : i ∈ P) : lbl i = 0 := by
    obtain ⟨j,m,rfl⟩ := mem_image.mp hi
    exact (paint j m).1
  have bcolor (i) (hi : i ∈ B) : lbl i = 1 := by
    obtain ⟨j,m,rfl⟩ := mem_image.mp hi
    exact (paint j m).2.1
  have dcolor (i) (hi : i ∈ D) : lbl i = 2 := (paint i hi).2.2.1
  have notPB (i) (h : i ∈ P) : i ∉ B :=
    fun b => (by decide : (0:Role) ≠ 1) ((pcolor _ h).symm.trans (bcolor _ b))
  have notPD (i) (h : i ∈ P) : i ∉ D :=
    fun b => (by decide : (0:Role) ≠ 2) ((pcolor _ h).symm.trans (dcolor _ b))
  have notBD (i) (h : i ∈ B) : i ∉ D :=
    fun b => (by decide : (1:Role) ≠ 2) ((bcolor _ h).symm.trans (dcolor _ b))
  have fromP (i) : ∃ j, i ∈ P → j ∈ D ∧ T.p j = i := by
    by_cases h : i ∈ P
    · obtain ⟨j,m,e⟩ := mem_image.mp h
      exact ⟨j,fun _ => ⟨m,e⟩⟩
    · exact ⟨i,fun m => (h m).elim⟩
  choose which chooseWhich using fromP
  have sameDir (j) (m : j ∈ D) : T.d (which (T.p j)) = T.d j := by
    obtain ⟨k,e⟩ := chooseWhich _ (show T.p j ∈ P from mem_image_of_mem _ m)
    by_contra ne
    have g : (sib (which (T.p j))).1 = j := T.cross _ (sub k) _ (sub m) e ne
    exact notBD j (mem_image.mpr ⟨_,k,g⟩) m
  let side := fun i => if i ∈ P then T.d (which i) else if i ∈ B then db else usual i
  let entry := fun i => S.nbr i (side i)
  let act := fun i => if S.path i = [] then Instr.direct else if i ∈ D then Instr.skipped
    else if i ∈ P then Instr.parent (side i) else Instr.ordinary (side i)
  have parent (j) (m : j ∈ D) : act (T.p j) = .parent (T.d j) := by
    have h : T.p j ∈ P := mem_image_of_mem _ m
    simp [act,(T.nondirect j (sub m)).1,h,notPD _ h,side,sameDir j m]
  have skip (i) : act i = .skipped ↔ i ∈ D := by
    by_cases m : i ∈ D
    · simp [act,m,(T.nondirect i (sub m)).2.2]
    · by_cases p : i ∈ P <;> by_cases h : S.path i = [] <;> simp [act,m,p,h]
  refine ⟨act,entry,P,B,D,?_,sub,size,card_image_le,card_image_le,skip,?_⟩
  · constructor
    · intro i
      unfold act
      by_cases m : i ∈ D <;> by_cases p : i ∈ P <;> by_cases h : S.path i = [] <;> simp [m,p,h]
    · intro i d h
      unfold act at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h; rfl
    · intro i d h
      have pi : i ∈ P := by
        by_contra none
        by_cases x : S.path i = [] <;> by_cases y : i ∈ D <;> simp [act,x,y,none] at h
      obtain ⟨j,m,rfl⟩ := mem_image.mp pi
      rw [parent j m] at h
      cases h
      have e : entry (T.p j) = S.nbr (T.p j) (T.d j) := by simp [entry,side,pi,sameDir j m]
      rw [e]
      refine ⟨rfl,?_,T.forced _ (sub m)⟩
      have bm : (sib j).1 ∈ B := mem_image_of_mem _ m
      have pn : (sib j).1 ∉ P := fun g => notPB _ g bm
      have nn : S.path (sib j).1 ≠ [] := (T.nondirect _ (sub m)).2.1
      change act (sib j).1 = .ordinary (sib j).2
      simp [act,nn,notBD _ bm,pn,side,bm,(paint j m).2.2.2]
    · intro j h
      have m := (skip j).mp h
      exact ⟨T.p j,T.d j,parent j m,T.child j (sub m)⟩
  · intro i p b d ne
    simp [act,p,b,d,ne,side]
#print axioms encode
end KleinSwap.Entropy
