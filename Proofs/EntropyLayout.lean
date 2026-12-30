import EntropyCount
import EntropyTies
namespace KleinSwap.Entropy
open Finset BitScale
variable {V : Type}

/-- The directed representation stores interior vertices, not endpoints.
false means read from the source; true means read from the target. -/
theorem lastSplit {l : List V} (h : l ≠ []) : ∃ s z, l=s++[z] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton s z _ => exact ⟨s,z,rfl⟩

def ordered : Layout (V × V) V where
  other i d y := if d then ((i.1,y),false) else ((y,i.2),true)
  child i d _ z := if d then ((z,i.2),true) else ((i.1,z),false)
  orient _ d y r := if d then r ++ [y] else y :: r

abbrev Interior (V : Type) := (V × V) → List V

structure Proper (P : Interior V) : Prop where
  first : ∀ x y z l, P (x,y) = z::l → P (x,z) = [] ∧ P (z,y) = l ∧ x≠z
  last : ∀ x y z l, P (x,y) = l++[z] → P (z,y) = [] ∧ P (x,z) = l ∧ y≠z

def neighbor (P : Interior V) (i : V × V) (d : Bool) :=
  if d then ((P i).getLast?).getD i.2 else ((P i).head?).getD i.1

def orderedTable (P : Interior V) (ok : Proper P) : Table (V × V) V ordered where
  path := P
  nbr := neighbor P
  decode := by
    rintro ⟨x,y⟩ (_|_) ne
    · cases h : P (x,y) with
      | nil => contradiction
      | cons z l =>
        simp only [ordered,neighbor,h,List.head?_cons,Option.getD_some,Bool.false_eq_true,↓reduceIte]
        rw [(ok.first x y z l h).2.1]
    · obtain ⟨l,z,h⟩ := lastSplit ne
      simp [ordered,neighbor,h,(ok.last x y z l h).2.1]
  shorter := by
    rintro ⟨x,y⟩ (_|_) ne
    · cases h : P (x,y) with
      | nil => contradiction
      | cons z l => simp [ordered,neighbor,h,(ok.first x y z l h).2.1]
    · obtain ⟨l,z,h⟩ := lastSplit ne
      simp [ordered,neighbor,h,(ok.last x y z l h).2.1]

def leftTrunc (P : Interior V) (i : V × V) := (i.1,neighbor P i true)
def rightTrunc (P : Interior V) (i : V × V) := (neighbor P i false,i.2)
def omitChild (P : Interior V) (i : V × V) (d : Bool) :=
  if d then rightTrunc P i else leftTrunc P i

theorem ends (P : Interior V) (ok : Proper P) (i : V × V) (big : 2 ≤ (P i).length) :
    let a := leftTrunc P i
    let b := rightTrunc P i
    a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ P a ≠ [] ∧ P b ≠ [] ∧
    neighbor P a false = neighbor P i false ∧ neighbor P b true = neighbor P i true := by
  obtain ⟨x,y⟩ := i
  cases h : P (x,y) with
  | nil => simp [h] at big
  | cons u s =>
    have non : s ≠ [] := by intro e; simp [h,e] at big
    obtain ⟨l,z,g⟩ := lastSplit non
    subst s
    have f := ok.first _ _ _ _ h
    have a := ok.last x y z (u::l) h
    have last : (u :: (l ++ [z])).getLast? = some z := by
      change ((u::l)++[z]).getLast? = _
      rw [List.getLast?_append];rfl
    simp [leftTrunc,rightTrunc,neighbor,last,h,a.2.1,f.2.1,Ne.symm a.2.2,Ne.symm f.2.2,f.2.2]

variable [Fintype V] [DecidableEq V]

def smallMask (P : Interior V) := univ.filter fun j =>
  ∃ i d, 2 ≤ (P i).length ∧ omitChild P i d = j

theorem truncations (P : Interior V) (ok : Proper P) :
    Nonempty (Truncations (orderedTable P ok) (smallMask P)) := by
  have witness (j : V × V) :
      ∃ i d, j ∈ smallMask P → 2 ≤ (P i).length ∧ omitChild P i d = j := by
    by_cases h : j ∈ smallMask P
    · obtain ⟨i,d,e⟩ := (mem_filter.mp h).2
      exact ⟨i,d,fun _ => e⟩
    · exact ⟨j,false,fun g => (h g).elim⟩
  choose p d h using witness
  have info (j) (m : j ∈ smallMask P) := ends P ok (p j) (h j m).1
  refine ⟨⟨p,d,?_,?_,?_,?_,?_⟩⟩
  · intro j m
    have e := (h j m).2
    obtain ⟨a,b,c,_⟩ := info j m
    cases g : d j <;> simp only [orderedTable,ordered,omitChild,g,Bool.false_eq_true,↓reduceIte] at e ⊢
    · exact ⟨Ne.symm b,fun q => a (e.trans q.symm),fun q => c (e.trans q.symm)⟩
    · exact ⟨Ne.symm a,fun q => b (e.trans q.symm),fun q => c (q.trans e.symm)⟩
  · intro j m
    have e := (h j m).2
    have y : P (p j) ≠ [] := by
      intro z;have k := (h j m).1;simp [z] at k
    obtain ⟨_,_,_,a,b,_⟩ := info j m
    cases g : d j <;> simp only [orderedTable,ordered,omitChild,g,Bool.false_eq_true,↓reduceIte] at e ⊢
    · exact ⟨y,b,e ▸ a⟩
    · exact ⟨y,a,e ▸ b⟩
  · intro j m
    have e := (h j m).2
    obtain ⟨_,_,_,_,_,f,r⟩ := info j m
    cases g : d j <;> simp only [orderedTable,ordered,omitChild,children,g,Bool.false_eq_true,↓reduceIte] at e ⊢
    · unfold rightTrunc at r;rw [r];exact e
    · unfold leftTrunc at f;rw [f];exact e
  · intro j m
    obtain ⟨_,_,_,_,_,f,r⟩ := info j m
    cases g : d j <;> simp only [orderedTable,ordered,children,g,Bool.false_eq_true,↓reduceIte]
    · unfold rightTrunc at r;rw [r];exact f
    · unfold leftTrunc at f;rw [f];exact r
  · intro i mi j mj e neq
    have t := (h j mj).2
    cases a : d i <;> cases b : d j <;> simp [a,b] at neq
    all_goals simp only [orderedTable,ordered,a,e,Bool.false_eq_true,↓reduceIte]
    all_goals simp only [omitChild,b,Bool.false_eq_true,↓reduceIte] at t; exact t
#print axioms truncations
end KleinSwap.Entropy
