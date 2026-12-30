import UnorderedCount
namespace KleinSwap.Entropy
open Finset
variable {V : Type} [LinearOrder V]

def canon (i : V × V) := if i.1 < i.2 then i else i.swap
def spin (i : V × V) (d : Bool) := if i.1 < i.2 then d else !d
def foldPair (p : (V × V) × Bool) := (canon p.1,spin p.1 p.2)
def reorient (i : V × V) (r : List V) := if i.1 < i.2 then r else r.reverse
def uLayout : Layout (V × V) V where
  other i d x := foldPair (ordered.other i d x)
  child i d x y := foldPair (ordered.child i d x y)
  orient i d x r := ordered.orient i d x (reorient (ordered.other i d x).1 r)

def uPath (P : Interior V) (i : V × V) := if i.1 < i.2 then P i else []
theorem oriented (P : Interior V) (rev : ReverseOK P) (i : V × V) :
    reorient i (uPath P (canon i)) = P i := by
  obtain ⟨x,y⟩ := i
  rcases lt_trichotomy x y with h|h|h
  · simp [reorient,uPath,canon,h]
  · subst y; simp [reorient,uPath,canon,rev.1]
  · simp [reorient,uPath,canon,h,not_lt.mpr h.le,rev.2 x y]

theorem orderedLength (P : Interior V) (rev : ReverseOK P) (i : V × V) :
    (uPath P (canon i)).length = (P i).length := by
  have e := congrArg List.length (oriented P rev i)
  unfold reorient at e
  split at e <;> simpa using e

theorem canonicalRead (P : Interior V) (rev : ReverseOK P) (i : V × V) (d : Bool) :
    neighbor P (canon i) (spin i d) = neighbor P i d := by
  rcases i with ⟨x,y⟩
  by_cases e : x<y
  · simp [canon,spin,e]
  · simp only [canon,spin,e,↓reduceIte,Prod.swap_prod_mk]
    cases d <;> simp [neighbor,rev.2 x y]

def uTable (P : Interior V) (pr : Proper P) (rev : ReverseOK P) :
    Table (V × V) V uLayout where
  path := uPath P
  nbr := neighbor P
  decode := by
    intro i d ne
    have sorted : i.1 < i.2 := by by_contra h; simp [uPath,h] at ne
    have emp : P i ≠ [] := by simpa [uPath,sorted] using ne
    change uPath P i = ordered.orient i d (neighbor P i d)
      (reorient (ordered.other i d (neighbor P i d)).1 (uPath P (canon _)))
    rw [oriented P rev]
    simpa only [orderedTable,uPath,sorted,↓reduceIte] using (orderedTable P pr).decode i d emp
  shorter := by
    intro i d ne
    have sorted : i.1 < i.2 := by by_contra h; simp [uPath,h] at ne
    have emp : P i ≠ [] := by simpa [uPath,sorted] using ne
    change (uPath P (canon (ordered.other i d (neighbor P i d)).1)).length < (uPath P i).length
    rw [orderedLength P rev]
    simpa only [orderedTable,uPath,sorted,↓reduceIte] using (orderedTable P pr).shorter i d emp

theorem uInjective (P Q : Interior V) (a : ReverseOK P) (b : ReverseOK Q)
    (h : uPath P = uPath Q) : P = Q := by
  funext i; rw [←oriented P a i,←oriented Q b i,h]

theorem canonEq (i j : V × V) (e : canon i = canon j) :
    i = j ∨ i = j.swap := by
  unfold canon at e
  split at e <;> split at e
  · exact .inl e
  · exact .inr e
  · exact .inr (congrArg Prod.swap e)
  · exact .inl (congrArg Prod.swap e)

theorem reverseChild (P : Interior V) (rev : ReverseOK P) (i : V × V) (d : Bool) :
    omitChild P i.swap (!d) = (omitChild P i d).swap := by
  obtain ⟨x,y⟩ := i
  cases d <;> simp [omitChild,leftTrunc,rightTrunc,neighbor,rev.2 x y]

theorem endsDifferent (P : Interior V) (pr : Proper P) (rev : ReverseOK P)
    (i : V × V) (big : 2 ≤ (P i).length) :
    canon (leftTrunc P i) ≠ canon i ∧ canon (rightTrunc P i) ≠ canon i ∧
    canon (leftTrunc P i) ≠ canon (rightTrunc P i) := by
  obtain ⟨x,y⟩ := i
  obtain ⟨a,b,c,_⟩ := ends P pr (x,y) big
  have ne : x ≠ y := by intro eq; subst y; simp [rev.1] at big
  constructor
  · intro h; exact (ne (Prod.mk.inj ((canonEq _ _ h).resolve_left a)).1)
  constructor
  · intro h; exact (ne (Prod.mk.inj ((canonEq _ _ h).resolve_left b)).2.symm)
  · intro h; exact (ne (Prod.mk.inj ((canonEq _ _ h).resolve_left c)).1)

theorem childEq (P : Interior V) (pr : Proper P) (rev : ReverseOK P) (i : V × V) (d : Bool)
    (big : 2 ≤ (P i).length) :
    children (uTable P pr rev) i d = (canon (omitChild P i d),spin (omitChild P i d) d) := by
  obtain ⟨_,_,_,_,_,a,b⟩ := ends P pr i big
  unfold children
  dsimp only [uTable,uLayout,foldPair]
  rw [canonicalRead P rev]
  cases d <;> simp only [ordered,omitChild,leftTrunc,rightTrunc,Bool.false_eq_true,↓reduceIte] at *
  · rw [b]
  · rw [a]
#print axioms endsDifferent
#print axioms childEq
end KleinSwap.Entropy

namespace KleinSwap.Entropy
open Finset
variable {V : Type} [LinearOrder V] [Fintype V]
def uDemand (V : Type) [LinearOrder V] [Fintype V] :=
  univ.filter fun i : V × V => i.1 < i.2

def uMask (P : Interior V) := smallMask P ∩ uDemand V

theorem smallParent (P : Interior V) (rev : ReverseOK P) (j : V × V)
    (h : j ∈ uMask P) :
    ∃ (i : V × V) (d : Bool), i.1 < i.2 ∧ 2 ≤ (P i).length ∧ canon (omitChild P i d) = j := by
  obtain ⟨m,n⟩ := mem_inter.mp h
  obtain ⟨i,d,big,eq⟩ := (mem_filter.mp m).2
  have c : j.1 < j.2 := (mem_filter.mp n).2
  rcases lt_trichotomy i.1 i.2 with l|e|r
  · exact ⟨i,d,l,big,by rw [eq];simp [canon,c]⟩
  · obtain ⟨x,y⟩ := i
    change x=y at e
    subst y
    simp [rev.1] at big
  · refine ⟨i.swap,!d,r,?_,?_⟩
    · obtain ⟨x,y⟩ := i;simpa [rev.2 x y] using big
    · rw [reverseChild P rev,eq]
      simp [canon,not_lt.mpr c.le]

theorem uTruncations (P : Interior V) (pr : Proper P) (rev : ReverseOK P) :
    Nonempty (Truncations (uTable P pr rev) (uMask P)) := by
  have get (j : V × V) :
      ∃ (i : V × V) (d : Bool), j ∈ uMask P → i.1 < i.2 ∧ 2 ≤ (P i).length ∧
        canon (omitChild P i d) = j := by
    by_cases m : j ∈ uMask P
    · obtain ⟨p,d,h⟩ := smallParent P rev j m
      exact ⟨p,d,fun _ => h⟩
    · exact ⟨j,false,fun g => (m g).elim⟩
  choose p d hg using get
  have info (j) (m : j ∈ uMask P) := ends P pr (p j) (hg j m).2.1
  have index (j) (m : j ∈ uMask P) : canon (p j) = p j := by
    simp [canon,(hg j m).1]
  refine ⟨⟨p,d,?_,?_,?_,?_,?_⟩⟩
  · intro j m
    have e := (hg j m).2.2
    obtain ⟨a,b,c⟩ := endsDifferent P pr rev (p j) (hg j m).2.1
    rw [index j m] at a b
    cases s : d j <;> simp only [uLayout,foldPair,uTable,ordered,omitChild,s,Bool.false_eq_true,↓reduceIte] at e ⊢
    · exact ⟨Ne.symm b,fun q => a (e.trans q.symm),fun q => c (e.trans q.symm)⟩
    · exact ⟨Ne.symm a,fun q => b (e.trans q.symm),fun q => c (q.trans e.symm)⟩
  · intro j m
    have e := (hg j m).2.2
    have y : uPath P (p j) ≠ [] := by
      simp only [uPath,(hg j m).1,↓reduceIte]
      intro eq
      have z := (hg j m).2.1
      simp [eq] at z
    obtain ⟨_,_,_,a,b,_⟩ := info j m
    have h (i) (ne : P i ≠ []) : uPath P (canon i) ≠ [] := by
      intro eq
      have z := orderedLength P rev i
      rw [eq,List.length_nil] at z;exact ne (List.eq_nil_of_length_eq_zero z.symm)
    cases s : d j <;> simp only [uLayout,foldPair,uTable,ordered,omitChild,s,Bool.false_eq_true,↓reduceIte] at e ⊢
    · exact ⟨y,h _ b,e ▸ h _ a⟩
    · exact ⟨y,h _ a,e ▸ h _ b⟩
  · intro j m
    rw [childEq P pr rev _ _ (hg j m).2.1]
    exact (hg j m).2.2
  · intro j m
    rw [childEq P pr rev _ _ (hg j m).2.1]
    simp only [uTable,canonicalRead P rev]
    obtain ⟨_,_,_,_,_,a,b⟩ := info j m
    cases d j
    · exact a
    · exact b
  · intro i mi j mj e neq
    have t := (hg j mj).2.2
    cases a : d i <;> cases b : d j <;> simp [a,b] at neq
    all_goals simp only [uLayout,foldPair,uTable,ordered,a,e,Bool.false_eq_true,↓reduceIte]
    all_goals simp only [omitChild,b,Bool.false_eq_true,↓reduceIte] at t; exact t
#print axioms uTruncations
end KleinSwap.Entropy
