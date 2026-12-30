import GridSocket
namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ} {d : Vertex L → ℤ} {T : Table L} {u v : Socket L}

def splice (T : Table L) (u v : Socket L) (b : Bool) : Route (Vertex L) :=
  (u.v,arm u b)::(T (arm u b) (arm v b) ++ [(arm v b,v.v)])

theorem flip (t : Reversible T) (u v : Socket L) (b : Bool) :
    revPath (splice T u v b) = splice T v u b := by
  unfold revPath splice
  rw [t (arm v b) (arm u b)]
  simp [revPath]

theorem opp (h : apart u v) : apart v u := Ne.symm h

theorem spliceWalk (c : Consistent T) (u v : Socket L) (b : Bool) :
    Walk side u.v v.v (splice T u v b) :=
  .step (armSide u b) ((c.walk _ _).join (.step (reverseSide _ _ (armSide v b)) (.nil _)))

theorem spliceValue (hd : allow d) (l : 1<L)
    (opt : ∀ x y, Optimal side (price d) x y (T x y)) (h : apart u v) (b : Bool) :
    cost (price d) (splice T u v b) = delta d u v b := by
  have e : cost (price d) (T (arm u b) (arm v b)) = travel (arm u b) (arm v b) := by
    apply le_antisymm
    · obtain ⟨p,hp,val⟩ := travelPath (d:=d) l (armRail u b) (armRail v b)
      exact ((opt _ _).2 _ hp).trans_eq val
    · exact lensBound hd (opt _ _).1
        ((railFacts (armRail u b)).2.trans (railFacts (armRail v b)).2.symm) (armCol h b).1
  unfold splice
  change price d _ + cost _ (_ ++ _) = _
  rw [cost_join,e,←add_assoc,show cost (price d) [(arm v b,v.v)] = price d (arm v b,v.v) by simp [cost]]
  exact fullCost h b

theorem attachment (hd : allow d) (l : 1<L)
    (opt : ∀ x y, Optimal side (price d) x y (T x y)) (c : Consistent T) (u v : Socket L) (b : Bool) :
    T u.v (arm v b) = (u.v,arm u b)::T (arm u b) (arm v b) := by
  obtain ⟨q,eq,_⟩ := chooseArm hd l u v b (opt _ _)
  rw [headOfConsistent c _ _ _ _ eq,eq]

theorem cutOff (hd : allow d) (l : 1<L)
    (opt : ∀ x y, Optimal side (price d) x y (T x y)) (c : Consistent T) (rev : Reversible T)
    (u v : Socket L) (b : Bool) : splice T u v b = (u.v,arm u b)::T (arm u b) v.v := by
  have eq := rev (arm u b) v.v
  rw [attachment hd l opt c] at eq
  rw [eq]
  unfold splice revPath
  rw [rev (arm u b) (arm v b)]
  simp [revPath]

theorem eitherArm (hd : allow d) (l : 1<L)
    (opt : ∀ x y, Optimal side (price d) x y (T x y)) (c : Consistent T) (rev : Reversible T)
    (h : apart u v) :
    ∃ b, T u.v v.v = splice T u v b ∧
      ∀ j, delta d u v b ≤ delta d u v j := by
  have up (b) := ((opt _ _).2 _ (spliceWalk c u v b)).trans_eq (spliceValue hd l opt h b)
  have ne : u.v ≠ v.v := fun e => h (congrArg Prod.fst e)
  obtain ⟨x,edge,eq,_⟩ := readHead c ne
  have low : u.v.2 = x.2 := by
    by_contra no
    have e := (up true).trans (boundDelta hd _ _ _)
    rw [eq] at e
    change price d (u.v,x) + cost (price d) (T x v.v) ≤ _ at e
    rw [priceRaw _ edge] at e
    simp [raw,u.live,no] at e
    have ad : Admissible side (price d) (fun _ => 0) := fun a b g => by simpa using (pricePos hd a b g).le
    have k := (telescope ad (c.walk x v.v)).1
    linarith only [k,e,positiveN u.v]
  obtain ⟨b,rfl⟩ := armSelect edge low
  have z := eq.trans (cutOff hd l opt c rev u v b).symm
  refine ⟨b,z,fun j => ?_⟩
  have e := up j
  rw [z,spliceValue hd l opt h] at e
  exact_mod_cast e

theorem switchChoice (hd : allow d) (l : 1<L)
    (opt : ∀ x y, Optimal side (price d) x y (T x y)) (c : Consistent T) (rev : Reversible T)
    (h : apart u v) (b : Bool) (win : ∀ j, delta d u v b ≤ delta d u v j) :
    BinaryChange T (price d) terminal u.v v.v (splice T u v b) := by
  refine ⟨⟨spliceWalk c _ _ _,?_⟩,_,(railFacts (armRail u b)).1,cutOff hd l opt c rev _ _ _⟩
  intro q hq
  obtain ⟨j,eq,_⟩ := eitherArm hd l opt c rev h
  apply le_trans _ ((opt _ _).2 _ hq)
  rw [eq,spliceValue hd l opt h,spliceValue hd l opt h]
  exact_mod_cast win j

theorem apartEq (T : Table L) (u v : Socket L) (b j : Bool)
    (e : splice T u v b = splice T u v j) : b = j := by
  have same := (Prod.mk.inj (List.cons.inj e).1).2
  cases b <;> cases j
  · rfl
  · exact (armDiff u same.symm).elim
  · exact (armDiff u same).elim
  · rfl

#print axioms eitherArm
#print axioms switchChoice
end KleinSwap.Grid
