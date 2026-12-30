import GridTable
namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ}

def Head (T : Table L) := ∀ s t x p, T s t = (s,x)::p → T x t = p
theorem headOfConsistent {T : Table L} (c : Consistent T) : Head T := by
  intro s t x p h
  have w := c.walk s t
  rw [h] at w
  cases w with
  | step e tail =>
    exact c.segment s t x t [(s,x)] p [] (by simpa using h) (.step e (.nil _)) tail (.nil _)

theorem headOfRev {T : Table L} (rev : Reversible T) (h : Head T) : Chops T := by
  refine ⟨h,?_⟩
  intro s t y p hp
  have eq : T t s = (t,y)::revPath p := by
    rw [rev t s,hp]
    simp [revPath]
  rw [rev s y,h _ _ _ _ eq,revRev]

def BinaryChange (T : Table L) (w : Edge (Vertex L) → ℝ)
    (term : Vertex L → Prop) (s t : Vertex L) (p : Route (Vertex L)) : Prop :=
  Optimal side w s t p ∧ ∃ x, ¬term x ∧ p = (s,x)::T x t

theorem independence {T U : Table L} (c : Consistent T)
    (w : Edge (Vertex L) → ℝ) (pos : ∀ x y, side x y → 0 < w (x,y))
    (sw : ∀ x y, w (x,y) = w (y,x)) (opt : ∀ x y, Optimal side w x y (T x y))
    (term : Vertex L → Prop)
    (leaf : ∀ s t x y l, T s t = (s,x)::(x,y)::l → ¬term x)
    (rev : Reversible U)
    (edit : ∀ s t, U s t = T s t ∨ term s ∧ term t ∧ BinaryChange T w term s t (U s t)) :
    Tied U := by
  have ok (s t) : Optimal side w s t (U s t) := by
    rcases edit s t with h|g
    · rw [h]; exact opt _ _
    · exact g.2.2.1
  have nd (s t) : (vertices t (U s t)).Nodup := by
    obtain ⟨q,h,n,le,e⟩ := simplifyWalk pos (ok s t).1
    rw [←e (le_antisymm le ((ok s t).2 _ h))]
    exact n
  refine ⟨chopsConsistent U (fun s t => (ok s t).1) nd (headOfRev rev ?_),w,pos,sw,ok⟩
  intro s t x p h
  rcases edit s t with orig|⟨_,_,_,y,ny,eq⟩
  · have g := orig.symm.trans h
    have tail := headOfConsistent c _ _ _ _ g
    rcases edit x t with k|⟨tx,_,_,z,_,k⟩
    · exact k.trans tail
    · cases p with
      | nil =>
        have w' := c.walk s t
        rw [g] at w'
        cases w' with
        | step e rest =>
          cases rest
          have nod := nd t t
          rw [k] at nod
          simp [vertices] at nod
      | cons a l =>
        have w' := c.walk s t
        rw [g] at w'
        cases w' with
        | step e rest =>
          cases rest with
          | step v r => exact (leaf _ _ _ _ _ g tx).elim
  · rw [h] at eq
    obtain ⟨e,rfl⟩ := List.cons.inj eq
    have xy := (Prod.mk.inj e).2
    subst y
    exact (edit x t).resolve_right (fun bad => ny bad.1)
#print axioms independence
end KleinSwap.Grid
