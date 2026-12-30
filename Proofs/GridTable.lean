import Grid
namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ}

theorem reverseSide (x y : Vertex L) (h : side x y) : side y x := by
  unfold side at *
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨a.symm,b.symm⟩
  · exact .inr ⟨a.symm,b.symm⟩

theorem interval {a b : ℕ} {f : ℕ → Vertex L}
    (ab : a ≤ b) (step : ∀ j, a ≤ j → j < b → side (f j) (f (j+1))) :
    ∃ p, Walk side (f a) (f b) p := by
  induction b, ab using Nat.le_induction with
  | base => exact ⟨[],.nil _⟩
  | succ j hj ih =>
    obtain ⟨p,hp⟩ := ih (fun k hk h => step _ hk (by omega))
    exact ⟨_,hp.join (.step (step j hj (by omega)) (.nil _))⟩

def atV (l : 0 < L) (x y : ℕ) : Vertex L :=
  (⟨min x (L-1),by omega⟩,⟨min y (L-1),by omega⟩)
theorem connect (x y : Vertex L) : ∃ p, Walk side x y p := by
  have l : 0 < L := by have := x.1.isLt; omega
  let base := atV l 0 0
  have arm (u : Vertex L) : ∃ p, Walk side base u p := by
    obtain ⟨p,hp⟩ := interval (f:=fun j => atV l j 0) (Nat.zero_le u.1.val) (by
      intro j hj h; right; refine ⟨rfl,.inl ?_⟩; simp only [atV]; omega)
    obtain ⟨q,hq⟩ := interval (f:=fun j => atV l u.1.val j) (Nat.zero_le u.2.val) (by
      intro j hj h; left; refine ⟨rfl,.inl ?_⟩; simp only [atV]; omega)
    have eq : atV l u.1.val u.2.val = u := by
      apply Prod.ext <;> apply Fin.ext <;> simp only [atV] <;> omega
    rw [eq] at hq
    exact ⟨_,hp.join hq⟩
  obtain ⟨p,hp⟩ := arm x
  obtain ⟨q,hq⟩ := arm y
  exact ⟨_,(walkRev reverseSide hp).join hq⟩

theorem strictConsistent {T : Table L} (u : Strict T) : Consistent T := by
  obtain ⟨w,pos,best⟩ := u
  refine ⟨fun x y => (best x y).1, fun x y => ((simpleEquiv pos).mpr (best x y)).2.1,?_⟩
  intro s t x y a b c eq ha hb hc
  have h := best s t
  rw [eq] at h
  exact (uniqueByOpt.mp (best x y)).2 _ (uniqueByOpt.mp (uniqueSegment ha hb hc h)).1

def Tied (T : Table L) := Consistent T ∧ ∃ w : Edge (Vertex L) → ℝ,
  (∀ a b, side a b → 0 < w (a,b)) ∧ (∀ x y, w (x,y) = w (y,x)) ∧
  ∀ s t, Optimal side w s t (T s t)
def SymStrict (T : Table L) := ∃ w : Edge (Vertex L) → ℝ,
  (∀ a b, side a b → 0 < w (a,b)) ∧ (∀ x y, w (x,y) = w (y,x)) ∧
  ∀ s t, Unique side w s t (T s t)

theorem baseTable (w : Edge (Vertex L) → ℝ)
    (pos : ∀ a b, side a b → 0 < w (a,b)) (sw : ∀ x y, w (x,y) = w (y,x)) :
    ∃ T : Table L, Reversible T ∧ SymStrict T ∧ Consistent T ∧
      ∀ x y, Optimal side w x y (T x y) := by
  obtain ⟨v,sym,pv,keep⟩ := symmetricTies sw pos
  have ex (x y : Vertex L) : ∃ p, Optimal side v x y p := by
    obtain ⟨_,walk⟩ := connect x y
    exact existsOptimal univ.toList (by simp) pv walk
  choose T best using ex
  have uniq := fun x y => (keep _ _ _ (best x y)).2
  refine ⟨T,?_,⟨v,pv,sym,uniq⟩,strictConsistent ⟨v,pv,uniq⟩,fun x y => (keep _ _ _ (best x y)).1⟩
  intro x y
  exact (uniqueByOpt.mp (uniq x y)).2 _ (uniqueByOpt.mp
    (uniqueRev reverseSide sym (uniq y x))).1

def Chops (T : Table L) :=
  (∀ s t x p, T s t = (s,x)::p → T x t = p) ∧
  (∀ s t y p, T s t = p ++ [(y,t)] → T s y = p)

theorem chopsConsistent (T : Table L) (a : ∀ s t, Walk side s t (T s t))
    (nd : ∀ s t, (vertices t (T s t)).Nodup) (h : Chops T) : Consistent T := by
  refine ⟨a,nd,?_⟩
  have first {s x t p q} (walk : Walk side s x p) (eq : T s t = p ++ q) : T x t = q := by
    induction walk with
    | nil => exact eq
    | step _ _ ih => exact ih (h.1 _ _ _ _ eq)
  have last {x y : Vertex L} {b c : Route (Vertex L)} {t} (walk : Walk side y t c)
      (eq : T x t = b ++ c) : T x y = b := by
    induction c using List.reverseRecOn generalizing t with
    | nil => cases walk; simpa using eq
    | append_singleton p e ih =>
      obtain ⟨u,v⟩ := e
      obtain ⟨pre,_,rfl⟩ := SharedWalk.lastArc walk
      rw [← List.append_assoc] at eq
      exact ih pre (h.2 _ _ _ _ eq)
  intro s t x y p q r e hp _ hr
  rw [List.append_assoc] at e
  exact last hr (first hp e)

#print axioms strictConsistent
#print axioms baseTable
#print axioms chopsConsistent
end KleinSwap.Grid
