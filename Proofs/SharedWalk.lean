import Review
import AnalysisBounds

namespace SharedWalk
open KleinSwap BitScale

variable {V : Type} {G : V → V → Prop} {s t : V} {p : Route V}

def Acyclic (G : V → V → Prop) := ∀ v p, Walk G v v p → p = []

theorem reachVertex (h : Walk G s t p) (a : V) (mem : a ∈ vertices t p) :
    ∃ q, Walk G s a q := by
  induction h with
  | nil =>
    simp [vertices] at mem
    subst a
    exact ⟨[],.nil _⟩
  | @step x y t p e tail ih =>
    change a ∈ x :: vertices t p at mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨[],.nil _⟩
    · obtain ⟨q,hq⟩ := ih m
      exact ⟨_,.step e hq⟩

theorem simpleDAG (dag : Acyclic G) (h : Walk G s t p) : (vertices t p).Nodup := by
  induction h with
  | nil => simp [vertices]
  | @step x y t p e tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro mem
    obtain ⟨q,hq⟩ := reachVertex tail x mem
    exact List.cons_ne_nil _ _ (dag x _ (.step e hq))

theorem lastArc {x y : V} (h : Walk G s t (p ++ [(x,y)])) :
    Walk G s x p ∧ G x y ∧ y = t := by
  obtain ⟨u,a,b⟩ := h.split
  cases b with
  | step e tail => cases tail; exact ⟨a,e,rfl⟩

#print axioms simpleDAG
#print axioms lastArc
end SharedWalk
