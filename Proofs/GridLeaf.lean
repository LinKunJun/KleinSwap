import GridComb
namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ} {d : Vertex L → ℤ}

theorem hop (hd : allow d) (x y : Vertex L) (e : side x y) :
    (toll x:ℝ) + (toll y:ℝ) ≤ price d (x,y) := by
  rw [priceRaw d e]
  exact_mod_cast (rawBound hd e).2

theorem colorBound (hd : allow d) {x y : Vertex L} {p} (h : Walk side x y p)
    (diff : ¬(blue x ↔ blue y)) : 10 * (n L:ℝ) ≤ cost (price d) p := by
  induction h with
  | nil => exact (diff Iff.rfl).elim
  | @step x u y p e rest ih =>
    change _ ≤ price d (x,u) + cost (price d) p
    by_cases z : cheap x u
    · exact le_add_of_nonneg_of_le (pricePos hd _ _ e).le (ih fun k => diff ((colorCheap z).trans k))
    · have t : Admissible side (price d) (fun _ => 0) := fun a b g => by
        simpa using (pricePos hd a b g).le
      rw [priceRaw d e]
      apply le_add_of_le_of_nonneg
      · exact_mod_cast expensive hd z
      · simpa using (telescope t rest).1

theorem tollPos (x : Vertex L) : 0 ≤ (toll x:ℝ) := by
  have := dim x; exact_mod_cast (show 0 ≤ toll x by unfold toll;split <;> omega)

theorem startCost (hd : allow d) {x y : Vertex L} {p} (h : Walk side x y p) (ne : x ≠ y) :
    (toll x:ℝ)+(toll y:ℝ) ≤ cost (price d) p := by
  induction h with
  | nil => contradiction
  | @step x u y p e rest ih =>
    change _ ≤ price d (x,u) + cost (price d) p
    by_cases z : u = y
    · subst u
      have t : Admissible side (price d) (fun _ => 0) := fun a b g => by
        simpa using (pricePos hd a b g).le
      exact le_add_of_le_of_nonneg (hop hd x y e) (by simpa using (telescope t rest).1)
    · linarith [hop hd x u e, ih z,tollPos u]

def center (l : 1<L) : Vertex L := (border l false,border l false)

theorem switchReach (l : 1<L) : ∃ p, Walk side (border l false,border l true) (center l) p ∧
    cost (price d) p ≤ 11*(n L:ℝ) := by
  let x := (border l false, (⟨L-2,by omega⟩ : Fin L))
  let y := (border l false, border l true)
  have h : rail false x := by simp [rail,x,border];omega
  have a : side y x := by left; simp [y,x,border];omega
  have b : raw d y x ≤ 10*n L := by
    have non : ¬terminal y := by simp [terminal,y,border]
    simp only [raw,non,(railFacts h).1,↓reduceIte]
    have := dim x;split <;> omega
  obtain ⟨p,hp,c⟩ := climb (d:=d) l h
  refine ⟨_,.step a hp,?_⟩
  change price d (y,x) + cost (price d) p ≤ _
  rw [priceRaw d a,c]
  exact_mod_cast (show raw d y x + depth x*L ≤ 11*n L by have := scaledBound x; omega)

theorem borderReach (l : 1<L) (b : Bool) (j : Fin L) :
    ∃ p, Walk side (j,border l b) (center l) p ∧ cost (price d) p ≤ 12*(n L:ℝ) := by
  obtain ⟨p,hp,c⟩ := atBorder (d:=d) l b j (border l false)
  have z : cost (price d) p ≤ (n L:ℝ) := by
    rw [c]
    unfold n
    have g := mul_le_mul_of_nonneg_right (dcolBound (border l false) j).2 (Int.natCast_nonneg L)
    rw [sq]
    exact_mod_cast g
  cases b
  · exact ⟨_,hp,by linarith [positiveN (center l)]⟩
  · obtain ⟨q,hq,e⟩ := switchReach (d:=d) l
    exact ⟨_,hp.join hq,by rw [cost_join]; linarith⟩

theorem nonterminalReach (l : 1<L) (x : Vertex L) (no : ¬terminal x) :
    ∃ p, Walk side x (center l) p ∧ cost (price d) p ≤ 13*(n L:ℝ) := by
  have bd (b : Bool) (e : x.2 = border l b) :
      ∃ p, Walk side x (center l) p ∧ cost (price d) p ≤ 13*(n L:ℝ) := by
    obtain ⟨p,hp,c⟩ := borderReach (d:=d) l b x.1
    rw [←e] at hp
    exact ⟨_,hp,by linarith [positiveN x]⟩
  by_cases h : x.2.val = 0
  · exact bd false (Fin.ext h)
  by_cases k : x.2.val+1 = L
  · exact bd true (Fin.ext (show x.2.val = L-1 by omega))
  obtain ⟨b,g⟩ : ∃ b, rail b x := by
    unfold terminal at no
    by_cases r : x.1.val%4 = 2
    · exact ⟨true,r,show 0 < x.2.val by omega⟩
    · exact ⟨false,show x.1.val%4 = 0 by omega,show x.2.val+1 < L by omega⟩
  obtain ⟨p,hp,c⟩ := climb (d:=d) l g
  obtain ⟨q,hq,e⟩ := borderReach (d:=d) l b x.1
  refine ⟨_,hp.join hq,?_⟩
  rw [cost_join,c]
  have t : (↑(depth x * L:ℤ):ℝ) ≤ n L := by exact_mod_cast (scaledBound x).2
  linarith

theorem reachCenter (hd : allow d) (l : 1<L) (x : Vertex L) :
    ∃ p, Walk side x (center l) p ∧ cost (price d) p ≤ toll x + 18*(n L:ℝ) := by
  by_cases h : terminal x
  · let y := ((⟨x.1.val-1,by omega⟩:Fin L),x.2)
    have o := h.1
    have e : side x y := .inr ⟨rfl,.inr (show x.1.val-1+1=x.1.val by omega)⟩
    have no : ¬terminal y := by unfold terminal; dsimp only [y];omega
    obtain ⟨p,hp,c⟩ := nonterminalReach (d:=d) l y no
    have u : (raw d x y:ℝ) ≤ (toll x:ℝ) + 5*n L := by
      have eq : raw d x y = fare d x y := by simp [raw,h,y]
      rw [eq]
      exact_mod_cast (show fare d x y ≤ toll x + 5*n L by
        rw [toll,ite_eq_left h];have := fareBound hd x y;omega)
    exact ⟨_,.step e hp,by change price d (x,y) + cost (price d) p ≤ _;rw [priceRaw _ e];linarith⟩
  · obtain ⟨p,hp,c⟩ := nonterminalReach (d:=d) l x h
    exact ⟨p,hp,by linarith [tollPos x,positiveN x]⟩

theorem leaf {T : Table L} (hd : allow d) (l : 1<L)
    (opt : ∀ x y, Optimal side (price d) x y (T x y)) (s t x y k)
    (eq : T s t = (s,x)::(x,y)::k) : ¬terminal x := by
  intro term
  have h := opt s t
  rw [eq] at h
  have nd : (vertices t ((s,x)::(x,y)::k)).Nodup := by
    obtain ⟨p,hp,np,c,e⟩ := simplifyWalk (pricePos hd) h.1
    rwa [← e (le_antisymm c (h.2 _ hp))]
  obtain ⟨a,ha,ca⟩ := reachCenter hd l s
  obtain ⟨b,hb,cb⟩ := reachCenter hd l t
  have up := h.2 _ (ha.join (walkRev reverseSide hb))
  rw [cost_join,costRev (priceSym d)] at up
  have low : (toll s:ℝ)+toll x+toll x+toll t ≤ cost (price d) ((s,x)::(x,y)::k) := by
    have ne : x ≠ t := by simp [vertices] at nd; tauto
    have g := h.1
    cases g with
    | step u v =>
      change _ ≤ price d (s,x) + cost (price d) ((x,y)::k)
      linarith only [hop hd _ _ u, startCost hd v ne]
  have ex : (toll x:ℝ) = 97*(n L:ℝ) := by simp [toll,term]
  linarith only [low,up,ca,cb,ex,positiveN x]
#print axioms leaf
end KleinSwap.Grid
