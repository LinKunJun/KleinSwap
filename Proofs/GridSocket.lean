import GridLeaf
namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ} {d : Vertex L → ℤ}

structure Socket (L : ℕ) where
  v : Vertex L
  live : terminal v
  residue : v.1.val%4 = 1
  room : v.1.val+1 < L

def arm (u : Socket L) (b : Bool) : Vertex L :=
  ((⟨if b then u.v.1.val+1 else u.v.1.val-1,by have := u.room;split <;> omega⟩:Fin L),u.v.2)
theorem armSide (u : Socket L) (b : Bool) : side u.v (arm u b) := by
  have := u.residue
  right; refine ⟨rfl,?_⟩; dsimp only [arm]; split_ifs <;> omega

theorem armRail (u : Socket L) (b : Bool) : rail b (arm u b) := by
  obtain ⟨v,⟨o,h,r⟩,m,f⟩ := u
  cases b <;> simp [rail,arm] <;> omega

theorem armSelect {u : Socket L} {x : Vertex L} (e : side u.v x) (h : u.v.2 = x.2) :
    ∃ b, x = arm u b := by
  unfold side at e
  rcases e with a|⟨_,l|r⟩
  · omega
  · exact ⟨true,Prod.ext (Fin.ext l.symm) h.symm⟩
  · exact ⟨false,Prod.ext (Fin.ext (show x.1.val=u.v.1.val-1 by omega)) h.symm⟩

theorem armDiff (u : Socket L) : arm u true ≠ arm u false := by
  intro eq;have := congrArg (fun a : Vertex L => a.1.val) eq
  simp [arm] at this;omega

theorem armFare (u : Socket L) (b : Bool) :
    price d (u.v,arm u b) =
      100*(n L:ℝ) - depth (arm u b)*(L:ℝ) + (if b then 0 else (d u.v:ℝ)) := by
  rw [priceRaw _ (armSide _ _)]
  have eq : u.v.2 = (arm u b).2 := rfl
  simp [raw,u.live,eq,fare,(railFacts (armRail u b)).2]

def apart (u v : Socket L) := u.v.1 ≠ v.v.1

theorem armCol {u v : Socket L} (h : apart u v) (b : Bool) :
    (arm v b).1 ≠ (arm u b).1 ∧ dcol (arm u b).1 (arm v b).1 = dcol u.v.1 v.v.1 := by
  have := u.residue;have := v.residue
  unfold apart at h
  unfold dcol
  cases b <;> simp [arm] <;> try constructor
  all_goals first | omega | (congr 1;omega)

theorem apartSide {u v : Socket L} (h : apart u v) : ¬side u.v v.v := by
  have := u.residue;have := v.residue
  unfold apart at h;unfold side;omega

def delta (d : Vertex L → ℤ) (u v : Socket L) (b : Bool) : ℤ :=
  200*n L + dcol u.v.1 v.v.1 * L + (if b then 0 else d u.v + d v.v)

theorem boundDelta (hd : allow d) (u v : Socket L) (b : Bool) :
    (delta d u v b:ℝ) ≤ 205*(n L:ℝ) := by
  have h := mul_le_mul_of_nonneg_right (dcolBound u.v.1 v.v.1).2 (dim u.v).1.le
  have g : dcol u.v.1 v.v.1 * L ≤ n L := by unfold n;rw [sq]; exact h
  have := hd u.v;have := hd v.v;have := dim u.v
  exact_mod_cast (show delta d u v b ≤ 205*n L by unfold delta;split <;> omega)

theorem fullCost {u v : Socket L} (h : apart u v) (b : Bool) :
    price d (u.v,arm u b) + (travel (arm u b) (arm v b):ℝ) + price d (arm v b,v.v) =
      (delta d u v b:ℝ) := by
  rw [priceSym d (arm v b),armFare,armFare]
  unfold travel delta
  rw [(armCol h b).2]
  cases b <;> simp <;> ring

theorem cheapArm (l : 1<L) (u v : Socket L) (b : Bool) :
    ∃ p, Walk side u.v (arm v b) p ∧
      cost (price d) p = price d (u.v,arm u b) + travel (arm u b) (arm v b) := by
  obtain ⟨p,hp,c⟩ := travelPath (d:=d) l (armRail u b) (armRail v b)
  exact ⟨_,.step (armSide _ _) hp,by change _ + cost _ p = _; rw [c]⟩

theorem chooseArm (hd : allow d) (l : 1<L) (u v : Socket L) (b : Bool)
    {p} (best : Optimal side (price d) u.v (arm v b) p) :
    ∃ q, p = (u.v,arm u b)::q ∧ Optimal side (price d) (arm u b) (arm v b) q := by
  have point : u.v ≠ arm v b := fun eq => (railFacts (armRail v b)).1 (eq ▸ u.live)
  obtain ⟨_,a,r⟩ := cheapArm (d:=d) l u v b
  have up := (best.2 _ a).trans_eq r
  have fee := (fareBound hd u.v (arm u b)).2
  have h : price d (u.v,arm u b) ≤ 102*(n L:ℝ) := by
    rw [priceRaw _ (armSide _ _)]
    have g : raw d u.v (arm u b) = fare d u.v (arm u b) := by simp [raw,u.live,show u.v.2 = (arm u b).2 from rfl]
    rw [g];exact_mod_cast fee
  have t : (travel (arm u b) (arm v b):ℝ) ≤ 3*n L := by exact_mod_cast tripBound (arm u b) (arm v b)
  have upper : cost (price d) p ≤ 105*(n L:ℝ) := by linarith
  obtain ⟨x,q,e,hq,rfl⟩ : ∃ x q, side u.v x ∧ Walk side x (arm v b) q ∧ p = (u.v,x)::q := by
    have aux {s y : Vertex L} {r} (w : Walk side s y r) (g : s ≠ y) :
        ∃ x q, side s x ∧ Walk side x y q ∧ r = (s,x)::q := by
      cases w with
      | nil => contradiction
      | step e h => exact ⟨_,_,e,h,rfl⟩
    exact aux best.1 point
  change price d (u.v,x) + cost (price d) q ≤ _ at upper
  have inc : 97*(n L:ℝ) ≤ price d (u.v,x) := by
    have z := hop hd _ _ e
    have g : (toll u.v:ℝ) = 97*(n L:ℝ) := by simp [toll,u.live]
    linarith only [z,g,tollPos x]
  have g : u.v.2 = x.2 := by
    by_contra diff
    have ad : Admissible side (price d) (fun _ => 0) := fun a b e => by simpa using (pricePos hd a b e).le
    have low : 0 ≤ cost (price d) q := by simpa using (telescope ad hq).1
    rw [priceRaw d e] at upper
    simp [raw,u.live,diff] at upper
    linarith only [upper,low,positiveN u.v]
  obtain ⟨b',rfl⟩ := armSelect e g
  have same : b' = b := by
    by_contra neq
    have diff : ¬(blue (arm u b') ↔ blue (arm v b)) := by
      rw [(railFacts (armRail _ _)).2,(railFacts (armRail _ _)).2]
      cases b <;> cases b' <;> simp_all
    linarith only [colorBound hd hq diff,positiveN u.v,upper,inc]
  subst b'
  refine ⟨q,rfl,hq,fun r hr => ?_⟩
  have s := best.2 _ (.step e hr)
  exact le_of_add_le_add_left s

#print axioms chooseArm
end KleinSwap.Grid
