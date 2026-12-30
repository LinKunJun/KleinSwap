import GridChops
namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ}
def terminal (v : Vertex L) : Prop := v.1.val % 2 = 1 ∧ 0 < v.2.val ∧ v.2.val+1 < L
def blue (v : Vertex L) : Prop :=
  v.2.val+1 = L ∨ (v.2.val ≠ 0 ∧ v.1.val%4 = 2)
instance (v : Vertex L) : Decidable (terminal v) := by unfold terminal; infer_instance
instance (v : Vertex L) : Decidable (blue v) := by unfold blue; infer_instance

def n (L : ℕ) : ℤ := (L:ℤ)^2
def depth (v : Vertex L) : ℤ :=
  if blue v then L-1-(v.2.val:ℤ) else v.2.val
def fare (d : Vertex L → ℤ) (v x : Vertex L) : ℤ :=
  100*n L - depth x * L + (if blue x then 0 else d v)

def cheap (x y : Vertex L) : Prop :=
  (x.2.val = 0 ∧ y.2.val = 0) ∨ (x.2.val+1 = L ∧ y.2.val+1=L) ∨
    (x.1 = y.1 ∧ (blue x ↔ blue y))
instance (x y : Vertex L) : Decidable (cheap x y) := by unfold cheap; infer_instance

def raw (d : Vertex L → ℤ) (x y : Vertex L) : ℤ :=
  if terminal x then if x.2 = y.2 then fare d x y else 500*n L
  else if terminal y then if y.2 = x.2 then fare d y x else 500*n L
  else if cheap x y then L else 10*n L

-- Symmetrize even away from adjacent pairs.
noncomputable def price (d : Vertex L → ℤ) (e : Edge (Vertex L)) : ℝ :=
  ((raw d e.1 e.2 : ℤ) : ℝ)/2 + ((raw d e.2 e.1 : ℤ):ℝ)/2

theorem rawSym (d : Vertex L → ℤ) {x y : Vertex L} (h : side x y) :
    raw d x y = raw d y x := by
  have ch : cheap x y ↔ cheap y x := by unfold cheap; rw [eq_comm (a:=y.1),iff_comm (a:=blue y),and_comm (a:=x.2.val=0),and_comm (a:=x.2.val+1=L)]
  by_cases a : terminal x
  · by_cases b : terminal y
    · have ne : x.2 ≠ y.2 := by unfold terminal at a b; unfold side at h;omega
      simp [raw,a,b,ne,Ne.symm ne]
    · simp [raw,a,b]
  · by_cases b : terminal y
    · simp [raw,a,b]
    · simp [raw,a,b,ch]

theorem priceSym (d : Vertex L → ℤ) (x y : Vertex L) : price d (x,y) = price d (y,x) := add_comm _ _

theorem priceRaw (d : Vertex L → ℤ) {x y : Vertex L} (h : side x y) :
    price d (x,y) = (raw d x y:ℝ) := by
  simp only [price,rawSym d h]
  ring

def allow (d : Vertex L → ℤ) := ∀ x, -2*n L ≤ d x ∧ d x ≤ 2*n L
def toll (x : Vertex L) : ℤ := if terminal x then 97*n L else 0

theorem dim (v : Vertex L) : 0 < (L:ℤ) ∧ (L:ℤ) ≤ n L := by
  have a : (1:ℤ) ≤ L := by have := v.1.isLt; omega
  unfold n; constructor <;> nlinarith

theorem depthBound (v : Vertex L) : 0 ≤ depth v ∧ depth v < L := by
  unfold depth; split <;> omega

theorem scaledBound (v : Vertex L) : 0 ≤ depth v * L ∧ depth v * L ≤ n L := by
  obtain ⟨a,b⟩ := depthBound v
  exact ⟨mul_nonneg a (dim v).1.le,by unfold n; rw [sq]; exact mul_le_mul_of_nonneg_right b.le (dim v).1.le⟩

theorem fareBound {d : Vertex L → ℤ} (hd : allow d) (v x : Vertex L) :
    97*n L ≤ fare d v x ∧ fare d v x ≤ 102*n L := by
  have := hd v
  have := scaledBound x
  unfold fare
  split <;> omega

theorem rawBound {d : Vertex L → ℤ} (hd : allow d) {x y : Vertex L} (h : side x y) :
    0 < raw d x y ∧ toll x + toll y ≤ raw d x y := by
  have dl := dim x
  have a := fareBound hd x y
  have b := fareBound hd y x
  have nz : terminal x → terminal y → x.2 ≠ y.2 := by unfold terminal side at *; omega
  unfold raw toll
  split_ifs <;> first | omega | exact (nz (by assumption) (by assumption) (by assumption)).elim

theorem pricePos {d : Vertex L → ℤ} (hd : allow d) (x y : Vertex L) (h : side x y) :
    0 < price d (x,y) := by rw [priceRaw d h]; exact_mod_cast (rawBound hd h).1

theorem positiveN (v : Vertex L) : (0:ℝ) < n L := by
  have h := dim v; exact_mod_cast (show 0 < n L by omega)
#print axioms pricePos
end KleinSwap.Grid

namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ} {d : Vertex L → ℤ}
def dcol (a b : Fin L) : ℤ := |(a.val:ℤ)-b.val|
def travel (v x : Vertex L) : ℤ := (depth v + depth x + dcol v.1 x.1) * L

def border (l : 1 < L) (b : Bool) : Fin L :=
  if b then ⟨L-1,by omega⟩ else ⟨0,by omega⟩

theorem line (f : Fin L → Vertex L) (a b : Fin L)
    (steps : ∀ u v, a.val ≤ u.val → v.val ≤ b.val → v.val = u.val + 1 →
      side (f u) (f v) ∧ raw d (f u) (f v) = L)
    (ab : a.val ≤ b.val) :
    ∃ p, Walk side (f a) (f b) p ∧ cost (price d) p = ((dcol b a * L:ℤ):ℝ) := by
  obtain ⟨b,hb⟩ := b
  change a.val ≤ b at ab
  induction b, ab using Nat.le_induction with
  | base =>
    refine ⟨[],.nil _,?_⟩
    simp [cost,dcol]
  | succ j hj ih =>
    let u : Fin L := ⟨j,by omega⟩
    let v : Fin L := ⟨j+1,hb⟩
    obtain ⟨p,hp,c⟩ := ih u.isLt (fun x y k t => steps x y k (by dsimp at *;omega))
    obtain ⟨e,g⟩ := steps u v hj le_rfl rfl
    have diff : dcol v a = dcol u a + 1 := by unfold dcol;dsimp [u,v]; rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)];omega
    refine ⟨_,hp.join (.step e (.nil _)),?_⟩
    rw [cost_join,c]
    have one : cost (price d) [(f u,f v)] = (L:ℝ) := by simp [cost,priceRaw d e,g]
    change _ + cost (price d) [(f u,f v)] = ((dcol v a * L:ℤ):ℝ)
    rw [one,diff]
    push_cast;ring

theorem atBorder (l : 1 < L) (b : Bool) (s t : Fin L) :
    ∃ p, Walk side (s,border l b) (t,border l b) p ∧ cost (price d) p = ((dcol t s * L:ℤ):ℝ) := by
  have step (x y : Fin L) (xy : y.val = x.val+1) :
      side (x,border l b) (y,border l b) ∧ raw d (x,border l b) (y,border l b) = L := by
    refine ⟨.inr ⟨rfl,.inl xy.symm⟩,?_⟩
    have n (v : Fin L) : ¬terminal (v,border l b) := by
      cases b <;> simp [terminal,border] <;> omega
    have e : cheap (x,border l b) (y,border l b) := by
      cases b
      · exact .inl ⟨rfl,rfl⟩
      · right;left;simp [border];omega
    simp [raw,n,e]
  have aux (x y : Fin L) (xy : x.val ≤ y.val) := line (d:=d) (fun i => (i,border l b)) x y
    (fun i j _ _ k => step i j k) xy
  rcases le_total s.val t.val with h|h
  · exact aux _ _ h
  · obtain ⟨p,hp,c⟩ := aux _ _ h
    refine ⟨_,walkRev reverseSide hp,?_⟩
    rw [costRev (priceSym d),c,show dcol s t = dcol t s from abs_sub_comm _ _]

def rail (b : Bool) (x : Vertex L) : Prop := x.1.val % 4 = (if b then 2 else 0) ∧
  (if b then 0 < x.2.val else x.2.val + 1 < L)

theorem railFacts {b : Bool} {x : Vertex L} (h : rail b x) :
    ¬ terminal x ∧ (blue x ↔ b = true) := by
  unfold rail at h
  cases b <;> simp [terminal,blue] at * <;> omega

theorem climb (l : 1 < L) {b : Bool} {x : Vertex L} (h : rail b x) :
    ∃ p, Walk side x (x.1,border l b) p ∧ cost (price d) p = ((depth x * L:ℤ):ℝ) := by
  have step (i j : Fin L) (u : rail b (x.1,i)) (v : rail b (x.1,j)) (ij : j.val = i.val+1) :
      side (x.1,i) (x.1,j) ∧ raw d (x.1,i) (x.1,j) = L := by
    have c : cheap (x.1,i) (x.1,j) := .inr (.inr ⟨rfl,(railFacts u).2.trans (railFacts v).2.symm⟩)
    exact ⟨.inl ⟨rfl,.inl ij.symm⟩,by simp [raw,(railFacts u).1,(railFacts v).1,c]⟩
  have c := (railFacts h).2
  cases b with
  | false =>
    obtain ⟨p,hp,val⟩ := line (d:=d) (fun i => (x.1,i)) (border l false) x.2 (by
      intro i j hi hj ij
      apply step i j _ _ ij <;> simp [rail] at * <;> omega) (by simp [border])
    refine ⟨_,walkRev reverseSide hp,?_⟩
    rw [costRev (priceSym d),val]
    simp [depth,c,dcol,border]
  | true =>
    obtain ⟨p,hp,val⟩ := line (d:=d) (fun i => (x.1,i)) x.2 (border l true) (by
      intro i j hi hj ij
      apply step i j _ _ ij <;> simp [rail] at * <;> omega) (by simp [border];omega)
    refine ⟨_,hp,?_⟩
    rw [val,show dcol (border l true) x.2 = depth x by simp [depth,c,dcol,border];rw [abs_of_nonneg (by omega)];omega]
#print axioms climb
end KleinSwap.Grid

namespace KleinSwap.Grid
open BitScale Finset
variable {L : ℕ} {d : Vertex L → ℤ}

theorem travelPath (l : 1 < L) {b : Bool} {x y : Vertex L}
    (h : rail b x) (g : rail b y) :
    ∃ p, Walk side x y p ∧ cost (price d) p = (travel x y:ℝ) := by
  obtain ⟨a,ha,ca⟩ := climb (d:=d) l h
  obtain ⟨c,hc,cc⟩ := climb (d:=d) l g
  obtain ⟨e,he,ce⟩ := atBorder (d:=d) l b x.1 y.1
  refine ⟨_,(ha.join he).join (walkRev reverseSide hc),?_⟩
  rw [cost_join,cost_join,costRev (priceSym _),ca,cc,ce,show dcol y.1 x.1 = dcol x.1 y.1 from abs_sub_comm _ _]
  unfold travel
  push_cast; ring

theorem dcolBound (a b : Fin L) : 0 ≤ dcol a b ∧ dcol a b ≤ L := by
  unfold dcol; rw [abs_le]; exact ⟨abs_nonneg _,by omega⟩

theorem tripBound (x y : Vertex L) : travel x y ≤ 3*n L := by
  unfold travel n
  have h := (dcolBound x.1 y.1).2
  have z : depth x + depth y + dcol x.1 y.1 ≤ 3*L := by
    have := depthBound x; have := depthBound y; omega
  linarith [mul_le_mul_of_nonneg_right z (dim x).1.le]

def lens (v x : Vertex L) : ℤ :=
  if blue x ↔ blue v then
    if x.1=v.1 then -depth x else dcol v.1 x.1 + depth x
  else 0

theorem colorCheap {x y : Vertex L} (h : cheap x y) : blue x ↔ blue y := by
  rcases h with g|g|g
  · simp [blue,g.1,g.2]
  · simp [blue,g.1,g.2]
  · exact g.2

theorem near {x y : Vertex L} (v : Vertex L) (e : side x y) (a : cheap x y) :
    lens v y ≤ lens v x + 1 := by
  have col := colorCheap a
  have cy : (blue y ↔ blue v) ↔ (blue x ↔ blue v) := by rw [col]
  unfold lens
  simp only [cy]
  split
  · have h : |depth x-depth y| ≤ 1 := by
      unfold depth
      simp only [col]
      unfold side at e
      rw [abs_le];split <;> omega
    by_cases f : x.1 = y.1
    · rw [f]; rw [abs_le] at h; split <;> omega
    have both : depth x = 0 ∧ depth y = 0 := by
      unfold depth blue
      rcases a with k|k|k
      · split_ifs <;> omega
      · split_ifs <;> omega
      · exact (f k.1).elim
    have z (t : Vertex L) (g : depth t=0) :
        (if t.1 = v.1 then -depth t else dcol v.1 t.1 + depth t) = dcol v.1 t.1 := by
      rw [g];split <;> simp_all only [dcol,sub_self,abs_zero,neg_zero,add_zero]
    rw [z x both.1,z y both.2]
    unfold dcol
    unfold side at e
    rw [abs_le]; have u := le_abs_self ((v.1.val:ℤ)-x.1.val)
    have v' := neg_le_abs ((v.1.val:ℤ)-x.1.val)
    omega
  · omega

theorem expensive {d : Vertex L → ℤ} (hd : allow d) {x y : Vertex L}
    (h : ¬cheap x y) : 10*n L ≤ raw d x y := by
  have a := fareBound hd x y
  have b := fareBound hd y x
  have := dim x
  unfold raw; split_ifs <;> omega

theorem rate (hd : allow d) (v x y : Vertex L) (e : side x y) :
    (lens v y - lens v x)*L ≤ raw d x y := by
  by_cases h : cheap x y
  · have he : (lens v y - lens v x)*L ≤ L := by
      have a : lens v y - lens v x ≤ 1 := by linarith [near v e h]
      simpa using mul_le_mul_of_nonneg_right a (dim x).1.le
    apply he.trans
    have a := fareBound hd x y
    have b := fareBound hd y x
    have := dim x
    unfold raw; split_ifs <;> omega
  apply le_trans _ (expensive hd h)
  have bounds (t : Vertex L) : -(L:ℤ) ≤ lens v t ∧ lens v t ≤ 2*L := by
    have := depthBound t
    have := dcolBound v.1 t.1
    unfold lens;split_ifs <;> omega
  have a : lens v y - lens v x ≤ 10*(L:ℤ) := by linarith [(bounds y).2,(bounds x).1,(dim x).1]
  unfold n
  linarith only [mul_le_mul_of_nonneg_right a (dim x).1.le]

theorem lensBound (hd : allow d) {x y : Vertex L} {p} (h : Walk side x y p)
    (col : blue x ↔ blue y) (ne : y.1 ≠ x.1) : (travel x y:ℝ) ≤ cost (price d) p := by
  let f := fun v => (↑(lens x v * L : ℤ) : ℝ)
  have ad : Admissible side (price d) f := by
    intro u v e
    rw [priceRaw _ e]
    unfold f
    exact_mod_cast (show lens x v * ↑L ≤ lens x u * ↑L + raw d u v by linarith only [rate hd x u v e])
  have g := (telescope ad h).1
  unfold f lens at g
  simp only [col,iff_self,↓reduceIte,ne] at g
  unfold travel
  push_cast at *
  linarith
#print axioms lensBound
end KleinSwap.Grid
