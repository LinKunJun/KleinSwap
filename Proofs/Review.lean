import Mathlib.Tactic.Linarith

namespace KleinSwap
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
abbrev Edge (V : Type) := V × V
abbrev Route (V : Type) := List (Edge V)

inductive Walk (G : V → V → Prop) : V → V → Route V → Prop
| nil (s) : Walk G s s []
| step {s u t p} : G s u → Walk G u t p → Walk G s t ((s,u)::p)

variable {G : V → V → Prop} {s t u : V} {p q : Route V}
theorem Walk.join (a : Walk G s u p) (b : Walk G u t q) :
    Walk G s t (p ++ q) := by
  induction a with
  | nil => exact b
  | step e _ ih => exact .step e (ih b)

def cost (w : Edge V → R) (p : Route V) := (p.map w).sum

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem cost_join (w : Edge V → R) (p q : Route V) :
    cost w (p ++ q) = cost w p + cost w q := by
  simp [cost]

def Unique (G : V → V → Prop) (w : Edge V → R) (s t : V) (p : Route V) :=
  Walk G s t p ∧ ∀ q, Walk G s t q → p ≠ q → cost w p < cost w q

abbrev I := Fin 4
def A (i : I) : I := (#[1,0,3,2] : Array I)[i.val]!
def C (i : I) : I := (#[3,2,1,0] : Array I)[i.val]!
def B (i : I) : I := (#[2,3,0,1] : Array I)[i.val]!

theorem exchange (w : Edge V → R) (src x y z dst : I → V)
    (a b c d : I → Route V)
    (ha : ∀ i, Walk G (src i) (x i) (a i))
    (hb : ∀ i, Walk G (x i) (y i) (b i))
    (hc : ∀ i, Walk G (y i) (z i) (c i))
    (hd : ∀ i, Walk G (z i) (dst i) (d i))
    (hx : ∀ i, x i = x (A i)) (hy : ∀ i, y i = y (B i))
    (hz : ∀ i, z i = z (C i))
    (depart : ∀ i, (b i).head? ≠ (b (A i)).head?)
    (nonempty : ∀ i, b i ≠ []) :
    ¬ ∀ i, Unique G w (src i) (dst i) (a i ++ (b i ++ (c i ++ d i))) := by
  intro uniq
  have perm : ∀ i, B (A i) = C i := by decide
  have gain (i : I) :
      cost w (b i) + cost w (c i) < cost w (b (A i)) + cost w (c (C i)) := by
    have e := hb (A i)
    rw [← hx i, hy (A i), perm i] at e
    have f := hc (C i)
    rw [← hz i] at f
    have win := (uniq i).2 _ ((ha i).join (e.join (f.join (hd i))))
    have diff : a i ++ (b i ++ (c i ++ d i)) ≠
        a i ++ (b (A i) ++ (c (C i) ++ d i)) := by
      intro eq
      have h := congrArg List.head? (List.append_cancel_left eq)
      apply depart i
      cases h1 : b i with
      | nil => exact (nonempty i h1).elim
      | cons _ _ =>
        cases h2 : b (A i) with
        | nil => exact (nonempty (A i) h2).elim
        | cons _ _ => rw [h1,h2] at h; exact h
    have h := win diff
    simp only [cost_join] at h
    linarith
  have g := add_lt_add (add_lt_add (gain 0) (gain 1)) (add_lt_add (gain 2) (gain 3))
  change (_ : R) < (cost w (b 1) + cost w (c 3) + (cost w (b 0) + cost w (c 2))) +
    (cost w (b 3) + cost w (c 1) + (cost w (b 2) + cost w (c 0))) at g
  linarith
end KleinSwap

namespace BitScale
structure Entry where
  A : ℤ
  B : ℤ
  C : ℤ
def X (e : Entry) := e.A - e.B
def Y (e : Entry) := e.A - e.C
def U (e : Entry) := e.B - e.C

-- Entrances u and v compete at one sink. First root chooses v, second chooses u.
def Test (gu gv hu hv : ℤ) : Prop :=
  ∃ r s : ℤ, gv + s < gu + r ∧ hu + r < hv + s

theorem gap {gu gv hu hv : ℤ} (h : Test gu gv hu hv) :
    gu - hu ≥ gv - hv + 2 := by
  obtain ⟨r,s,h₁,h₂⟩ := h
  omega

structure Cell where
  o : Entry
  v : Entry
  e : Entry
  f : Entry
  g : Entry

def Valid (t : Cell) : Prop :=
  Test t.g.A t.f.A t.g.C t.f.C ∧
  Test t.f.A t.e.A t.f.B t.e.B ∧
  Test t.f.B t.v.B t.f.C t.v.C ∧
  Test t.e.A t.v.A t.e.C t.v.C ∧
  Test t.o.B t.e.B t.o.C t.e.C ∧
  Test t.o.A t.v.A t.o.B t.v.B

def input (t : Cell) := Y t.v - Y t.o
def output (t : Cell) := Y t.g - Y t.o

theorem double {t : Cell} (h : Valid t) : output t ≥ 2 * input t + 12 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  unfold output input Y
  linarith only [gap a,gap b,gap c,gap d,gap e,gap f]

def Transfer (p q : Cell) : Prop :=
  (Test q.v.A p.g.A q.v.C p.g.C ∧ Test p.o.A q.o.A p.o.C q.o.C) ∨
  ∃ au av cu cv a'u a'v c'u c'v : ℤ,
    Test av p.g.A cv p.g.C ∧ Test p.o.A au p.o.C cu ∧
    Test q.v.A a'v q.v.C c'v ∧ Test a'u q.o.A c'u q.o.C ∧
    Test a'v a'u av au ∧ Test c'u c'v cu cv

theorem pass {p q : Cell} (h : Transfer p q) : input q ≥ output p + 4 := by
  unfold input output Y
  rcases h with ⟨a,b⟩ | ⟨_,_,_,_,_,_,_,_,a,b,c,d,e,f⟩
  · linarith only [gap a,gap b]
  · linarith only [gap a,gap b,gap c,gap d,gap e,gap f]

def Bounded (peak : ℤ) (v : Entry) :=
  1 ≤ v.A ∧ v.A ≤ peak ∧ 1 ≤ v.C ∧ v.C ≤ peak

theorem rectangle (t : ℕ → Cell) (N : ℕ) (peak : ℤ)
    (start : Test (t 0).v.A (t 0).o.A (t 0).v.C (t 0).o.C)
    (valid : ∀ i ≤ N, Valid (t i))
    (links : ∀ i < N, Transfer (t i) (t (i+1)))
    (lo : Bounded peak (t N).o) (hi : Bounded peak (t N).g) :
    peak ≥ 9 * 2^(N+1) - 9 := by
  have growth (i : ℕ) (h : i ≤ N) : input (t i) ≥ 18 * 2^i - 16 := by
    induction i with
    | zero =>
      unfold input Y
      linarith only [gap start]
    | succ i ih =>
      have hi : i < N := h
      rw [pow_succ]
      linarith only [ih hi.le, double (valid i hi.le), pass (links i hi)]
  have u : output (t N) ≤ 2*(peak-1) := by
    unfold output Y
    unfold Bounded at lo hi
    omega
  rw [pow_succ]
  linarith only [u, double (valid N le_rfl), growth N le_rfl]

end BitScale

namespace BitScale
def Tied (gu gv hu hv : ℤ) : Prop :=
  ∃ r s : ℤ, gv + s = gu + r ∧ hu + r = hv + s

theorem tie {gu gv hu hv : ℤ} (h : Tied gu gv hu hv) :
    gu - hu = gv - hv := by
  obtain ⟨r,s,h₁,h₂⟩ := h
  omega

def Weak (t : Cell) :=
  Tied t.v.A t.o.A t.v.B t.o.B ∧
  Tied t.e.A t.v.A t.e.C t.v.C ∧
  Tied t.e.B t.o.B t.e.C t.o.C ∧
  Tied t.f.A t.e.A t.f.B t.e.B ∧
  Tied t.f.B t.v.B t.f.C t.v.C ∧
  Tied t.g.A t.f.A t.g.C t.f.C ∧
  Tied t.g.B t.o.B t.g.C t.o.C

theorem weakDouble {t : Cell} (h : Weak t) :
    output t = 2 * input t ∧ X t.g - X t.o = 2 * input t := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  unfold output input X Y
  constructor <;> linarith only [tie a,tie b,tie c,tie d,tie e,tie f,tie g]

def WeakTransfer (p q : Cell) : Prop :=
  (Tied q.v.A p.g.A q.v.C p.g.C ∧ Tied p.o.A q.o.A p.o.C q.o.C) ∨
  ∃ au av cu cv a'u a'v c'u c'v : ℤ,
    Tied av p.g.A cv p.g.C ∧ Tied p.o.A au p.o.C cu ∧
    Tied q.v.A a'v q.v.C c'v ∧ Tied a'u q.o.A c'u q.o.C ∧
    Tied a'v a'u av au ∧ Tied c'u c'v cu cv

theorem weakPass {p q : Cell} (h : WeakTransfer p q) : input q = output p := by
  unfold input output Y
  rcases h with ⟨a,b⟩ | ⟨_,_,_,_,_,_,_,_,a,b,c,d,e,f⟩
  · linarith only [tie a,tie b]
  · linarith only [tie a,tie b,tie c,tie d,tie e,tie f]

theorem weakRectangle (t : ℕ → Cell) (N : ℕ) (peak au av cu cv uv vu : ℤ)
    (start₁ : Tied au (t 0).o.A cu (t 0).o.C)
    (start₂ : Tied av (t 0).v.A cv (t 0).v.C)
    (pathA : av = au + uv) (pathC : cu = cv + vu)
    (pos₁ : 1 ≤ uv) (pos₂ : 1 ≤ vu)
    (valid : ∀ i ≤ N, Weak (t i))
    (links : ∀ i < N, WeakTransfer (t i) (t (i+1)))
    (lo : Bounded peak (t N).o) (hi : Bounded peak (t N).g) :
    peak ≥ 2^(N+1) + 1 := by
  have growth (i : ℕ) (h : i ≤ N) : input (t i) ≥ 2 * 2^i := by
    induction i with
    | zero =>
      unfold input Y
      linarith only [tie start₁,tie start₂,pathA,pathC,pos₁,pos₂]
    | succ i ih =>
      have hi : i < N := h
      rw [pow_succ, weakPass (links i hi), (weakDouble (valid i hi.le)).1]
      linarith only [ih hi.le]
  have u : output (t N) ≤ 2*(peak-1) := by
    unfold output Y
    unfold Bounded at lo hi
    omega
  rw [pow_succ]
  linarith only [u, (weakDouble (valid N le_rfl)).1, growth N le_rfl]

theorem cross (t k l q e own : ℤ) (hk : 16 ≤ k)
    (hl : l ≤ -2 ∨ 2 ≤ l) (hq : q = 0 ∨ q = 1)
    (he : -k ≤ 8 * (e + 1)) (ho : 8 * (own - 1) ≤ k) :
    own < k * ((t+l-q)^2 - (t-q)^2 - (2*t-1)*l) + e := by
  have h : 2 ≤ (t+l-q)^2 - (t-q)^2 - (2*t-1)*l := by
    rcases hq with rfl | rfl <;> rcases hl with hl | hl <;> nlinarith
  have m := mul_le_mul_of_nonneg_left h (show 0 ≤ k by omega)
  linarith only [m,hk,he,ho]
end BitScale

namespace BitScale
def entry (c x y : ℤ) : Entry := ⟨c,c-x,c-y⟩
def strictCell (c h z : ℤ) : Cell :=
  ⟨entry c 0 h, entry c (-2) (h+z), entry c (z+4) (h+z+2),
   entry c (z+6) (h+2*z+10), entry c 0 (h+2*z+12)⟩

theorem realized {gu gv hu hv : ℤ} (h : gu - hu ≥ gv - hv + 2) :
    Test gu gv hu hv := by
  exact ⟨1-gu,-gv,by omega,by omega⟩

theorem cellValid (c h z : ℤ) : Valid (strictCell c h z) := by
  unfold Valid
  simp only [strictCell,entry]
  repeat' first | apply And.intro | apply realized
  all_goals omega

theorem columnValid (c c' h z : ℤ) :
    Transfer (strictCell c h z) (strictCell c' (h-2) (2*z+24)) := by
  left
  simp only [strictCell,entry]
  constructor <;> apply realized <;> omega

theorem rowValid (c c' h z k : ℤ) :
    Transfer (strictCell c h z) (strictCell c' 0 (2*z+24)) := by
  right
  refine ⟨k,k,k-(h-2),k-(h+2*z+14),k,k+2,k-2,k+2-(2*z+22),?_⟩
  simp only [strictCell,entry]
  repeat' first | apply And.intro | apply realized
  all_goals omega

theorem chainExists (N : ℕ) (c h : ℕ → ℤ) (init : h 0 = 0)
    (pattern : ∀ i < N, h (i+1) = h i - 2 ∨ h (i+1) = 0) :
    ∃ t : ℕ → Cell, Test (t 0).v.A (t 0).o.A (t 0).v.C (t 0).o.C ∧
    (∀ i ≤ N, Valid (t i)) ∧ (∀ i < N, Transfer (t i) (t (i+1))) := by
  let z : ℕ → ℤ := fun i => 26 * 2^i - 24
  refine ⟨fun i => strictCell (c i) (h i) (z i), ?_, fun i _ => cellValid _ _ _, ?_⟩
  · apply realized
    simp only [strictCell,entry,z,pow_zero,init]
    omega
  · intro i hi
    have step : z (i+1) = 2*z i + 24 := by
      unfold z
      rw [pow_succ]
      linarith
    dsimp only
    rw [step]
    rcases pattern i hi with hh|hh
    · rw [hh]; exact columnValid _ _ _ _
    · rw [hh]; exact rowValid _ _ _ _ 1

theorem sizeChoice (n p : ℕ) (hn : 256 ≤ n) (hp : 3 ≤ p) (hpn : p ≤ n) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 3*a ≤ p ∧ 29*a + 23*b ≤ n ∧
      p*n ≤ 65536*(a*b) := by
  let a := min (p/3) (n/128)
  let b := n/128
  have ha : p ≤ 256*a := by unfold a; omega
  have hb : n ≤ 256*b := by unfold b; omega
  refine ⟨a,b,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · unfold a; omega
  · unfold a b; omega
  · have h := Nat.mul_le_mul ha hb
    nlinarith only [h]
end BitScale


namespace BitScale
open KleinSwap
variable {V : Type} {G : V → V → Prop} {w : Edge V → ℤ}
def Two (s v t : V) : Route V := [(s,v),(v,t)]

theorem forceTest {g h u v t : V} (ne : u ≠ v)
    (gu : G g u) (hv : G h v)
    (a : Unique G w g t (Two g v t)) (b : Unique G w h t (Two h u t)) :
    Test (w (g,u)) (w (g,v)) (w (h,u)) (w (h,v)) := by
  have cut {x y z : V} (hw : Walk G x z (Two x y z)) : G y z := by
    cases hw with
    | step _ tail => cases tail with | step e _ => exact e
  have ga := a.2 (Two g u t) (.step gu (.step (cut b.1) (.nil t)))
    (by simp [Two,Ne.symm ne])
  have hb := b.2 (Two h v t) (.step hv (.step (cut a.1) (.nil t)))
    (by simp [Two,ne])
  exact ⟨w (u,t),w (v,t),by simpa [cost,Two] using ga,by simpa [cost,Two] using hb⟩

def Short (G : V → V → Prop) (w : Edge V → ℤ) (s t : V) (p : Route V) :=
  Walk G s t p ∧ ∀ q, Walk G s t q → cost w p ≤ cost w q

theorem forceTie {g h u v t : V}
    (a : Short G w g t (Two g v t)) (b : Short G w h t (Two h u t))
    (c : Short G w g t (Two g u t)) (d : Short G w h t (Two h v t)) :
    Tied (w (g,u)) (w (g,v)) (w (h,u)) (w (h,v)) := by
  refine ⟨w (u,t),w (v,t),?_,?_⟩
  · simpa [cost,Two] using le_antisymm (a.2 _ c.1) (c.2 _ a.1)
  · simpa [cost,Two] using le_antisymm (b.2 _ d.1) (d.2 _ b.1)

theorem shortPrefix {s u v : V} (p : Short G w s v (Two s u v)) :
    Short G w s u [(s,u)] := by
  obtain ⟨path,best⟩ := p
  cases path with
  | step e tail =>
    refine ⟨.step e (.nil u),?_⟩
    intro q h
    have win := best _ (h.join tail)
    rw [cost_join] at win
    simp [cost,Two] at win ⊢
    exact win

theorem cycle {a c u v : V}
    (p : Short G w a v (Two a u v)) (q : Short G w c u (Two c v u))
    (d : Short G w a v [(a,v)]) (e : Short G w c u [(c,u)]) :
    w (a,v) - w (c,v) - (w (a,u) - w (c,u)) = w (u,v) + w (v,u) := by
  have f := le_antisymm (p.2 _ d.1) (d.2 _ p.1)
  have g := le_antisymm (q.2 _ e.1) (e.2 _ q.1)
  simp [Two,cost] at f g
  omega
end BitScale

namespace KleinSwap
variable {V : Type}
def SameOrder (p q : Route V) : Prop :=
  ∀ (u v x y : V) (l m r l' m' r' : Route V),
    p = l ++ (u,x)::(m ++ (v,y)::r) →
    ∀ x' y', q = l' ++ (u,x')::(m' ++ (v,y')::r') → x = x'

def Before (p : Route V) (u x v y : V) : Prop :=
  ∃ l m r, p = l ++ (u,x)::(m ++ (v,y)::r)

theorem forcedReverse {p q : Route V} {u v x y x' y' : V}
    (consistent : SameOrder p q) (diff : x ≠ x')
    (hp : Before p u x v y)
    (hq : Before q u x' v y' ∨ Before q v y' u x') :
    Before q v y' u x' := by
  rcases hq with same|rev
  · obtain ⟨a,b,c,eq⟩ := hp
    obtain ⟨d,e,f,eq'⟩ := same
    exact (diff (consistent u v x y a b c d e f eq x' y' eq')).elim
  · exact rev

theorem noTriple {p q r : Route V} {u v x y x' y' x'' y'' : V}
    (pq : SameOrder p q) (pr : SameOrder p r) (qr : SameOrder q r)
    (d : x ≠ x') (e : x ≠ x'') (f : y' ≠ y'')
    (a : Before p u x v y)
    (b : Before q u x' v y' ∨ Before q v y' u x')
    (c : Before r u x'' v y'' ∨ Before r v y'' u x'') : False := by
  obtain ⟨i,j,k,l⟩ := forcedReverse pq d a b
  obtain ⟨m,n,o,h⟩ := forcedReverse pr e a c
  exact f (qr v u y' x' i j k m n o l y'' x'' h)

-- List form of the square-moment bound on claimed tails.
def sums (xs : List ℤ) := (xs.map (fun x => x*x)).sum
theorem cauchyList (xs : List ℤ) :
    xs.sum * xs.sum ≤ (xs.length : ℤ) * sums xs := by
  have aux (u v : ℤ) : 0 ≤ v*v*sums xs - 2*u*v*xs.sum + (xs.length:ℤ)*u*u := by
    induction xs with
    | nil => simp [sums]
    | cons x xs ih =>
      simp only [sums, List.map_cons, List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      linarith only [ih,sq_nonneg (v*x-u)]
  cases xs with
  | nil => simp
  | cons x xs =>
    let l := x::xs
    have h := aux l.sum l.length
    have pos : 0 < (l.length:ℤ) := by simp [l]
    apply le_of_mul_le_mul_left _ pos
    change (l.length:ℤ) * (l.sum*l.sum) ≤ (l.length:ℤ)*((l.length:ℤ)*sums l)
    change 0 ≤ (l.length:ℤ)*l.length*sums l - 2*l.sum*l.length*l.sum + (l.length:ℤ)*l.sum*l.sum at h
    linarith only [h]
end KleinSwap

namespace KleinSwap
def pairs (xs : List ℤ) := (xs.map (fun x => x*(x-1))).sum
def excess (xs : List ℤ) := xs.map (fun x => max (x-1) 0)

theorem excess_bounds (xs : List ℤ) :
    xs.sum ≤ (xs.length:ℤ) + (excess xs).sum ∧ sums (excess xs) ≤ pairs xs := by
  induction xs with
  | nil => simp [excess,sums,pairs]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih
    simp only [excess,sums,pairs,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at *
    by_cases h : 1 ≤ x
    · rw [max_eq_left (by omega : 0 ≤ x-1)]
      constructor
      · omega
      · linarith
    · rw [max_eq_right (by omega : x-1 ≤ 0)]
      constructor
      · omega
      · nlinarith [show x ≤ 0 by omega]

theorem branching (xs : List ℤ) (budget : ℤ) (bound : pairs xs ≤ budget) :
    (max (xs.sum - (xs.length:ℤ)) 0)^2 ≤ (xs.length:ℤ)*budget := by
  obtain ⟨a,b⟩ := excess_bounds xs
  have h := cauchyList (excess xs)
  have len : (excess xs).length = xs.length := by simp [excess]
  rw [len] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (b.trans bound) (by omega))
  by_cases e : xs.sum ≤ (xs.length:ℤ)
  · rw [max_eq_right (by omega : xs.sum - (xs.length:ℤ) ≤ 0)]
    nlinarith only [h',sq_nonneg (excess xs).sum]
  · rw [max_eq_left (by omega : 0 ≤ xs.sum - (xs.length:ℤ))]
    rw [pow_two]
    exact le_trans (mul_self_le_mul_self (by omega) (by omega)) h'

theorem directedMoment (xs : List ℤ) (n : ℤ)
    (pairCount : pairs xs ≤ 2*n*(n-1)) (simple : xs.sum ≤ n*n)
    (hn : 0 ≤ n) : sums xs ≤ 3*n^2 := by
  have id (ys : List ℤ) : sums ys = pairs ys + ys.sum := by
    induction ys with
    | nil => simp [sums,pairs]
    | cons y ys ih =>
      simp only [sums,pairs,List.map_cons,List.sum_cons] at *
      linarith
  linarith [id xs]

variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
theorem density (D t r err val : R) (hD : 0 < D) (ht : D ≤ t*t)
    (hr : r*r ≤ D) (he : err ≤ 16*t*r + D)
    (hv : 64*t*t - err ≤ 64*val) : D < 2*val := by
  have h : 2*t*r ≤ t*t + r*r := by nlinarith [sq_nonneg (t-r)]
  linarith

theorem varianceControl (a U V E pen scale : R)
    (ha : 0 < a) (hb : a ≤ 1) (hn : 0 ≤ V)
    (variance : a*U + (1-a)*V = E)
    (entropy : E ≤ a*pen) (costBound : pen ≤ scale) : U ≤ scale := by
  apply le_of_mul_le_mul_left _ ha
  have g := mul_nonneg (sub_nonneg.mpr hb) hn
  linarith [mul_le_mul_of_nonneg_left costBound ha.le]

end KleinSwap

namespace KleinSwap
variable {α : Type}

def small (k : ℕ) (P : α → Prop) (xs : List α) : Prop :=
  ∀ ys : List α, ys.Sublist xs → (∀ y ∈ ys, P y) → ys.length < k

theorem pickThree {xs : List α} {P Q R : α → Prop} {k : ℕ}
    (p : small k P xs) (q : small k Q xs) (r : small k R xs)
    (h : 3*k ≤ xs.length) : ∃ x ∈ xs, ¬P x ∧ ¬Q x ∧ ¬R x := by
  classical
  by_contra fail
  let a := xs.filter (fun x => decide (P x))
  let b := xs.filter (fun x => decide (Q x))
  let c := xs.filter (fun x => decide (R x))
  have ha := p a (List.filter_sublist) (by simp [a])
  have hb := q b (List.filter_sublist) (by simp [b])
  have hc := r c (List.filter_sublist) (by simp [c])
  have cover (ys : List α) (sub : ∀ y ∈ ys, y ∈ xs) :
      ys.length ≤ (ys.filter (fun x => decide (P x))).length +
        (ys.filter (fun x => decide (Q x))).length +
        (ys.filter (fun x => decide (R x))).length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h' := ih (by intro z hz; exact sub z (List.mem_cons_of_mem _ hz))
      have dis : P y ∨ Q y ∨ R y := by
        by_contra! hn
        exact fail ⟨y,sub y (by simp),hn⟩
      by_cases o : P y <;> by_cases t : Q y <;> by_cases f : R y <;>
        simp [o,t,f] at dis ⊢ <;> omega
  have bound : xs.length ≤ a.length+b.length+c.length := cover xs (by simp)
  omega

theorem pickTwo {xs : List α} {P Q : α → Prop} {k : ℕ}
    (p : small k P xs) (q : small k Q xs) (h : 2*k ≤ xs.length) :
    ∃ x ∈ xs, ¬ P x ∧ ¬ Q x := by
  classical
  let a := xs.filter (fun x => decide (P x))
  let b := xs.filter (fun x => !decide (P x))
  have ha := p a List.filter_sublist (by simp [a])
  have split : a.length + b.length = xs.length := by
    unfold a b
    clear a b ha p q h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hs : (xs.filter (fun x => decide (P x))).length +
          (xs.filter (fun x => !decide (P x))).length = xs.length := by
        exact ih
      by_cases h : P x <;> simp [h] <;> omega
  by_contra fail
  have hb := q b List.filter_sublist (by
    intro y hy
    simp [b] at hy
    by_contra hn
    exact fail ⟨y,hy.1,hy.2,hn⟩)
  omega
end KleinSwap


namespace KleinSwap
variable {α : Type}
def neighbors (E : α → α → Bool) (x : α) (ys : List α) := ys.filter (E x)

def Expansion (E : α → α → Bool) (xs ys : List α) (k m d : ℕ) :=
  ∀ u v, List.Sublist u xs → List.Sublist v ys →
  k ≤ u.length → k ≤ v.length →
  ∃ x ∈ u, m*v.length ≤ d*(neighbors E x v).length

theorem badSmall {E : α → α → Bool} {xs ys a b : List α} {k m d : ℕ}
    (expand : Expansion E xs ys k m d)
    (ha : a.Sublist xs) (hb : b.Sublist ys) (size : k ≤ b.length) :
    small k (fun x => d*(neighbors E x b).length < m*b.length) a := by
  intro u sub bad
  by_contra! h
  obtain ⟨x,hx,good⟩ := expand u b (sub.trans ha) hb h size
  exact (Nat.not_lt.mpr good) (bad x hx)

theorem embedding (red blue green : α → α → Bool) (a b c d : List α)
    (k m n : ℕ) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (sa : 3*k ≤ a.length)
    (sb : k ≤ b.length) (sc : k ≤ c.length) (sd : k ≤ d.length)
    (b1 : n*(2*k) ≤ m*b.length)
    (c1 : n*(n*k) ≤ m*(m*c.length))
    (d1 : n*(n*k) ≤ m*(m*d.length))
    (scale : m ≤ n)
    (ab : Expansion red a b k m n) (ac : Expansion blue a c k m n)
    (ad : Expansion green a d k m n) (bc : Expansion green b c k m n)
    (bd : Expansion blue b d k m n) (cd : Expansion red c d k m n) :
    ∃ x ∈ a, ∃ y ∈ b, ∃ z ∈ c, ∃ t ∈ d,
      red x y ∧ red z t ∧ blue x z ∧ blue y t ∧ green x t ∧ green y z := by
  obtain ⟨x,hx,hb,hc,hd⟩ := pickThree
    (badSmall ab (.refl _) (.refl _) sb)
    (badSmall ac (.refl _) (.refl _) sc)
    (badSmall ad (.refl _) (.refl _) sd) sa
  simp only [not_lt] at hb hc hd
  have bsize := le_of_mul_le_mul_left (b1.trans hb) hn
  have mid (u v : ℕ) (h : n*(n*k) ≤ m*(m*u)) (h' : m*u ≤ n*v) :
      n*k ≤ m*v := by
    apply le_of_mul_le_mul_left _ hn
    rw [mul_left_comm n m v]
    exact h.trans (Nat.mul_le_mul_left _ h')
  have csize := mid _ _ c1 hc
  have dsize := mid _ _ d1 hd
  have lower (v : ℕ) (h : n*k ≤ m*v) : k ≤ v :=
    le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ scale)) hn
  have sub (E : α → α → Bool) (i : α) (l : List α) : (neighbors E i l).Sublist l :=
    List.filter_sublist
  obtain ⟨y,hy,hz,ht⟩ := pickTwo
    (badSmall bc (sub red x b) (sub blue x c) (lower _ csize))
    (badSmall bd (sub red x b) (sub green x d) (lower _ dsize)) bsize
  simp only [not_lt] at hz ht
  obtain ⟨z,zmem,win⟩ := cd _ _
    ((sub green y _).trans (sub blue x c)) ((sub blue y _).trans (sub green x d))
    (le_of_mul_le_mul_left (csize.trans hz) hn)
    (le_of_mul_le_mul_left (dsize.trans ht) hn)
  have positive := lt_of_lt_of_le (Nat.mul_pos hm
    (lt_of_lt_of_le hk (le_of_mul_le_mul_left (dsize.trans ht) hn))) win
  have nz : (neighbors red z (neighbors blue y (neighbors green x d))).length ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at positive
    omega
  obtain ⟨t,tmem⟩ := List.exists_mem_of_ne_nil _ (show neighbors red z
    (neighbors blue y (neighbors green x d)) ≠ [] from fun eq => nz (by rw [eq]; rfl))
  simp only [neighbors,List.mem_filter] at hy zmem tmem
  exact ⟨x,hx,y,hy.1,z,zmem.1.1,t,tmem.1.1.1,hy.2,tmem.2,zmem.1.2,tmem.1.2,tmem.1.1.2,zmem.2⟩
end KleinSwap


namespace KleinSwap
variable {α : Type}
def edgeCount (E : α → α → Bool) (u v : List α) :=
  (u.map fun x => (neighbors E x v).length).sum

theorem denseExpansion (E : α → α → Bool) (xs ys : List α) (k m n : ℕ)
    (hk : 0 < k)
    (h : ∀ u v, List.Sublist u xs → List.Sublist v ys →
      k ≤ u.length → k ≤ v.length →
      u.length*(m*v.length) ≤ n*edgeCount E u v) :
    Expansion E xs ys k m n := by
  intro u v hu hv su sv
  by_contra! bad
  have lt (l : List α) (sub : l.Sublist u) :
      n * edgeCount E l v + l.length ≤ l.length*(m*v.length) := by
    induction l with
    | nil => simp [edgeCount]
    | cons a l ih =>
      have ha := bad a (sub.subset (by simp))
      have hb := ih ((List.sublist_cons_self _ _).trans sub)
      simp only [edgeCount,List.map_cons,List.sum_cons,List.length_cons,
        Nat.add_mul,Nat.one_mul,Nat.mul_add] at hb ⊢
      omega
  have l := lt u (.refl _)
  have r := h u v hu hv su sv
  omega

theorem countLe (E : α → α → Bool) (u v : List α) :
    edgeCount E u v ≤ u.length*v.length := by
  induction u with
  | nil => simp [edgeCount]
  | cons x u ih =>
    have h : (neighbors E x v).length ≤ v.length := List.filter_sublist.length_le
    simp only [edgeCount,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

-- The denominator q is shared by the bounded off-diagonal weights.
def mass (f : α → α → ℕ) (u v : List α) :=
  (u.map fun i => (v.map (f i)).sum).sum

theorem massLe (f : α → α → ℕ) (q : ℕ) (u v : List α)
    (bounded : ∀ x ∈ u, ∀ y ∈ v, f x y ≤ q) :
    mass f u v ≤ q * edgeCount (fun x y => decide (0 < f x y)) u v := by
  have row (x : α) (hx : x ∈ u) (l : List α) (hl : l.Sublist v) :
      (l.map (f x)).sum ≤ q * (l.filter (fun y => decide (0 < f x y))).length := by
    induction l with
    | nil => simp
    | cons y l ih =>
      have h := bounded x hx y (hl.subset (by simp))
      have t := ih ((List.sublist_cons_self _ _).trans hl)
      by_cases e : 0 < f x y
      · simp [e,Nat.mul_add]; omega
      · simp [show f x y = 0 by omega]; exact t
  have aux (l : List α) (hl : l.Sublist u) :
      mass f l v ≤ q * edgeCount (fun x y => decide (0 < f x y)) l v := by
    induction l with
    | nil => simp [mass,edgeCount]
    | cons x l ih =>
      have h := row x (hl.subset (by simp)) v (.refl _)
      have t := ih ((List.sublist_cons_self _ _).trans hl)
      simp only [mass,edgeCount,neighbors,List.map_cons,List.sum_cons,Nat.mul_add] at t ⊢
      exact Nat.add_le_add h t
  exact aux u (.refl _)

theorem massExpansion (f : α → α → ℕ) (q k m n : ℕ) (xs ys : List α)
    (hq : 0 < q) (hk : 0 < k)
    (bounded : ∀ x ∈ xs, ∀ y ∈ ys, f x y ≤ q)
    (h : ∀ u v, List.Sublist u xs → List.Sublist v ys →
       k ≤ u.length → k ≤ v.length →
       q*(u.length*(m*v.length)) ≤ n*mass f u v) :
    Expansion (fun x y => decide (0 < f x y)) xs ys k m n := by
  apply denseExpansion _ _ _ _ _ _ hk
  intro u v hu hv su sv
  apply le_of_mul_le_mul_left _ hq
  rw [mul_left_comm q n]
  exact (h _ _ hu hv su sv).trans (Nat.mul_le_mul_left _
    (massLe f q u v (fun x hx y hy => bounded x (hu.subset hx) y (hv.subset hy))))
end KleinSwap

namespace BitScale
open KleinSwap
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
def Admissible (G : V → V → Prop) (w : Edge V → R) (d : V → R) :=
  ∀ u v, G u v → d v ≤ d u + w (u,v)
def Tight (w : Edge V → R) (d : V → R) (p : Route V) :=
  ∀ e ∈ p, d e.2 = d e.1 + w e
variable {G : V → V → Prop} {s t : V} {p : Route V}

theorem telescope {w : Edge V → R} {d : V → R}
    (adm : Admissible G w d) (walk : Walk G s t p) :
    d t ≤ d s + cost w p ∧ (d t = d s + cost w p ↔ Tight w d p) := by
  induction walk with
  | nil => simp [cost,Tight]
  | @step s u t p e tail ih =>
    have a := adm s u e
    have b := ih.1
    have c : cost w ((s,u)::p) = w (s,u) + cost w p := by simp [cost]
    rw [c]
    constructor
    · linarith
    · have ht : Tight w d ((s,u)::p) ↔ d u = d s + w (s,u) ∧ Tight w d p := by
        simp [Tight]
      rw [ht,← ih.2]
      constructor
      · intro h
        constructor <;> linarith
      · rintro ⟨l,r⟩
        linarith

def Optimal (G : V → V → Prop) (w : Edge V → R) (s t : V) (p : Route V) :=
  Walk G s t p ∧ ∀ q, Walk G s t q → cost w p ≤ cost w q

theorem optimal_iff {w : Edge V → R} {d : V → R}
    (adm : Admissible G w d)
    (attain : ∃ q, Walk G s t q ∧ Tight w d q) :
    Optimal G w s t p ↔ Walk G s t p ∧ Tight w d p := by
  obtain ⟨q,hq,tq⟩ := attain
  constructor
  · rintro ⟨hp,best⟩
    refine ⟨hp,(telescope adm hp).2.mp ?_⟩
    linarith only [(telescope adm hp).1,(telescope adm hq).2.mpr tq,best q hq]
  · rintro ⟨hp,tp⟩
    refine ⟨hp,fun r hr => ?_⟩
    linarith only [(telescope adm hp).2.mpr tp,(telescope adm hr).1]

theorem profile {w : Edge V → R} {d : V → R}
    {w' : Edge V → ℤ} {d' : V → ℤ}
    (adm : Admissible G w d) (adm' : Admissible G w' d')
    (attain : ∃ q, Walk G s t q ∧ Tight w d q)
    (same : ∀ u v, G u v → (d v = d u + w (u,v) ↔ d' v = d' u + w' (u,v))) :
    Optimal G w s t p ↔ Optimal G w' s t p := by
  have eq {a b : V} {r : Route V} (h : Walk G a b r) :
      Tight w d r ↔ Tight w' d' r := by
    induction h with
    | nil => simp [Tight]
    | @step x y z l e tail ih =>
      simp only [Tight,List.forall_mem_cons] at ih ⊢
      exact and_congr (same x y e) ih
  have newAttain : ∃ q, Walk G s t q ∧ Tight w' d' q := by
    obtain ⟨q,h,tq⟩ := attain
    exact ⟨q,h,(eq h).mp tq⟩
  rw [optimal_iff adm attain,optimal_iff adm' newAttain]
  exact and_congr_right eq

def rankedWeight (n : ℤ) (f g : V → ℤ) (used : V → V → Bool) (e : Edge V) :=
  if used e.1 e.2 then max (f e.2-f e.1) (g e.2-g e.1) else n

theorem rankedArc (n a b c d : ℤ) (used : Bool)
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n)
    (hc : 1 ≤ c ∧ c ≤ n) (hd : 1 ≤ d ∧ d ≤ n)
    (orient : used → (0 < b-a ∧ d-c < 0) ∨ (0 < d-c ∧ b-a < 0) ∨
      (0 < b-a ∧ b-a = d-c)) :
    let w := if used then max (b-a) (d-c) else n
    1 ≤ w ∧ w ≤ n ∧ b ≤ a+w ∧ d ≤ c+w ∧
    (b = a+w ↔ used = true ∧ a < b) ∧ (d = c+w ↔ used = true ∧ c < d) := by
  cases used <;> simp at * <;> omega
end BitScale

namespace BitScale
open KleinSwap
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def prior (k f : V → R) (x y : V) := k x < k y ∨ (k x = k y ∧ f x < f y)
noncomputable def rank (vs : List V) (k f : V → R) (x : V) : ℤ := by
  classical
  exact 1 + ((vs.filter fun y => decide (prior k f y x)).length : ℤ)

omit [CommRing R] [IsStrictOrderedRing R] in
theorem rankLimits (vs : List V) (k f : V → R) (x : V) (mem : x ∈ vs) :
    1 ≤ rank vs k f x ∧ rank vs k f x ≤ (vs.length : ℤ) := by
  classical
  unfold rank
  have aux (l : List V) (h : x ∈ l) :
      (l.filter fun y => decide (prior k f y x)).length < l.length := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
      rcases List.mem_cons.mp h with rfl | h
      · have t : (l.filter fun y => decide (prior k f y x)).length ≤ l.length :=
          List.filter_sublist.length_le
        have e : ¬ prior k f x x := by simp [prior]
        simp [e]; omega
      · have t := ih h
        by_cases z : prior k f a x <;> simp only [List.filter_cons, decide_eq_true_eq, z, ↓reduceIte, List.length_cons] <;> omega
  have t := aux vs mem
  omega

omit [CommRing R] [IsStrictOrderedRing R] in
theorem rankStrict (vs : List V) (k f : V → R) (x y : V) (mem : x ∈ vs)
    (lt : prior k f x y) : rank vs k f x < rank vs k f y := by
  classical
  have trans (a : V) (h : prior k f a x) : prior k f a y := by
    unfold prior at *
    rcases h with h|⟨h,g⟩ <;> rcases lt with lt|⟨lt,i⟩
    · left; exact lt_trans h lt
    · left; exact lt_of_lt_of_eq h lt
    · left; exact lt_of_eq_of_lt h lt
    · exact Or.inr ⟨h.trans lt,lt_trans g i⟩
  have aux (l : List V) :
      (l.filter fun a => decide (prior k f a x)).length + (if x ∈ l then 1 else 0) ≤
      (l.filter fun a => decide (prior k f a y)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases e : x = a
      · subst a
        have ir : ¬ prior k f x x := by simp [prior]
        simp [ir,lt]
        split at ih <;> omega
      · by_cases t : prior k f a x
        · simp [t,trans a t,e] ; omega
        · by_cases u : prior k f a y <;> simp [e,t,u] <;> omega
  have h := aux vs
  simp only [mem, ↓reduceIte] at h
  unfold rank
  omega

theorem equalGap (vs : List V) (k f : V → R) (x y : V) (same : k x = k y) :
    rank vs k f y - rank vs k f x =
    rank vs (fun v => - k v) f y - rank vs (fun v => - k v) f x := by
  classical
  induction vs with
  | nil => simp [rank]
  | cons a vs ih =>
    unfold rank at ih ⊢
    rcases lt_trichotomy (k a) (k x) with h|h|h
    · have h' := lt_of_lt_of_eq h same
      simp [prior,h,h',ne_of_lt h,ne_of_lt h',not_lt.mpr h.le,not_lt.mpr h'.le] at *
      omega
    · by_cases p : f a < f x <;> by_cases q : f a < f y <;>
        simp [prior,h,same,p,q] at * <;> omega
    · have h' := lt_of_eq_of_lt same.symm h
      simp [prior,h,h',ne_of_gt h,ne_of_gt h',not_lt.mpr h.le,not_lt.mpr h'.le] at *
      omega
end BitScale

namespace BitScale
open KleinSwap
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem twoRoots (vs : List V) (allV : ∀ x : V, x ∈ vs)
    (G : V → V → Prop) (w : Edge V → R) (f g : V → R) (s r : V)
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (af : Admissible G w f) (ag : Admissible G w g)
    (sf : ∀ t p, Walk G s t p → ∃ q, Walk G s t q ∧ Tight w f q)
    (sg : ∀ t p, Walk G r t p → ∃ q, Walk G r t q ∧ Tight w g q) :
    ∃ W : Edge V → ℤ,
      (∀ x y, G x y → 1 ≤ W (x,y) ∧ W (x,y) ≤ (vs.length:ℤ)) ∧
      (∀ t p, Optimal G w s t p ↔ Optimal G W s t p) ∧
      (∀ t p, Optimal G w r t p ↔ Optimal G W r t p) := by
  classical
  let k := fun x => f x - g x
  let F := rank vs k f
  let H := rank vs (fun x => -k x) f
  let used := fun x y => decide (f y = f x + w (x,y) ∨ g y = g x + w (x,y))
  let W := rankedWeight vs.length F H used
  have arc (x y : V) (e : G x y) :
      (1 ≤ W (x,y) ∧ W (x,y) ≤ (vs.length:ℤ)) ∧
      F y ≤ F x + W (x,y) ∧ H y ≤ H x + W (x,y) ∧
      (f y = f x + w (x,y) ↔ F y = F x + W (x,y)) ∧
      (g y = g x + w (x,y) ↔ H y = H x + W (x,y)) := by
    have fx := rankLimits vs k f x (allV x)
    have fy := rankLimits vs k f y (allV y)
    have gx := rankLimits vs (fun x => -k x) f x (allV x)
    have gy := rankLimits vs (fun x => -k x) f y (allV y)
    have rule := rankedArc vs.length (F x) (F y) (H x) (H y) (used x y) fx fy gx gy
    have d := pos x y e
    have l := af x y e
    have j := ag x y e
    by_cases a : f y = f x + w (x,y)
    · by_cases b : g y = g x + w (x,y)
      · have eq : k x = k y := by unfold k; linarith
        have up : F x < F y := rankStrict vs k f x y (allV x) (.inr ⟨eq,by linarith⟩)
        have diff : F y - F x = H y - H x := equalGap vs k f x y eq
        have h := rule (fun _ => .inr (.inr ⟨by omega,diff⟩))
        have u : used x y = true := by simp [used,a]
        change (1 ≤ W (x,y) ∧ W (x,y) ≤ _) ∧ _
        exact ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.1,
          iff_of_true a (h.2.2.2.2.1.mpr ⟨u,up⟩),
          iff_of_true b (h.2.2.2.2.2.mpr ⟨u,by omega⟩)⟩
      · have lt : k x < k y := by unfold k; linarith [lt_of_le_of_ne j b]
        have up : F x < F y := rankStrict vs k f x y (allV x) (.inl lt)
        have down : H y < H x := rankStrict vs _ f y x (allV y) (.inl (neg_lt_neg lt))
        have h := rule (fun _ => .inl ⟨by omega,by omega⟩)
        have u : used x y = true := by simp [used,a]
        exact ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.1,
          iff_of_true a (h.2.2.2.2.1.mpr ⟨u,up⟩),
          iff_of_false b (fun he => (not_lt.mpr down.le) (h.2.2.2.2.2.mp he).2)⟩
    · by_cases b : g y = g x + w (x,y)
      · have lt : k y < k x := by unfold k; linarith [lt_of_le_of_ne l a]
        have down : F y < F x := rankStrict vs k f y x (allV y) (.inl lt)
        have up : H x < H y := rankStrict vs _ f x y (allV x) (.inl (neg_lt_neg lt))
        have h := rule (fun _ => .inr (.inl ⟨by omega,by omega⟩))
        have u : used x y = true := by simp [used,b]
        exact ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.1,
          iff_of_false a (fun he => (not_lt.mpr down.le) (h.2.2.2.2.1.mp he).2),
          iff_of_true b (h.2.2.2.2.2.mpr ⟨u,up⟩)⟩
      · have u : used x y ≠ true := by simp [used,a,b]
        have h := rule (fun he => (u he).elim)
        exact ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2.1,
          iff_of_false a (fun he => u (h.2.2.2.2.1.mp he).1),
          iff_of_false b (fun he => u (h.2.2.2.2.2.mp he).1)⟩
  refine ⟨W,fun x y e => (arc x y e).1,?_,?_⟩
  · intro t p
    by_cases h : Walk G s t p
    · exact profile af (d' := F) (fun x y e => (arc x y e).2.1) (sf t p h)
        (fun x y e => (arc x y e).2.2.2.1)
    · simp [Optimal,h]
  · intro t p
    by_cases h : Walk G r t p
    · exact profile ag (d' := H) (fun x y e => (arc x y e).2.2.1) (sg t p h)
        (fun x y e => (arc x y e).2.2.2.2)
    · simp [Optimal,h]
end BitScale
namespace BitScale
open KleinSwap
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G : V → V → Prop} {w : Edge V → R} {s t : V} {p : Route V}

def vertices (t : V) (p : Route V) := p.map Prod.fst ++ [t]

theorem suffix (pos : ∀ x y, G x y → 0 < w (x,y))
    (a : V) (h : Walk G s t p) (mem : a ∈ vertices t p) :
    ∃ q, Walk G a t q ∧ cost w q ≤ cost w p ∧ (vertices t q).Sublist (vertices t p) := by
  induction h with
  | nil =>
    simp [vertices] at mem
    subst a
    exact ⟨[],.nil _,le_rfl,.refl _⟩
  | @step x y t p e tail ih =>
    change a ∈ x :: vertices t p at mem
    rcases List.mem_cons.mp mem with eq|mem
    · subst a
      exact ⟨_,.step e tail,le_rfl,.refl _⟩
    · obtain ⟨q,r,b,c⟩ := ih mem
      exact ⟨q,r,by
        have ht : cost w ((x,y)::p) = w (x,y) + cost w p := by simp [cost]
        rw [ht]; linarith [pos x y e],c.cons _⟩

theorem simplifyWalk (pos : ∀ x y, G x y → 0 < w (x,y))
    (h : Walk G s t p) :
    ∃ q, Walk G s t q ∧ (vertices t q).Nodup ∧
      cost w q ≤ cost w p ∧ (cost w q = cost w p → q = p) := by
  classical
  induction h with
  | nil => exact ⟨[],.nil _,by simp [vertices],le_rfl,fun _ => rfl⟩
  | @step x y t p e tail ih =>
    obtain ⟨q,r,nd,b,eq⟩ := ih
    have ht : cost w ((x,y)::p) = w (x,y) + cost w p := by simp [cost]
    by_cases mem : x ∈ vertices t q
    · obtain ⟨l,walk,le,sub⟩ := suffix pos x r mem
      have lt : cost w l < cost w ((x,y)::p) := by linarith [pos x y e]
      exact ⟨l,walk,nd.sublist sub,lt.le,fun he => (lt.ne he).elim⟩
    · have ht' : cost w ((x,y)::q) = w (x,y) + cost w q := by simp [cost]
      refine ⟨_,.step e r,List.nodup_cons.mpr ⟨mem,nd⟩,by linarith,?_⟩
      intro c
      rw [eq (by linarith)]

def candidates (vs : List V) : ℕ → List (Route V)
  | 0 => [[]]
  | n+1 => [] :: vs.flatMap (fun x => vs.flatMap (fun y =>
    (candidates vs n).map (fun p => (x,y)::p)))

theorem covers (vs : List V) (allV : ∀ x, x ∈ vs) (p : Route V) (n : ℕ)
    (h : p.length ≤ n) : p ∈ candidates vs n := by
  induction n generalizing p with
  | zero => simp at h; simp [h,candidates]
  | succ n ih =>
    cases p with
    | nil => simp [candidates]
    | cons e p =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e.1,allV _,List.mem_flatMap.mpr
        ⟨e.2,allV _,List.mem_map.mpr ⟨p,ih p (by simpa using h),rfl⟩⟩⟩)

omit [CommRing R] [IsStrictOrderedRing R] in
theorem listBest {α : Type} (l : List α) (P : α → Prop) (f : α → R)
    (h : ∃ x ∈ l, P x) : ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → f x ≤ f y := by
  classical
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases g : ∃ x ∈ l, P x
    · obtain ⟨x,hx,px,best⟩ := ih g
      by_cases useA : P a ∧ f a ≤ f x
      · refine ⟨a,by simp,useA.1,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_rfl
        · exact useA.2.trans (best y hy py)
      · refine ⟨x,by simp [hx],px,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_of_not_ge (fun le => useA ⟨py,le⟩)
        · exact best y hy py
    · obtain ⟨x,hx,px⟩ := h
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨x,by simp,px,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_rfl
        · exact (g ⟨y,hy,py⟩).elim
      · exact (g ⟨x,hx,px⟩).elim

theorem existsOptimal (vs : List V) (allV : ∀ x, x ∈ vs)
    (pos : ∀ x y, G x y → 0 < w (x,y)) (h : Walk G s t p) :
    ∃ q, Optimal G w s t q := by
  have cover (r : Route V) (nd : (vertices t r).Nodup) :
      r ∈ candidates vs vs.length := by
    have b := nd.length_le_of_subset (l₂ := vs) (fun _ _ => allV _)
    simp [vertices] at b
    exact covers vs allV r _ (by omega)
  obtain ⟨r,hr,nd,_⟩ := simplifyWalk pos h
  obtain ⟨q,_,walk,best⟩ := listBest (candidates vs vs.length) (Walk G s t) (cost w)
    ⟨r,cover r nd,hr⟩
  refine ⟨q,walk,?_⟩
  intro l wl
  obtain ⟨u,wu,nu,le,_⟩ := simplifyWalk pos wl
  exact (best u (cover u nu) wu).trans le
end BitScale
namespace BitScale
open KleinSwap
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G : V → V → Prop} {w : Edge V → R}

theorem distancePotential (vs : List V) (allV : ∀ x, x ∈ vs)
    (pos : ∀ x y, G x y → 0 < w (x,y)) (s : V) :
    ∃ f, Admissible G w f ∧
      ∀ t p, Walk G s t p → ∃ q, Walk G s t q ∧ Tight w f q := by
  classical
  let reach := fun t => ∃ p, Walk G s t p
  have ex (t : V) : ∃ p, reach t → Optimal G w s t p := by
    by_cases h : reach t
    · obtain ⟨q,hq⟩ := h
      obtain ⟨r,hr⟩ := existsOptimal vs allV pos hq
      exact ⟨r,fun _ => hr⟩
    · exact ⟨[],fun r => (h r).elim⟩
  choose P best using ex
  have rs : reach s := ⟨[],.nil _⟩
  obtain ⟨z,_,rz,bz⟩ := listBest vs reach (fun v => -cost w (P v)) ⟨s,allV s,rs⟩
  let f := fun t => if reach t then cost w (P t) else cost w (P z)
  have le (v : V) : f v ≤ cost w (P z) := by
    unfold f
    split
    · rename_i h; exact neg_le_neg_iff.mp (bz v (allV v) h)
    · exact le_rfl
  have adm : Admissible G w f := by
    intro u v e
    by_cases h : reach u
    · have path := (best u h).1.join (Walk.step e (Walk.nil v))
      have rv : reach v := ⟨_,path⟩
      have b := (best v rv).2 _ path
      rw [cost_join] at b
      simp only [f,h,rv,↓reduceIte]
      simpa [cost] using b
    · have nu : f u = cost w (P z) := by simp [f,h]
      linarith only [nu,le v,pos u v e]
  refine ⟨f,?_⟩
  refine ⟨adm,?_⟩
  intro t p path
  have rt : reach t := ⟨p,path⟩
  have fs : f s ≤ 0 := by
    simpa [f,rs,cost] using (best s rs).2 [] (.nil s)
  have ft : f t = cost w (P t) := by simp [f,rt]
  have walk := (best t rt).1
  refine ⟨_,walk,(telescope adm walk).2.mp ?_⟩
  linarith only [fs,ft,(telescope adm walk).1]

theorem twoRootBound (vs : List V) (allV : ∀ x, x ∈ vs) (s r : V)
    (pos : ∀ x y, G x y → 0 < w (x,y)) :
    ∃ W : Edge V → ℤ,
      (∀ x y, G x y → 1 ≤ W (x,y) ∧ W (x,y) ≤ (vs.length:ℤ)) ∧
      (∀ t p, Optimal G w s t p ↔ Optimal G W s t p) ∧
      (∀ t p, Optimal G w r t p ↔ Optimal G W r t p) := by
  obtain ⟨f,af,sf⟩ := distancePotential vs allV pos s
  obtain ⟨g,ag,sg⟩ := distancePotential vs allV pos r
  exact twoRoots vs allV G w f g s r pos af ag sf sg
end BitScale

namespace BitScale
open KleinSwap

def chain : ℕ → Route ℕ
| 0 => []
| n+1 => chain n ++ [(n,n+1)]

def shortcut (n x y : ℕ) := (x < n ∧ y = x+1) ∨ (x = 0 ∧ y = n)
def price (n : ℕ) (e : Edge ℕ) : ℤ :=
  if e = (0,n) then (n:ℤ)+1 else 1

theorem chainWalk (n i : ℕ) (hi : i ≤ n) : Walk (shortcut n) 0 i (chain i) := by
  induction i with
  | zero => exact .nil 0
  | succ i ih =>
    exact (ih (by omega)).join (.step (.inl ⟨hi,rfl⟩) (.nil _))

theorem chainLength (n : ℕ) : (chain n).length = n := by
  induction n with
  | zero => rfl
  | succ i ih => simp [chain,ih]

theorem chainCost (n i : ℕ) (hn : 2 ≤ n) : cost (price n) (chain i) = (i:ℤ) := by
  induction i with
  | zero => simp [chain,cost]
  | succ i ih =>
    have ne : (i,i+1) ≠ (0,n) := by intro h; simp at h; omega
    rw [chain,cost_join,ih]
    simp [cost,price,ne]

theorem chainClass (n : ℕ) (hn : 2 ≤ n) {x y : ℕ} {p : Route ℕ}
    (h : Walk (shortcut n) x y p) :
    (chain x ++ p = chain y) ∨ (x = 0 ∧ y = n ∧ p = [(0,n)]) := by
  induction h with
  | nil => simp
  | @step x u y p e tail ih =>
    rcases e with ⟨lt,rfl⟩|⟨rfl,rfl⟩
    · rcases ih with eq|⟨bad,_⟩
      · left; simpa [chain] using eq
      · omega
    · cases tail with
      | nil => exact .inr ⟨rfl,rfl,rfl⟩
      | step e _ => unfold shortcut at e; omega

theorem chainUnique (n : ℕ) (hn : 2 ≤ n) :
    (∀ x y, shortcut n x y → 0 < price n (x,y)) ∧
      Unique (shortcut n) (price n) 0 n (chain n) := by
  refine ⟨fun x y _ => ?_,chainWalk n n le_rfl,?_⟩
  · unfold price; split <;> omega
  · intro q h ne
    rcases chainClass n hn h with eq|⟨_,_,eq⟩
    · exact (ne (by simpa [chain] using eq.symm)).elim
    · rw [eq,chainCost n n hn]
      simp [price,cost]

theorem chainMinimum (n i : ℕ) (hi : i ≤ n) (w : Edge ℕ → ℤ)
    (pos : ∀ x y, shortcut n x y → 0 < w (x,y)) :
    (i:ℤ) ≤ cost w (chain i) := by
  induction i with
  | zero => simp [chain,cost]
  | succ i ih =>
    rw [chain,cost_join]
    have e := pos i (i+1) (.inl ⟨hi,rfl⟩)
    have h := ih (by omega)
    simp [cost] at h ⊢
    omega

theorem chainLower (n : ℕ) (hn : 2 ≤ n) (w : Edge ℕ → ℤ)
    (pos : ∀ x y, shortcut n x y → 0 < w (x,y)) :
    (Optimal (shortcut n) w 0 n (chain n) → (n:ℤ) ≤ w (0,n)) ∧
    (Unique (shortcut n) w 0 n (chain n) → (n:ℤ) + 1 ≤ w (0,n)) := by
  have alt : Walk (shortcut n) 0 n [(0,n)] := .step (.inr ⟨rfl,rfl⟩) (.nil n)
  have ne : chain n ≠ [(0,n)] := by
    intro eq
    have h := chainLength n
    rw [eq] at h
    simp at h
    omega
  have c := chainMinimum n n le_rfl w pos
  have a : cost w [(0,n)] = w (0,n) := by simp [cost]
  constructor
  · intro h; have z := h.2 _ alt; omega
  · intro h; have z := h.2 _ alt ne; omega
end BitScale

namespace KleinSwap
open BitScale
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G : V → V → Prop} {w : Edge V → R} {s t : V} {p : Route V}
def UniqueSimple (G : V → V → Prop) (w : Edge V → R) (s t : V) (p : Route V) :=
  Walk G s t p ∧ (vertices t p).Nodup ∧
    ∀ q, Walk G s t q → (vertices t q).Nodup → p ≠ q → cost w p < cost w q

theorem simpleEquiv (pos : ∀ x y, G x y → 0 < w (x,y)) :
    UniqueSimple G w s t p ↔ Unique G w s t p := by
  constructor
  · rintro ⟨hp,_,best⟩
    refine ⟨hp,?_⟩
    intro q hq ne
    obtain ⟨r,hr,nd,le,eq⟩ := simplifyWalk pos hq
    by_cases same : p = r
    · subst r; exact lt_of_le_of_ne le (fun h => ne (eq h))
    · exact lt_of_lt_of_le (best _ hr nd same) le
  · rintro ⟨hp,best⟩
    obtain ⟨r,hr,nd,le,_⟩ := simplifyWalk pos hp
    have eq : p = r := by
      by_contra ne
      exact (not_lt.mpr le) (best _ hr ne)
    exact ⟨hp,eq.symm ▸ nd,fun q hq _ ne => best q hq ne⟩

theorem Walk.split {p q : Route V} (h : Walk G s t (p ++ q)) :
    ∃ u, Walk G s u p ∧ Walk G u t q := by
  induction p generalizing s with
  | nil => exact ⟨s,.nil _,h⟩
  | cons e p ih =>
    cases h with
    | step edge tail =>
      obtain ⟨u,a,b⟩ := ih tail
      exact ⟨u,.step edge a,b⟩

theorem uniqueSegment {a b c : Route V} {u v : V}
    (ha : Walk G s u a) (hb : Walk G u v b) (hc : Walk G v t c)
    (uniq : Unique G w s t (a ++ b ++ c)) : Unique G w u v b := by
  refine ⟨hb,?_⟩
  intro q hq ne
  have other := (ha.join hq).join hc
  have diff : a ++ b ++ c ≠ a ++ q ++ c :=
    fun e => ne (List.append_cancel_left (List.append_cancel_right e))
  have h := uniq.2 _ other diff
  simp only [cost_join] at h
  linarith

theorem sameSegment {a b c d e f : Route V} {u v s' t' : V}
    (ha : Walk G s u a) (hb : Walk G u v b) (hc : Walk G v t c)
    (hd : Walk G s' u d) (he : Walk G u v e) (hf : Walk G v t' f)
    (one : Unique G w s t (a ++ b ++ c))
    (two : Unique G w s' t' (d ++ e ++ f)) : b = e := by
  by_contra ne
  exact (lt_asymm ((uniqueSegment ha hb hc one).2 e he ne))
    ((uniqueSegment hd he hf two).2 b hb (Ne.symm ne))


theorem departure {a b c : Route V} {u v x y : V}
    (h : Walk G s t (a ++ (u,x)::(b ++ (v,y)::c))) :
    Walk G s u a ∧ Walk G u v ((u,x)::b) ∧ Walk G v t ((v,y)::c) := by
  obtain ⟨z,first,middle⟩ := h.split
  cases middle with
  | step e rest =>
    obtain ⟨r,pre,last⟩ := rest.split
    cases last with
    | step g post => exact ⟨first,.step e pre,.step g post⟩

theorem orderedConsistency {q : Route V} {s' t' : V}
    (one : Unique G w s t p) (two : Unique G w s' t' q) : SameOrder p q := by
  intro u v x y l m r l' m' r' ep x' y' eq
  subst p q
  obtain ⟨a,b,c⟩ := departure one.1
  obtain ⟨d,e,f⟩ := departure two.1
  have same := sameSegment a b c d e f
    (by simpa only [List.append_assoc,List.cons_append] using one)
    (by simpa only [List.append_assoc,List.cons_append] using two)
  exact (Prod.mk.inj (List.cons.inj same).1).2

end KleinSwap

namespace BitScale
open KleinSwap
def shortFin (n : ℕ) (x y : Fin (n+1)) := shortcut n x.val y.val
def forget {n : ℕ} (e : Edge (Fin (n+1))) : Edge ℕ := (e.1.val,e.2.val)
def liftV (n i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩
def liftE (n : ℕ) (e : Edge ℕ) : Edge (Fin (n+1)) := (liftV n e.1,liftV n e.2)

theorem liftWalk {n s t : ℕ} {p : Route ℕ} (h : Walk (shortcut n) s t p) :
    Walk (shortFin n) (liftV n s) (liftV n t) (p.map (liftE n)) ∧
    (p.map (liftE n)).map forget = p := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | @step x y t p e _ ih =>
    have hx : x ≤ n := by unfold shortcut at e; omega
    have hy : y ≤ n := by unfold shortcut at e; omega
    have a : shortFin n (liftV n x) (liftV n y) := by
      simpa [shortFin,liftV,min_eq_left hx,min_eq_left hy] using e
    exact ⟨.step a ih.1,by simp [forget,liftE,liftV,min_eq_left hx,min_eq_left hy] at *; exact ih.2⟩

theorem dropWalk {n : ℕ} {s t : Fin (n+1)} {p : Route (Fin (n+1))}
    (h : Walk (shortFin n) s t p) :
    Walk (shortcut n) s.val t.val (p.map forget) ∧
    (p.map forget).map (liftE n) = p := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | @step x y t p e _ ih =>
    have eq (i : Fin (n+1)) : liftV n i.val = i := by
      apply Fin.ext
      exact min_eq_left (by omega)
    refine ⟨.step e ih.1,?_⟩
    simp only [List.map_cons,forget,liftE,eq,ih.2]

theorem finiteSharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (s t : Fin (n+1)) (p : Route (Fin (n+1))) (w : Edge (Fin (n+1)) → ℤ),
      shortFin n s t ∧ (∀ x y, shortFin n x y → 0 < w (x,y)) ∧
      Unique (shortFin n) w s t p ∧
      ∀ W : Edge (Fin (n+1)) → ℤ, (∀ x y, shortFin n x y → 0 < W (x,y)) →
        (Optimal (shortFin n) W s t p → (n:ℤ) ≤ W (s,t)) ∧
        (Unique (shortFin n) W s t p → (n:ℤ)+1 ≤ W (s,t)) := by
  let s := liftV n 0
  let t := liftV n n
  let p := (chain n).map (liftE n)
  let w := price n ∘ forget (n:=n)
  have sp : shortFin n s t := .inr ⟨by simp [s,liftV],by simp [t,liftV]⟩
  obtain ⟨walk,back⟩ := liftWalk (chainWalk n n le_rfl)
  have alt : Walk (shortFin n) s t [(s,t)] := .step sp (.nil t)
  have len : p.length = n := by simp [p,chainLength]
  have neq : p ≠ [(s,t)] := by intro e; rw [e] at len; simp at len; omega
  refine ⟨s,t,p,w,sp,fun x y e => (chainUnique n hn).1 _ _ e,⟨walk,?_⟩,?_⟩
  · intro q hq ne
    obtain ⟨drop,eq⟩ := dropWalk hq
    have dh : Walk (shortcut n) 0 n (q.map forget) := by simpa [s,t,liftV] using drop
    have hne : chain n ≠ q.map forget := by
      intro e; apply ne; unfold p; rw [e,eq]
    have win := (chainUnique n hn).2.2 _ dh hne
    have conv (l : Route (Fin (n+1))) : cost w l = cost (price n) (l.map forget) := by
      simp [cost,w]
    rw [conv,conv]
    unfold p
    rw [back]; exact win
  · intro W pos
    have b := chainMinimum n n le_rfl (W ∘ liftE n) (by
      intro x y h
      apply pos
      have hx : x ≤ n := by unfold shortcut at h; omega
      have hy : y ≤ n := by unfold shortcut at h; omega
      simpa [shortFin,liftE,liftV,min_eq_left hx,min_eq_left hy] using h)
    have low : (n:ℤ) ≤ cost W p := by simpa [p,cost] using b
    have direct : cost W [(s,t)] = W (s,t) := by simp [cost]
    constructor
    · intro h; have u := h.2 _ alt; omega
    · intro h; have u := h.2 _ alt neq; omega
end BitScale
namespace BitScale
open KleinSwap
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
def Meets (strict : Bool) (G : V → V → Prop) (w : Edge V → R)
    (s t : V) (p : Route V) :=
  if strict then Unique G w s t p else Optimal G w s t p

omit [IsStrictOrderedRing R] in
theorem uniqueByOpt {G : V → V → Prop} {w : Edge V → R}
    {s t : V} {p : Route V} :
    Unique G w s t p ↔ Optimal G w s t p ∧ ∀ q, Optimal G w s t q → p = q := by
  constructor
  · rintro ⟨h,b⟩
    constructor
    · refine ⟨h,?_⟩
      intro q wq
      by_cases e : p = q
      · rw [e]
      · exact (b _ wq e).le
    · intro q hq
      by_contra ne
      exact (not_lt.mpr (hq.2 _ h)) (b _ hq.1 ne)
  · rintro ⟨hp,only⟩
    refine ⟨hp.1,?_⟩
    intro q hq ne
    apply lt_of_not_ge
    intro le
    exact ne (only q ⟨hq,fun r hr => le.trans (hp.2 r hr)⟩)

def Fits (G : V → V → Prop) (W : Edge V → ℤ) (bits : ℕ) :=
  ∀ x y, G x y → 1 ≤ W (x,y) ∧ W (x,y) < (2:ℤ)^bits

theorem smallRootUpper {n : ℕ} (G : Fin n → Fin n → Prop)
    (w : Edge (Fin n) → R) (a b : Fin n)
    (pos : ∀ x y, G x y → 0 < w (x,y)) :
    ∃ W, Fits G W (n.log2+1) ∧
      ∀ s, s = a ∨ s = b → ∀ strict t p,
      Meets strict G w s t p ↔ Meets strict G W s t p := by
  obtain ⟨W,bound,A,B⟩ := twoRootBound (List.finRange n) List.mem_finRange a b pos
  refine ⟨W,?_,?_⟩
  · intro x y e
    have upper := bound x y e
    rw [List.length_finRange] at upper
    have h : (n:ℤ) < (2:ℤ)^(n.log2+1) := by
      exact_mod_cast (Nat.lt_log2_self (n:=n))
    exact ⟨upper.1,lt_of_le_of_lt upper.2 h⟩
  · intro s hs strict t p
    have keep : ∀ t p, Optimal G w s t p ↔ Optimal G W s t p := by
      rcases hs with rfl|rfl
      · exact A
      · exact B
    cases strict <;> simp only [Meets, Bool.false_eq_true,↓reduceIte,uniqueByOpt,keep]

theorem smallRootLower (n : ℕ) (hn : 2 ≤ n) :
    ∃ (s t : Fin (n+1)) (p : Route (Fin (n+1))) (w : Edge (Fin (n+1)) → ℤ),
      (∀ x y, shortFin n x y → 0 < w (x,y)) ∧ Unique (shortFin n) w s t p ∧
      ∀ bits W, Fits (shortFin n) W bits → ∀ strict, Meets strict (shortFin n) W s t p →
      (if strict then n+1 else n).log2+1 ≤ bits := by
  obtain ⟨s,t,p,w,edge,pos,win,lower⟩ := finiteSharp n hn
  refine ⟨s,t,p,w,pos,win,?_⟩
  intro bits W fits strict meet
  have bound := lower W (fun x y e => by have h := fits x y e; omega)
  have hi := (fits s t edge).2
  have lo : ((if strict then n+1 else n : ℕ):ℤ) < (2:ℤ)^bits := by
    cases strict
    · exact lt_of_le_of_lt (bound.1 meet) hi
    · simpa using lt_of_le_of_lt (bound.2 meet) hi
  have lt : (if strict then n+1 else n : ℕ) < 2^bits := by exact_mod_cast lo
  exact (Nat.log2_lt (by split <;> omega)).mpr lt
end BitScale

namespace KleinSwap
variable {α β : Type}
def total (l : List α) (f : α → ℤ) := (l.map f).sum
theorem totalAdd (l : List α) (f g : α → ℤ) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem totalMul (l : List α) (f : α → ℤ) (c : ℤ) :
    total l (fun x => c * f x) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons,mul_add] at *
    rw [ih]

theorem totalMono (l : List α) (f g : α → ℤ) (h : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem totalConst (l : List α) (c : ℤ) : total l (fun _ => c) = (l.length:ℤ)*c := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [ih]; linarith

theorem interchange (l : List α) (r : List β) (f : α → β → ℤ) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil =>
    change 0 = total r (fun _ => 0)
    simp [totalConst]
  | cons a l ih =>
    change total r (f a) + total l (fun x => total r (f x)) =
      total r (fun y => f a y + total l (fun x => f x y))
    rw [totalAdd,ih]

def bit (b : Bool) : ℤ := if b then 1 else 0
def degree (r : List β) (E : α → β → Bool) (x : α) :=
  total r (fun y => bit (E x y))
def common (l : List α) (E : α → β → Bool) (y z : β) :=
  total l (fun x => bit (E x y)*bit (E x z))

theorem degreeSquare (r : List β) (E : α → β → Bool) (x : α) :
    degree r E x * degree r E x =
      total r (fun y => total r (fun z => bit (E x y)*bit (E x z))) := by
  simp only [totalMul]
  unfold degree
  have e : ∀ y, bit (E x y) * total r (fun z => bit (E x z)) =
      total r (fun z => bit (E x z)) * bit (E x y) := fun _ => mul_comm _ _
  simp only [e,totalMul]

theorem pairIdentity (l : List α) (r : List β) (E : α → β → Bool) :
    sums (l.map (degree r E)) = total r (fun y => total r (common l E y)) := by
  simp only [sums,List.map_map,Function.comp_def]
  change total l (fun x => degree r E x * degree r E x) = _
  simp only [degreeSquare]
  rw [interchange l r (fun x y => total r (fun z => bit (E x y)*bit (E x z)))]
  have swap (y : β) : total l (fun x => total r (fun z => bit (E x y)*bit (E x z))) =
      total r (common l E y) := interchange l r (fun x z => bit (E x y)*bit (E x z))
  simp only [swap]

theorem diag (r : List β) (y : β) (nd : r.Nodup) (hy : y ∈ r) (c : ℤ)
    [DecidableEq β] : total r (fun z => if y = z then c else 0) = c := by
  have outside (l : List β) (h : y ∉ l) : total l (fun z => if y = z then c else 0) = 0 := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      simp only [List.mem_cons,not_or] at h
      simp only [total,List.map_cons,List.sum_cons,ite_eq_right h.1,zero_add]
      exact ih h.2
  induction r with
  | nil => simp at hy
  | cons z r ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hy with e|e
    · subst z
      change (if y = y then c else 0) + total r _ = c
      rw [outside r a]; simp
    · have ne : y ≠ z := by intro eq; subst z; contradiction
      change (if y = z then c else 0) + total r _ = c
      rw [ite_eq_right ne,zero_add,ih b e]
end KleinSwap


namespace KleinSwap
variable {α β : Type}
theorem totalCong (l : List α) (f g : α → ℤ) (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := le_antisymm (totalMono l f g (fun x hx => (h x hx).le))
      (totalMono l g f (fun x hx => (h x hx).ge))

theorem incidence (l : List α) (r : List β) (E : α → β → Bool)
    (nd : r.Nodup) (k : ℤ)
    (cap : ∀ y ∈ r, ∀ z ∈ r, y ≠ z → common l E y z ≤ k) :
    pairs (l.map (degree r E)) ≤ (r.length:ℤ)*((r.length:ℤ)-1)*k := by
  classical
  have row (y : β) (hy : y ∈ r) : total r (common l E y) ≤
      (r.length:ℤ)*k + (common l E y y - k) := by
    have h := totalMono r (common l E y)
      (fun z => k + (if y = z then common l E y y - k else 0)) (by
        intro z hz
        by_cases e : y = z
        · subst z; simp
        · simp [e,cap y hy z hz e])
    rw [totalAdd,totalConst,diag r y nd hy] at h
    exact h
  have t := totalMono r (fun y => total r (common l E y))
    (fun y => (r.length:ℤ)*k + -k + common l E y y)
    (fun y hy => by linarith only [row y hy])
  rw [totalAdd,totalConst,←pairIdentity] at t
  have eq : total r (fun y => common l E y y) = (l.map (degree r E)).sum := by
    have e : ∀ b, bit b * bit b = bit b := by intro b; cases b <;> simp [bit]
    unfold common
    simp only [e]
    exact interchange r l (fun y x => bit (E x y))
  rw [eq] at t
  have id (xs : List ℤ) : sums xs = pairs xs + xs.sum := by
    induction xs with
    | nil => simp [sums,pairs]
    | cons a xs ih =>
      simp only [sums,pairs,List.map_cons,List.sum_cons] at *
      linarith
  linarith only [t,id (l.map (degree r E))]

theorem directedBranching (l : List α) (r : List β) (E : α → β → Bool)
    (nd : r.Nodup) (cap : ∀ y ∈ r, ∀ z ∈ r, y ≠ z → common l E y z ≤ 2) :
    (max (total l (degree r E) - (l.length:ℤ)) 0)^2 ≤
      (l.length:ℤ) * ((r.length:ℤ)*((r.length:ℤ)-1)*2) := by
  have h := branching _ _ (incidence l r E nd 2 cap)
  simpa only [List.length_map,total] using h

theorem segmentBranching (l : List α) (r : List β) (E : α → β → Bool)
    (nd : l.Nodup)
    (cap : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → common r (fun v a => E a v) x y ≤ 1) :
    (max (total l (degree r E) - (r.length:ℤ)) 0)^2 ≤
      (r.length:ℤ) * ((l.length:ℤ)*((l.length:ℤ)-1)) := by
  have h := branching _ _ (incidence r l (fun v a => E a v) nd 1 cap)
  unfold degree at *
  rw [interchange l r (fun x y => bit (E x y))]
  simpa only [List.length_map,total,mul_one] using h
end KleinSwap

namespace KleinSwap
variable {α V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem orderOfMem {p : Route V} {x y a b : V}
    (ne : x ≠ y) (hx : (x,a) ∈ p) (hy : (y,b) ∈ p) :
    Before p x a y b ∨ Before p y b x a := by
  induction p with
  | nil => simp at hx
  | cons e p ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · rcases List.mem_cons.mp hy with eq|j
      · exact (ne (Prod.mk.inj eq).1.symm).elim
      · obtain ⟨m,r,eq⟩ := List.append_of_mem j
        exact .inl ⟨[],m,r,by simp [eq]⟩
    · rcases List.mem_cons.mp hy with rfl|j
      · obtain ⟨m,r,eq⟩ := List.append_of_mem h
        exact .inr ⟨[],m,r,by simp [eq]⟩
      · rcases ih h j with ⟨l,m,r,eq⟩ | ⟨l,m,r,eq⟩
        · exact .inl ⟨e::l,m,r,by simp [eq]⟩
        · exact .inr ⟨e::l,m,r,by simp [eq]⟩

theorem atMostOne (l : List α) (nd : l.Nodup) (f : α → Bool)
    (h : ∀ x ∈ l, ∀ y ∈ l, f x → f y → x = y) : total l (fun x => bit (f x)) ≤ 1 := by
  induction l with
  | nil => change (0:ℤ) ≤ 1; omega
  | cons x l ih =>
    obtain ⟨out,sub⟩ := List.nodup_cons.mp nd
    change bit (f x) + total l (fun a => bit (f a)) ≤ 1
    cases eq : f x with
    | false =>
      simp only [bit, Bool.false_eq_true,↓reduceIte,zero_add]
      exact ih sub (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))
    | true =>
      have e : total l (fun a => bit (f a)) = total l (fun _ => 0) := by
        apply totalCong
        intro a ha
        have no : f a ≠ true := by
          intro yes
          have k := h x (by simp) a (by simp [ha]) eq yes
          exact out (k.symm ▸ ha)
        simp [bit,no]
      rw [e,totalConst]; simp [bit]

structure Claims (G : V → V → Prop) (w : Edge V → R) (l : List α) where
  src : α → V
  dst : α → V
  path : α → Route V
  unique : ∀ i ∈ l, Unique G w (src i) (dst i) (path i)
  owns : α → V → Bool
  nextV : α → V → V
  occurs : ∀ i ∈ l, ∀ x, owns i x → (x,nextV i x) ∈ path i
  separate : ∀ i ∈ l, ∀ j ∈ l, ∀ x, owns i x → owns j x → nextV i x = nextV j x → i = j

theorem commonCap {G : V → V → Prop} {w : Edge V → R} {l : List α}
    (nd : l.Nodup) (P : Claims G w l) (x y : V) (ne : x ≠ y) :
    common l P.owns x y ≤ 2 := by
  classical
  let F := fun i => Before (P.path i) x (P.nextV i x) y (P.nextV i y)
  let Q := fun i => Before (P.path i) y (P.nextV i y) x (P.nextV i x)
  let hit := fun i => P.owns i x && P.owns i y
  have each (a b : V) (T : α → Prop) [DecidablePred T]
      (cond : ∀ i, T i → Before (P.path i) a (P.nextV i a) b (P.nextV i b))
      (mem : ∀ i, hit i → P.owns i a) :
      total l (fun i => bit (hit i && decide (T i))) ≤ 1 := by
    apply atMostOne _ nd
    intro i hi j hj xi xj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at xi xj
    obtain ⟨u,v,r,ep⟩ := cond i xi.2
    obtain ⟨u',v',r',eq⟩ := cond j xj.2
    apply P.separate i hi j hj a (mem i xi.1) (mem j xj.1)
    exact orderedConsistency (P.unique i hi) (P.unique j hj) a b _ _ u v r u' v' r' ep _ _ eq
  have f := each x y F (fun _ h => h) (fun i h => (Bool.and_eq_true _ _ |>.mp h).1)
  have q := each y x Q (fun _ h => h) (fun i h => (Bool.and_eq_true _ _ |>.mp h).2)
  have b := add_le_add f q
  rw [← totalAdd] at b
  apply le_trans _ b
  apply totalMono
  intro i hi
  by_cases hx : P.owns i x = true
  · by_cases hy : P.owns i y = true
    · have h : F i ∨ Q i := orderOfMem ne (P.occurs i hi x hx) (P.occurs i hi y hy)
      by_cases a : F i <;> by_cases c : Q i <;> simp [bit,hit,hx,hy,a,c] at h ⊢
    · simp [bit,hit,hy]
  · simp [bit,hit,hx]

theorem directedBound {G : V → V → Prop} {w : Edge V → R} {l : List α}
    (r : List V) (nd : l.Nodup) (nv : r.Nodup) (P : Claims G w l) :
    (max (total l (degree r P.owns) - (l.length:ℤ)) 0)^2 ≤
      (l.length:ℤ) * ((r.length:ℤ)*((r.length:ℤ)-1)*2) :=
  directedBranching l r P.owns nv (fun x _ y _ => commonCap nd P x y)
end KleinSwap
#print axioms KleinSwap.Walk.join
#print axioms KleinSwap.cost_join
#print axioms KleinSwap.exchange
#print axioms BitScale.gap
#print axioms BitScale.double
#print axioms BitScale.pass
#print axioms BitScale.rectangle
#print axioms BitScale.tie
#print axioms BitScale.weakDouble
#print axioms BitScale.weakPass
#print axioms BitScale.weakRectangle
#print axioms BitScale.cross
#print axioms BitScale.realized
#print axioms BitScale.cellValid
#print axioms BitScale.columnValid
#print axioms BitScale.rowValid
#print axioms BitScale.chainExists
#print axioms BitScale.sizeChoice
#print axioms BitScale.forceTest
#print axioms BitScale.forceTie
#print axioms BitScale.shortPrefix
#print axioms BitScale.cycle
#print axioms KleinSwap.forcedReverse
#print axioms KleinSwap.noTriple
#print axioms KleinSwap.cauchyList
#print axioms KleinSwap.excess_bounds
#print axioms KleinSwap.branching
#print axioms KleinSwap.directedMoment
#print axioms KleinSwap.density
#print axioms KleinSwap.varianceControl
#print axioms KleinSwap.pickThree
#print axioms KleinSwap.pickTwo
#print axioms KleinSwap.badSmall
#print axioms KleinSwap.embedding
#print axioms KleinSwap.denseExpansion
#print axioms KleinSwap.countLe
#print axioms KleinSwap.massLe
#print axioms KleinSwap.massExpansion
#print axioms BitScale.telescope
#print axioms BitScale.optimal_iff
#print axioms BitScale.profile
#print axioms BitScale.rankedArc
#print axioms BitScale.rankLimits
#print axioms BitScale.rankStrict
#print axioms BitScale.equalGap
#print axioms BitScale.twoRoots
#print axioms BitScale.suffix
#print axioms BitScale.simplifyWalk
#print axioms BitScale.covers
#print axioms BitScale.listBest
#print axioms BitScale.existsOptimal
#print axioms BitScale.distancePotential
#print axioms BitScale.twoRootBound
#print axioms BitScale.chainWalk
#print axioms BitScale.chainLength
#print axioms BitScale.chainCost
#print axioms BitScale.chainClass
#print axioms BitScale.chainUnique
#print axioms BitScale.chainMinimum
#print axioms BitScale.chainLower
#print axioms KleinSwap.simpleEquiv
#print axioms KleinSwap.Walk.split
#print axioms KleinSwap.uniqueSegment
#print axioms KleinSwap.sameSegment
#print axioms KleinSwap.departure
#print axioms KleinSwap.orderedConsistency
#print axioms BitScale.liftWalk
#print axioms BitScale.dropWalk
#print axioms BitScale.finiteSharp
#print axioms BitScale.uniqueByOpt
#print axioms BitScale.smallRootUpper
#print axioms BitScale.smallRootLower
#print axioms KleinSwap.totalAdd
#print axioms KleinSwap.totalMul
#print axioms KleinSwap.totalMono
#print axioms KleinSwap.totalConst
#print axioms KleinSwap.interchange
#print axioms KleinSwap.degreeSquare
#print axioms KleinSwap.pairIdentity
#print axioms KleinSwap.diag
#print axioms KleinSwap.totalCong
#print axioms KleinSwap.incidence
#print axioms KleinSwap.directedBranching
#print axioms KleinSwap.segmentBranching
#print axioms KleinSwap.orderOfMem
#print axioms KleinSwap.atMostOne
#print axioms KleinSwap.commonCap
#print axioms KleinSwap.directedBound
