import GridChoice
namespace KleinSwap.Grid
open BitScale Finset
variable {L r : ℕ}
structure Pads (L r : ℕ) where
  left : Fin r → Socket L
  right : Fin r → Socket L
  linj : Function.Injective (fun i => (left i).v)
  rinj : Function.Injective (fun i => (right i).v)
  sep : ∀ i j, apart (left i) (right j)

namespace Pads
variable (D : Pads L r)

theorem dis (i j : Fin r) : (D.left i).v ≠ (D.right j).v := fun e => D.sep i j (congrArg Prod.fst e)

def Code (T U : Table L) (f : Fin r → Fin r → Bool) :=
  (∀ i j, U (D.left i).v (D.right j).v = splice T (D.left i) (D.right j) (f i j)) ∧
  (∀ i j, U (D.right j).v (D.left i).v = splice T (D.right j) (D.left i) (f i j)) ∧
  ∀ x y, (¬∃ i j, x = (D.left i).v ∧ y = (D.right j).v) →
    (¬∃ i j, y = (D.left i).v ∧ x = (D.right j).v) → U x y = T x y

theorem makeCode (T : Table L) (f : Fin r → Fin r → Bool) : ∃ U, D.Code T U f := by
  classical
  let A := fun x y => ∃ i j, x = (D.left i).v ∧ y = (D.right j).v
  let pair (x y) (h : A x y) := (h.choose,h.choose_spec.choose)
  have read (i j) (h : A (D.left i).v (D.right j).v) :
      pair _ _ h = (i,j) :=
    Prod.ext (D.linj h.choose_spec.choose_spec.1.symm) (D.rinj h.choose_spec.choose_spec.2.symm)
  let U := fun x y =>
    if h : A x y then
      let z := pair x y h
      splice T (D.left z.1) (D.right z.2) (f z.1 z.2)
    else if h : A y x then
      let z := pair y x h
      splice T (D.right z.2) (D.left z.1) (f z.1 z.2)
    else T x y
  have yes (i j) : A (D.left i).v (D.right j).v := ⟨i,j,rfl,rfl⟩
  have no (i j) : ¬A (D.right j).v (D.left i).v := fun ⟨k,_,e,_⟩ => D.dis k j e.symm
  exact ⟨U,fun i j => by simp [U,yes i j,read],fun i j => by simp [U,no i j,yes i j,read],
    fun x y a b => by simp only [U,dite_eq_right (show ¬A x y from a),dite_eq_right (show ¬A y x from b)]⟩

include D in
theorem tiedFamily (l : 1 < L) :
    ∃ U : (Fin r → Fin r → Bool) → Table L, Function.Injective U ∧
      ∀ f, Reversible (U f) ∧ Tied (U f) := by
  classical
  let d := fun _ : Vertex L => (0:ℤ)
  have ok : allow d := by intro x;unfold d;have := dim x;omega
  obtain ⟨T,rev,_,con,opt⟩ := baseTable (price d) (pricePos ok) (priceSym d)
  choose U code using D.makeCode T
  have equal (u v : Socket L) (b j : Bool) : delta d u v b ≤ delta d u v j := by simp [delta,d]
  refine ⟨U,?_,fun f => ?_⟩
  · intro f g e
    funext i j
    exact apartEq T (D.left i) (D.right j) _ _ ((code f).1 i j |>.symm.trans
      ((congrArg (fun V : Table L => V (D.left i).v (D.right j).v) e).trans ((code g).1 i j)))
  · obtain ⟨one,two,elsewhere⟩ := code f
    have sym : Reversible (U f) := by
      intro x y
      by_cases h : ∃ i j, x = (D.left i).v ∧ y = (D.right j).v
      · obtain ⟨i,j,rfl,rfl⟩ := h
        rw [one,two,flip rev]
      by_cases g : ∃ i j, y = (D.left i).v ∧ x = (D.right j).v
      · obtain ⟨i,j,rfl,rfl⟩ := g
        rw [two,one,flip rev]
      rw [elsewhere x y h g,elsewhere y x g h,rev x y]
    refine ⟨sym,independence con _ (pricePos ok) (priceSym d) opt terminal (leaf ok l opt) sym ?_⟩
    intro x y
    by_cases h : ∃ i j, x = (D.left i).v ∧ y = (D.right j).v
    · obtain ⟨i,j,rfl,rfl⟩ := h
      rw [one]
      exact .inr ⟨(D.left i).live,(D.right j).live,switchChoice ok l opt con rev (D.sep i j) _ (equal _ _ _)⟩
    by_cases g : ∃ i j, y = (D.left i).v ∧ x = (D.right j).v
    · obtain ⟨i,j,rfl,rfl⟩ := g
      rw [two]
      exact .inr ⟨(D.right j).live,(D.left i).live,switchChoice ok l opt con rev (opp (D.sep i j)) _ (equal _ _ _)⟩
    exact .inl (elsewhere _ _ h g)

end Pads
end KleinSwap.Grid
namespace KleinSwap.Grid.Pads
open BitScale
variable {L r : ℕ} (D : Pads L r)

include D in
theorem tuned (h : (r:ℤ) ≤ n L) (f : Fin r → Fin r) :
    ∃ d : Vertex L → ℤ, allow d ∧ ∀ i j, d (D.left i).v + d (D.right j).v =
        2*((f i).val:ℤ) + 1 - 2*(j.val:ℤ) := by
  classical
  let a := fun x => ∃ i, (D.left i).v = x
  let b := fun x => ∃ i, (D.right i).v = x
  let d : Vertex L → ℤ := fun x =>
    if g : a x then 2*((f g.choose).val:ℤ)
    else if g : b x then 1-2*(g.choose.val:ℤ) else 0
  refine ⟨d,?_,?_⟩
  · intro x
    unfold d
    split
    · rename_i g;have := (f g.choose).isLt;omega
    split
    · rename_i g;have := g.choose.isLt;omega
    · omega
  · intro i j
    have ls : a (D.left i).v := ⟨i,rfl⟩
    have rs : b (D.right j).v := ⟨j,rfl⟩
    have ns : ¬a (D.right j).v := fun ⟨k,e⟩ => D.dis k j e
    have one : ls.choose = i := D.linj ls.choose_spec
    have two : rs.choose = j := D.rinj rs.choose_spec
    simp only [d,dite_eq_left ls,dite_eq_right ns,dite_eq_left rs,one,two]
    omega

include D in
theorem strictFamily (l : 1<L) (h : (r:ℤ) ≤ n L) :
    ∃ U : (Fin r → Fin r) → Table L, Function.Injective U ∧
      ∀ f, Reversible (U f) ∧ SymStrict (U f) := by
  choose d ok eq using D.tuned h
  have mk (f : Fin r → Fin r) := baseTable (price (d f)) (pricePos (ok f)) (priceSym _)
  choose U rU sU cU opt using mk
  have decode (f : Fin r → Fin r) (i j : Fin r) :
      f i < j ↔ (U f (D.left i).v (D.right j).v).head? = some ((D.left i).v,arm (D.left i) false) := by
    obtain ⟨b,e,m⟩ := eitherArm (ok f) l (opt f) (cU f) (rU f) (D.sep i j)
    rw [e]
    cases b
    · have t := m true
      simp only [delta,eq,Bool.false_eq_true,↓reduceIte] at t
      exact iff_of_true (by omega) rfl
    · have t := m false
      simp only [delta,eq,Bool.false_eq_true,↓reduceIte] at t
      exact iff_of_false (by omega) (fun g => armDiff _ (Prod.mk.inj (Option.some.inj g)).2)
  refine ⟨U,?_,fun f => ⟨rU f,sU f⟩⟩
  intro f g same
  funext i
  apply le_antisymm
  · by_contra! bad
    have v := (decode g i (f i)).mp bad
    rw [←same] at v
    exact (lt_irrefl _) ((decode f i (f i)).mpr v)
  · by_contra! bad
    have v := (decode f i (g i)).mp bad
    rw [same] at v
    exact (lt_irrefl _) ((decode g i (g i)).mpr v)

#print axioms tiedFamily
#print axioms strictFamily
end KleinSwap.Grid.Pads

namespace KleinSwap.Grid
open BitScale Finset
variable {L k : ℕ}

def primary (h : 8*k ≤ L) (b : Bool) (i : Fin k × Fin k) : Socket L :=
  let a := i.1.val
  let x := 4*(if b then k+a else a)+1
  let y := i.2.val + 1
  let v : Vertex L := (⟨x,by unfold x a;split <;> omega⟩,⟨y,by unfold y;omega⟩)
  ⟨v,by unfold terminal;dsimp only [v,x,y,a]; split_ifs <;> omega,
    by dsimp only [v,x,a]; split_ifs <;> omega,by dsimp only [v,x,a]; split_ifs <;> omega⟩

theorem primaryInj (h : 8*k ≤ L) (b : Bool) :
    Function.Injective (fun i => (primary h b i).v) := by
  intro i j e
  have x := congrArg (fun u : Vertex L => u.1.val) e
  have y := congrArg (fun u : Vertex L => u.2.val) e
  dsimp only [primary] at x y
  apply Prod.ext <;> apply Fin.ext <;> split_ifs at * <;> omega

def padGrid (h : 8*k ≤ L) : Pads L (k*k) where
  left i := primary h false (finProdFinEquiv.symm i)
  right j := primary h true (finProdFinEquiv.symm j)
  linj := (primaryInj h false).comp finProdFinEquiv.symm.injective
  rinj := (primaryInj h true).comp finProdFinEquiv.symm.injective
  sep := by
    intro i j eq
    have z := congrArg Fin.val eq
    let a : Fin k × Fin k := finProdFinEquiv.symm i
    let b : Fin k × Fin k := finProdFinEquiv.symm j
    change (primary h false a).v.1.val = (primary h true b).v.1.val at z
    simp [primary] at z;omega

def rangeSize (P : Table L → Prop) (lo hi : ℕ) : Prop :=
  (∃ T : Fin lo → Table L, Function.Injective T ∧ ∀ i, P (T i)) ∧
  ∀ {A : Type} [Fintype A] (T : A → Table L), Function.Injective T → (∀ i, P (T i)) →
    Fintype.card A ≤ hi

def Require (undirected : Bool) (T : Table L) := undirected = true → Reversible T

def Cons (undirected : Bool) (T : Table L) := Consistent T ∧ Require undirected T

def Tie (undirected : Bool) (T : Table L) := Cons undirected T ∧
  ∃ w : Edge (Vertex L) → ℝ, (∀ a b, side a b → 0 < w (a,b)) ∧
    (undirected = true → ∀ x y, w (x,y) = w (y,x)) ∧ ∀ s t, Optimal side w s t (T s t)

def StrictSystem (undirected : Bool) (T : Table L) := Cons undirected T ∧
  ∃ w : Edge (Vertex L) → ℝ, (∀ a b, side a b → 0 < w (a,b)) ∧
    (undirected = true → ∀ x y, w (x,y) = w (y,x)) ∧ ∀ s t, Unique side w s t (T s t)

theorem sandwich (u : Bool) (k L : ℕ) (l : 1<L) (s : 8*k ≤ L) :
    rangeSize (L:=L) (Cons u) (2^((k*k)^2)) (4^((L^2)^2)) ∧
    rangeSize (L:=L) (Tie u) (2^((k*k)^2)) (4^((L^2)^2)) ∧
    rangeSize (L:=L) (StrictSystem u) ((k*k)^(k*k)) ((L^4+1)^(4*L^2)) := by
  classical
  let r := k*k
  let D := padGrid s
  let A := Fin r → Fin r → Bool
  let B := Fin r → Fin r
  obtain ⟨U,inj,ok⟩ := D.tiedFamily l
  have h : ((r:ℤ)) ≤ n L := by
    unfold n
    exact_mod_cast (show k*k ≤ L^2 by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨V,inj',ok'⟩ := D.strictFamily l h
  have sizeA : Fintype.card A = 2^(r^2) := by
    simp [A,Fintype.card_fun,←pow_mul,pow_two]
  have sizeB : Fintype.card B = r^r := by simp [B,Fintype.card_fun]
  let a := (Fintype.equivFinOfCardEq sizeA).symm
  let b := (Fintype.equivFinOfCardEq sizeB).symm
  have tie (i) : Tie u (U i) := by
    obtain ⟨rev,c,w,p,sw,win⟩ := ok i
    exact ⟨⟨c,fun _ => rev⟩,w,p,fun _ => sw,win⟩
  have strict (i) : StrictSystem u (V i) := by
    obtain ⟨rev,w,p,sw,win⟩ := ok' i
    exact ⟨⟨strictConsistent ⟨w,p,win⟩,fun _ => rev⟩,w,p,fun _ => sw,win⟩
  refine ⟨⟨⟨U ∘ a,inj.comp a.injective,fun i => (tie _).1⟩,?_⟩,
    ⟨⟨U ∘ a,inj.comp a.injective,fun i => tie _⟩,?_⟩,
    ⟨⟨V ∘ b,inj'.comp b.injective,fun i => strict _⟩,?_⟩⟩
  · intro X inst T g f;exact consistentCount T (fun i => (f i).1) g
  · intro X inst T g f;exact consistentCount T (fun i => (f i).1.1) g
  · intro X inst T g f
    rw [show L^4 = (L^2)^2 by ring,mul_comm 4]
    exact strictCount T (fun i => by obtain ⟨w,p,_,h⟩ := (f i).2; exact ⟨w,p,h⟩) g
#print axioms sandwich
end KleinSwap.Grid
