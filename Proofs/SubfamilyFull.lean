import Affine
import Subfamily
namespace KleinSwap.Subfamily
open Finset
variable {q k : ℕ} [NeZero q]
theorem injectivePt (q k : ℕ) [NeZero q] : Grid (Affine.pt (q:=q) k) k := by
  intro i j hi hj a b h
  have e := Prod.mk.inj h
  exact ⟨by simpa [min_eq_left hi,min_eq_left hj] using congrArg Fin.val e.1,e.2⟩

theorem routeEq (k : ℕ) (x : Line q) :
    route (Affine.pt k) k x = Affine.affine k x.1 x.2 := by
  have aux (m i : ℕ) : (List.range' i m).map (arc (Affine.pt k) x) =
      Affine.trip k m i (val x i) (fun _ => x.2) := by
    induction m generalizing i with
    | zero => simp [Affine.trip]
    | succ m ih =>
      have g : val x (i+1) = val x i + x.2 := by simp [val, add_mul,add_assoc]
      rw [List.range'_succ,List.map_cons,Affine.trip,ih]
      simp only [arc,node,g]
  rw [route,List.range_eq_range',aux]
  simp [Affine.affine,val]

def Good (k : ℕ) (und : Bool) (L : Finset (Line q)) :=
  ∃ w : Edge (Affine.V q k) → ℝ, (∀ x y, Affine.graph und x y → 0 < w (x,y)) ∧
    (und = true → ∀ x y, w (x,y) = w (y,x)) ∧
    ∀ x ∈ L, Unique (Affine.graph und) w (Affine.pt k 0 x.1)
      (Affine.pt k k (x.1 + k*x.2)) (Affine.affine k x.1 x.2)

theorem theoremEight (und : Bool) (prime : q.Prime) (hk : 3 ≤ k) (kq : k < q) :
    (∀ L : Finset (Line q), Good k und L →
      (L.card:ℝ) ≤ 100*q/(((k/3:ℕ):ℝ)/q)^3) ∧
    ∃ L : Finset (Line q), Good k und L ∧ L.card = q := by
  constructor
  · rintro L ⟨w,_,_,uniq⟩
    apply theoremEightUpper _ (G:=Affine.graph und) (w:=w) prime hk kq (injectivePt q k) L
    intro x hx
    rw [routeEq]
    simpa [node,val] using uniq x hx
  · have step (i : ℕ) (hi : i < k) (a : ZMod q) :
        Affine.graph und (Affine.pt k i a) (Affine.pt k (i+1) a) := by
      left
      simp [Affine.pt,min_eq_left hi.le,min_eq_left (show i+1 ≤ k by omega)]
    obtain ⟨L,w,card,pos,sy,uniq⟩ := theoremEightLower _ (injectivePt q k) step
    refine ⟨L,⟨w,fun _ _ _ => pos _,fun _ => sy,?_⟩,card⟩
    intro x hx
    have a := uniq x hx
    rw [routeEq] at a
    simpa [node,val] using a

theorem proportional (und : Bool) (prime : q.Prime) (hk : 3 ≤ k) (kq : k < q)
    {δ : ℝ} (dp : 0 < δ) (dense : δ*q ≤ k) :
    (∀ L : Finset (Line q), Good k und L →
      (L.card:ℝ) ≤ (12500/δ^3)*q) ∧
    ∃ L : Finset (Line q), Good k und L ∧ L.card = q := by
  obtain ⟨upper,lower⟩ := theoremEight und prime hk kq
  refine ⟨fun L h => (upper L h).trans ?_,lower⟩
  have qp : (0:ℝ) < q := by exact_mod_cast prime.pos
  have kr : (k:ℝ) ≤ 5*((k/3:ℕ):ℝ) := by exact_mod_cast (show k ≤ 5*(k/3) by omega)
  have floor : δ/5 ≤ ((k/3:ℕ):ℝ)/q := (le_div_iff₀ qp).mpr (by linarith)
  have le := div_le_div_of_nonneg_left (by positivity : 0 ≤ 100*(q:ℝ))
    (by positivity : 0 < (δ/5)^3)
    (pow_le_pow_left₀ (by positivity : 0 ≤ δ/5) floor 3)
  apply le.trans
  apply le_of_eq
  field_simp
  <;> ring

#print axioms theoremEight
#print axioms proportional
end KleinSwap.Subfamily
