import GridCodes
namespace KleinSwap.Grid
open Real

noncomputable def count (L : ℕ) (P : Table L → Prop) : ℕ := Nat.card {T // P T}

theorem cardBounds {L : ℕ} {P : Table L → Prop} {lo hi : ℕ}
    (con : ∀ T, P T → Consistent T) (bounds : rangeSize P lo hi) :
    lo ≤ count L P ∧ count L P ≤ hi := by
  classical
  let A := {T : Table L // P T}
  have inj : Function.Injective (fun x : A => direction x.val) :=
    fun x y h => Subtype.ext (recover (con _ x.property) (con _ y.property) h)
  letI : Fintype A := Fintype.ofInjective _ inj
  change lo ≤ Nat.card A ∧ Nat.card A ≤ hi
  rw [Nat.card_eq_fintype_card]
  obtain ⟨⟨T,g,ok⟩,top⟩ := bounds
  have c := Fintype.card_le_of_injective (fun i => (⟨T i,ok i⟩:A))
    (fun _ _ e => g (congrArg Subtype.val e))
  rw [Fintype.card_fin] at c
  exact ⟨c,top (fun i : A => i.val) Subtype.val_injective (fun i => i.property)⟩

theorem weakLogs (n r x : ℕ) (big : n ≤ 256*r)
    (size : 2^(r^2) ≤ x ∧ x ≤ 4^(n^2)) :
    log 2 / 65536 * (n:ℝ)^2 ≤ log x ∧ log x ≤ log 4 * (n:ℝ)^2 := by
  have lo := log_le_log (by positivity : 0 < (2:ℝ)^(r^2)) (by exact_mod_cast size.1 : (2:ℝ)^(r^2) ≤ x)
  have hi := log_le_log (by exact_mod_cast (Nat.lt_of_lt_of_le (by positivity) size.1) : 0 < (x:ℝ))
    (by exact_mod_cast size.2 : (x:ℝ) ≤ 4^(n^2))
  rw [log_pow,Nat.cast_pow] at lo hi
  have mul := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (show (n:ℝ) ≤ 256*r by exact_mod_cast big) 2)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  constructor <;> linarith only [lo,hi,mul]

theorem strictLogs (n r x : ℕ) (nr : 256 ≤ r) (nn : 2 ≤ n) (big : n ≤ 256*r)
    (size : r^r ≤ x ∧ x ≤ (n^2+1)^(4*n)) :
    ((n:ℝ)*log n)/512 ≤ log x ∧ log x ≤ 12*n*log n := by
  have pk : (256:ℝ) ≤ r := by exact_mod_cast nr
  have pn : (2:ℝ) ≤ n := by exact_mod_cast nn
  have pr : 0 < (r:ℝ) := by linarith
  have nx : 0 < (n:ℝ) := by linarith
  have pos : 0 < (x:ℝ) := by
    exact (pow_pos pr r).trans_le (by exact_mod_cast size.1)
  have lo := log_le_log (pow_pos pr r) (by exact_mod_cast size.1 : (r:ℝ)^r ≤ x)
  have hi := log_le_log pos (by exact_mod_cast size.2 : (x:ℝ) ≤ ((n:ℝ)^2+1)^(4*n))
  rw [log_pow] at lo hi
  have a : (n:ℝ) ≤ 256*r := by exact_mod_cast big
  have b := log_le_log nx (show (n:ℝ) ≤ (r:ℝ)^2 by nlinarith)
  rw [log_pow] at b
  have c := log_le_log (show (0:ℝ) < (n:ℝ)^2+1 by positivity)
    (show (n:ℝ)^2+1 ≤ (n:ℝ)^3 by nlinarith [mul_le_mul_of_nonneg_left pn (sq_nonneg (n:ℝ))])
  rw [log_pow] at c
  push_cast at b c hi
  constructor
  · linarith only [lo,mul_le_mul_of_nonneg_left b nx.le,
      mul_le_mul_of_nonneg_right a (log_nonneg (by linarith : (1:ℝ) ≤ r))]
  · linarith only [hi,mul_le_mul_of_nonneg_left c nx.le]

/-- Explicit version of Theorem 13. The two Booleans distinguish
ordered bidirected from symmetric undirected shortest paths. -/
theorem theorem13 (L : ℕ) (size : 256 ≤ L) (u : Bool) :
    let n : ℝ := (L:ℝ)^2
    (log 2 / 65536 * n^2 ≤ log (count L (Cons u)) ∧
      log (count L (Cons u)) ≤ log 4 * n^2) ∧
    (log 2 / 65536 * n^2 ≤ log (count L (Tie u)) ∧
      log (count L (Tie u)) ≤ log 4 * n^2) ∧
    (n * log n / 512 ≤ log (count L (StrictSystem u)) ∧
      log (count L (StrictSystem u)) ≤ 12*n*log n) := by
  let k := L/8
  have s : 8*k ≤ L := by unfold k;omega
  have m : L ≤ 16*k := by unfold k;omega
  have a : 32 ≤ k := by unfold k;omega
  have big : L^2 ≤ 256*(k*k) := by nlinarith [Nat.pow_le_pow_left m 2]
  have b : 256 ≤ k*k := by nlinarith
  have c : 2 ≤ L^2 := by nlinarith
  obtain ⟨cl,tl,ul⟩ := sandwich u k L (by omega) s
  have lC := weakLogs _ _ _ big (cardBounds (fun _ h => h.1) cl)
  have lT := weakLogs _ _ _ big (cardBounds (fun _ h => h.1.1) tl)
  have e := cardBounds (fun _ h => h.1.1) ul
  rw [show L^4 = (L^2)^2 by ring] at e
  have lU := strictLogs _ _ _ b c big e
  simp only [Nat.cast_pow] at lC lT lU
  exact ⟨lC,lT,lU⟩
#print axioms theorem13
end KleinSwap.Grid
