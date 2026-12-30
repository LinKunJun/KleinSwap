import EntropyLargeFiber
import EntropyTypical
namespace KleinSwap.Entropy
open Real Finset
variable {V : Type} [Fintype V] [LinearOrder V]
def goodShape (ε : ℝ) (P : Interior V) :=
  ∃ H : Finset V, let E := directMask P
    (∀ i ∈ H, (1-2*ε)*(Fintype.card V:ℝ) ≤ incoming (arcVal E) i ∧
      (1-2*ε)*(Fintype.card V:ℝ) ≤ outgoing (arcVal E) i) ∧
    (1/2-4*ε)*E.card ≤ (Fintype.card V:ℝ)*H.card ∧
    (Fintype.card V:ℝ)*H.card ≤ (1/2+2*ε)*E.card ∧
    ((outsideEdges E H).card:ℝ) ≤ 9*ε*E.card ∧
    ((away H P).card:ℝ) ≤ 200*ε*pairsN V + 2

theorem fiberShape (A : Finset (Interior V)) (E F : Finset (V × V))
    (r : Bool) (ok : ∀ P ∈ A, Proper P ∧ directMask P = E ∧ smallMask P = F)
    (diag : ∀ P ∈ A, ∀ i, P (i,i) = [])
    (rev : r = true → ∀ P ∈ A, ReverseOK P)
    (ha : A.Nonempty) (nk : E.card < pairsN V)
    (np : 0 < (Fintype.card V:ℝ)) (bp : 1 ≤ log (Fintype.card V))
    (ε u : ℝ) (pe : 0 < ε) (es : ε ≤ 1/2)
    (big : (pairsN V:ℝ)*(main (Fintype.card V)-u) ≤ (factor r:ℝ)*log A.card)
    (sparse : (E.card:ℝ) ≤ ε^6*(Fintype.card V:ℝ)^2)
    (ks : (E.card:ℝ)*log (Fintype.card V) ≤ 2*pairsN V)
    (kl : (pairsN V:ℝ)/2 ≤ (E.card:ℝ)*log (Fintype.card V))
    (fs : (F.card:ℝ)*log (Fintype.card V) ≤ ε^2*pairsN V/16)
    (us : u+maskError (log (Fintype.card V)) ≤ ε^2/4) :
    ∃ P ∈ A, goodShape ε P := by
  classical
  let n := (Fintype.card V:ℝ)
  let s := (pairsN V:ℝ)
  have sp : 0 < s := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt nk)
  have p : 0 < log n := by unfold n;linarith
  have pay := fun H => payLoss A E F H r ok diag rev ha nk np bp (by
    linarith only [ks,show (0:ℝ) ≤ pairsN V by positivity]) u big
  have err := mul_le_mul_of_nonneg_left us sp.le
  have rich : (1/2-ε^2)*n*E.card ≤ turns (arcVal E) := by
    have z := pay univ 0 (fun _ _ => by simp)
    have eq : outsideEdges E univ = ∅ := by ext;simp [outsideEdges]
    rw [eq,card_empty,Nat.cast_zero] at z
    have low : (1-2*ε^2)*E.card ≤ 2*turns (arcVal E)/n := by
      apply le_of_mul_le_mul_left _ p
      unfold n s at *
      linarith only [show 0 ≤ ε^2*(pairsN V:ℝ) by positivity,z,err,fs,mul_le_mul_of_nonneg_left kl (sq_nonneg ε)]
    have q := (le_div_iff₀ np).mp low
    unfold n;linarith only [q]
  obtain ⟨H,l,a,b,c⟩ := richMask E ε pe es np sparse rich
  obtain ⟨P,hP,least⟩ := exists_min_image A (fun P => (away H P).card) ha
  refine ⟨P,hP,H,?_⟩
  dsimp only
  rw [(ok P hP).2.1]
  refine ⟨l,a,b,c,?_⟩
  let m := (away H P).card/2
  have z := pay H m (fun Q hQ => (show 2*m ≤ (away H P).card by unfold m;omega).trans (least _ hQ))
  have d (i j) : 0 ≤ arcVal E i j ∧ arcVal E i j ≤ 1 := by unfold arcVal;split <;> norm_num
  have t := turnsLimit (arcVal E) d ε pe es np (by rw [totalMask];exact sparse)
  rw [totalMask] at t
  have q : 2*turns (arcVal E)/n ≤ (1+2*ε)*E.card :=
    (div_le_iff₀ np).mpr (by linarith only [t])
  have lg : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at h;linarith
  have round : ((away H P).card:ℝ) ≤ 2*m+2 := by
    exact_mod_cast (show (away H P).card ≤ 2*m+2 by unfold m;omega)
  have sm := mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith) sp.le
  have q1 := mul_le_mul_of_nonneg_left q p.le
  have q2 := mul_le_mul_of_nonneg_left c p.le
  have t1 := mul_le_mul_of_nonneg_left ks pe.le
  have t2 := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) m)
  unfold n s at *
  linarith only [z,err,fs,round,sm,q1,q2,t1,t2,show 0 ≤ ε*pairsN V by positivity]
#print axioms fiberShape
end KleinSwap.Entropy
