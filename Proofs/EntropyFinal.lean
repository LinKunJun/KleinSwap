import MaskFar
import EntropyFamily
namespace KleinSwap.Entropy
open BitScale Finset Filter Real Topology
open scoped Classical
variable {V : Type} [Fintype V]

def Accept (rev tie : Bool) (P : Family V) :=
  Consistent P ∧ (rev=true → Reversible P) ∧
  (tie=true → ∃ w : Edge V → ℝ, (∀ e, 0 < w e) ∧
    (rev=true → ∀ x y, w (x,y) = w (y,x)) ∧ ∀ x y, Optimal full w x y (P x y))

noncomputable def validTable (rev tie : Bool) (V : Type) [Fintype V] : Finset (Family V) := by
  let paths := (candidates (univ : Finset V).toList (Fintype.card V)).toFinset
  exact ((univ : Finset (V → V → ↥paths)).image (fun f x y => (f x y).val)).filter (Accept rev tie)

theorem validIff {rev tie : Bool} {P : Family V} :
    P ∈ validTable rev tie V ↔ Accept rev tie P := by
  unfold validTable
  simp only [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have aux (s t : V) : P s t ∈ (candidates (univ : Finset V).toList (Fintype.card V)).toFinset := by
    have b := (h.1.nd s t).length_le_of_subset (l₂:=(univ : Finset V).toList) (fun _ _ => by simp)
    simp [vertices] at b
    exact List.mem_toFinset.mpr (covers _ (by simp) _ _ (by omega))
  exact mem_image.mpr ⟨fun x y => ⟨P x y,aux x y⟩,mem_univ _,rfl⟩

abbrev Labels (n : ℕ) := Fin (n-hubs n) ⊕ Fin (hubs n)
noncomputable def countAll (rev tie : Bool) (n : ℕ) := (validTable rev tie (Labels n)).card

theorem actualLower (rev tie : Bool) (n h : ℕ) (hp : 0 < h) :
    h^(n*(n-1)/factor rev) ≤ (validTable rev tie (Fin n ⊕ Fin h)).card := by
  have get : ∃ A : Finset (Family (Fin n ⊕ Fin h)), A.card = h^(n*(n-1)/factor rev) ∧
      ∀ P ∈ A, (rev=true → Reversible P) ∧ Closed P ∧ ∀ x y, Optimal full hubCost x y (P x y) := by
    cases rev
    · obtain ⟨A,sz,ok⟩ := orderedLower n h hp
      exact ⟨A,by simpa [factor] using sz,fun P m => ⟨by simp,ok P m⟩⟩
    · obtain ⟨A,sz,ok⟩ := unorientedLower n h hp
      exact ⟨A,sz,fun P m => ⟨fun _ => (ok P m).1,(ok P m).2⟩⟩
  obtain ⟨A,sz,ok⟩ := get
  rw [←sz]
  apply card_le_card
  intro P m
  obtain ⟨r,c,b⟩ := ok P m
  have positive (e : Edge (Fin n ⊕ Fin h)) : 0 < hubCost e :=
    zero_lt_one.trans_le (hubPricePos e)
  apply validIff.mpr
  refine ⟨⟨fun s t => (b s t).1,?_,c⟩,r,fun _ => ⟨hubCost,positive,?_,b⟩⟩
  · intro x y
    obtain ⟨q,hq,nd,le,eq⟩ := simplifyWalk (w:=hubCost) (fun _ _ _ => positive _) (b x y).1
    rw [←eq (le_antisymm le ((b x y).2 q hq))]
    exact nd
  · rintro _ (x|x) (y|y) <;> rfl

theorem labelSize : ∀ᶠ n : ℕ in atTop, Fintype.card (Labels n) = n := by
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 1)] with n h
  change 1 ≤ log (n:ℝ) at h
  have b : hubs n ≤ n := by
    unfold hubs
    apply Nat.floor_le_of_le
    exact div_le_self (by positivity) (by linarith)
  simp [Labels,Nat.sub_add_cancel b]

theorem imageBound (rev tie : Bool) (V : Type) [Fintype V] :
    let A := validTable rev tie V
    (A.image inside).card = A.card ∧
    ∀ P ∈ A.image inside, Proper P ∧ (∀ x, P (x,x) = []) ∧ (rev=true → ReverseOK P) := by
  intro A
  refine ⟨card_image_of_injOn (fun x hx y hy e => insideInj (validIff.mp hx).1 (validIff.mp hy).1 e),?_⟩
  intro P m
  obtain ⟨q,mq,rfl⟩ := mem_image.mp m
  obtain ⟨a,b,_⟩ := validIff.mp mq
  exact ⟨actualProper a,diagonal a,fun e => actualReverse a (b e)⟩

theorem orderedAndUnordered (rev tie : Bool) :
    Tendsto (fun n : ℕ => log (countAll rev tie n:ℝ)/(slots n / factor rev) - main n)
      atTop (𝓝 0) := by
  apply entropySqueeze
  · filter_upwards [hubsGrow.eventually (eventually_ge_atTop 1)] with n h
    exact actualLower rev tie _ _ h
  · filter_upwards [labelSize] with n e
    let ord := Fintype.equivFin (Labels n)
    letI : LinearOrder (Labels n) := LinearOrder.lift' ord ord.injective
    obtain ⟨eq,b⟩ := imageBound rev tie (Labels n)
    exact ⟨Labels n,inferInstance,inferInstance,e,_,eq,b⟩
#print axioms orderedAndUnordered
end KleinSwap.Entropy
