import KleinWindows
namespace KleinSwap
open BitScale Finset Real
variable {κ α : Type} {G : κ → κ → Prop} {w : Edge κ → ℝ}
def revPath (p : Route κ) := p.reverse.map Prod.swap
theorem revRev (p : Route κ) : revPath (revPath p) = p := by
  simp [revPath,List.map_reverse,List.map_map,Function.comp_def]
theorem walkRev (sym : ∀ x y, G x y → G y x) {a b p} (h : Walk G a b p) :
    Walk G b a (revPath p) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih =>
    simp only [revPath,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact ih.join (.step (sym _ _ e) (.nil _))
theorem costRev (sw : ∀ x y, w (x,y) = w (y,x)) (p : Route κ) :
    cost w (revPath p) = cost w p := by
  have eq : w ∘ Prod.swap = w := by funext ⟨x,y⟩; exact sw y x
  simp [cost,revPath,List.map_map,eq,List.map_reverse]
theorem uniqueRev (sym : ∀ x y, G x y → G y x) (sw : ∀ x y, w (x,y) = w (y,x))
    {a b p} (h : Unique G w a b p) : Unique G w b a (revPath p) := by
  refine ⟨walkRev sym h.1,?_⟩
  intro q hq ne
  have t := h.2 _ (walkRev sym hq) (by intro e; apply ne; rw [e,revRev])
  rw [costRev sw] at t ⊢; exact t

theorem reversedEdge (sym : ∀ x y, G x y → G y x) (sw : ∀ x y, w (x,y) = w (y,x))
    {a b c d x y u v r s p q} (hp : Unique G w a b p) (hq : Unique G w c d q)
    (one : Before p x u y v) (two : Before q y r x s) : (u,x) ∈ q := by
  obtain ⟨l,m,n,ep⟩ := one
  obtain ⟨l',m',n',eq⟩ := two
  subst p q
  obtain ⟨aa,bb,cc⟩ := departure hp.1
  obtain ⟨dd,ee,ff⟩ := departure hq.1
  have g := uniqueRev sym sw (uniqueSegment aa bb cc
    (by simpa only [List.append_assoc,List.cons_append] using hp))
  have h := uniqueSegment dd ee ff (by simpa only [List.append_assoc,List.cons_append] using hq)
  have e := (uniqueByOpt.mp g).2 _ (uniqueByOpt.mp h).1
  have mem : (u,x) ∈ (y,r)::m' := by rw [←e]; simp [revPath]
  simp only [List.mem_cons] at mem
  simp only [List.mem_append,List.mem_cons]
  tauto

variable [Fintype κ] [DecidableEq κ] [LinearOrder α]
theorem firstClaims (all : Finset α) (s t : α → κ) (p : α → Route κ)
    (pos : ∀ x y, G x y → 0 < w (x,y)) (uniq : ∀ i ∈ all, Unique G w (s i) (t i) (p i)) :
    ∃ P : Claims G w all.toList, P.path = p ∧
      (∀ i ∈ all, ∀ j ∈ all, ∀ x, P.owns i x → (P.nextV i x,x) ∈ p j → i ≤ j) ∧
      ((routeUnion all p).card:ℝ) ≤ 2*∑ i ∈ all, ((tails P.owns i).card:ℝ) := by
  classical
  let E := fun i x => ∃ y, (x,y) ∈ p i ∧
    ∀ j ∈ all, (x,y) ∈ p j ∨ (y,x) ∈ p j → i ≤ j
  have choice (i x) : ∃ y, E i x → (x,y) ∈ p i ∧
      ∀ j ∈ all, (x,y) ∈ p j ∨ (y,x) ∈ p j → i ≤ j := by
    by_cases h : E i x
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨x,fun e => (h e).elim⟩
  choose N good using choice
  let P : Claims G w all.toList := {
    src := s, dst := t, path := p, unique := fun i hi => uniq i (mem_toList.mp hi)
    nextV := N
    owns := fun i x => decide (E i x)
    occurs := fun i _ x h => (good i x (of_decide_eq_true h)).1
    separate := by
      intro i hi j hj x a b e
      have f := good i x (of_decide_eq_true a)
      have g := good j x (of_decide_eq_true b)
      apply le_antisymm
      · exact f.2 j (mem_toList.mp hj) (.inl (by rw [e]; exact g.1))
      · exact g.2 i (mem_toList.mp hi) (.inl (by rw [←e]; exact f.1)) }
  refine ⟨P,rfl,fun i _ j hj x h m => (good i x (of_decide_eq_true h)).2 j hj (.inr m),?_⟩
  let pairs : Finset (Sigma fun _ : α => κ) := all.sigma (tails P.owns)
  let U := pairs.image fun z => (z.2,N z.1 z.2)
  have take (i : α) (hi : i ∈ all) (x y : κ) (mem : (x,y) ∈ p i)
      (best : ∀ j ∈ all, (x,y) ∈ p j ∨ (y,x) ∈ p j → i ≤ j) : (x,y) ∈ U := by
    have claim : E i x := ⟨y,mem,best⟩
    have nd := ((simpleEquiv pos).mpr (uniq i hi)).2.1.of_append_left
    have eq := List.inj_on_of_nodup_map nd (good i x claim).1 mem rfl
    exact mem_image.mpr ⟨⟨i,x⟩,mem_sigma.mpr ⟨hi,mem_filter.mpr
      ⟨mem_univ _,decide_eq_true claim⟩⟩,eq⟩
  have cover : routeUnion all p ⊆ U ∪ U.image Prod.swap := by
    rintro ⟨x,y⟩ e
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp e
    let S := all.filter fun j => (x,y) ∈ p j ∨ (y,x) ∈ p j
    have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,.inl (List.mem_toFinset.mp mem)⟩⟩
    let k := S.min' ne
    obtain ⟨hk,case⟩ := mem_filter.mp (S.min'_mem ne)
    have best (j) (hj : j ∈ all) (h : (x,y) ∈ p j ∨ (y,x) ∈ p j) : k ≤ j :=
      S.min'_le j (mem_filter.mpr ⟨hj,h⟩)
    rcases case with left|right
    · exact mem_union.mpr (.inl (take k hk x y left best))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨(y,x),
        take k hk y x right (fun j hj h => best j hj h.symm),rfl⟩))
  have h : (routeUnion all p).card ≤ 2*pairs.card := by
    have a : U.card ≤ pairs.card := card_image_le
    have b : (U.image Prod.swap).card ≤ U.card := card_image_le
    have c := (card_le_card cover).trans (card_union_le _ _)
    omega
  unfold pairs at h
  rw [card_sigma] at h
  exact_mod_cast h
end KleinSwap
namespace KleinSwap
open BitScale Finset Real
variable {κ α : Type} [Fintype κ] [DecidableEq κ] [LinearOrder α]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ}

theorem undirectedUnion (all : Finset α) (s t : α → κ) (p : α → Route κ)
    (sym : ∀ x y, G x y → G y x) (sw : ∀ x y, w (x,y) = w (y,x))
    (pos : ∀ x y, G x y → 0 < w (x,y))
    (uniq : ∀ i ∈ all, Unique G w (s i) (t i) (p i))
    (np : 1 ≤ (Fintype.card κ : ℝ)) (cap : (all.card:ℝ) ≤ (Fintype.card κ:ℝ)^2) :
    ((routeUnion all p).card:ℝ) ≤ 2*segmentTarget (Fintype.card κ) all.card := by
  obtain ⟨P,eq,first,size⟩ := firstClaims all s t p pos uniq
  have pair (i) (hi : i ∈ all) (j) (hj : j ∈ all) (ne : i ≠ j) :
      (tails P.owns i ∩ tails P.owns j).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have xi := (mem_filter.mp (mem_inter.mp hx).1).2
    have xj := (mem_filter.mp (mem_inter.mp hx).2).2
    have yi := (mem_filter.mp (mem_inter.mp hy).1).2
    have yj := (mem_filter.mp (mem_inter.mp hy).2).2
    by_contra xy
    have one := mem_toList.mpr hi
    have two := mem_toList.mpr hj
    have dx := mt (P.separate i one j two x xi xj) ne
    have dy := mt (P.separate i one j two y yi yj) ne
    have a := P.unique i one
    have b := P.unique j two
    have cons := orderedConsistency a b
    have aj := orderOfMem xy (P.occurs j two _ xj) (P.occurs j two _ yj)
    rw [←eq] at first
    rcases orderOfMem xy (P.occurs i one _ xi) (P.occurs i one _ yi) with f|g
    · have r := forcedReverse cons dx f aj
      exact ne (le_antisymm (first i hi j hj x xi (reversedEdge sym sw a b f r))
        (first j hj i hi y yj (reversedEdge sym sw b a r f)))
    · have r := forcedReverse cons dy g aj.symm
      exact ne (le_antisymm (first i hi j hj y yi (reversedEdge sym sw a b g r))
        (first j hj i hi x xj (reversedEdge sym sw b a r g)))
  have pn : 0 < (Fintype.card κ : ℝ) := by linarith
  have ratio := div_mul_cancel₀ (all.card:ℝ) (sqrt_pos_of_pos pn).ne'
  apply size.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have positive : 0 ≤ globalConstant := by unfold globalConstant; positivity
  unfold segmentTarget
  rw [mul_min_of_nonneg _ _ positive]
  apply le_min (secondBranch all P cap)
  apply allScale _ _ _ _ np (by positivity) cap ratio
  · exact incBound P.owns all pair
  · intro huge
    exact segmentLogarithmic P all (fun _ => mem_toList.mpr) pos _ pn ratio huge pair
#print axioms undirectedUnion
end KleinSwap

namespace KleinSwap
open BitScale Finset Real
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {G : κ → κ → Prop} {w : Edge κ → ℝ}

def both (p : Route κ) := p.toFinset ∪ p.toFinset.image Prod.swap

theorem noOpposite (pos : ∀ x y, G x y → 0 < w (x,y)) {s t : κ} {p q : Route κ}
    (hp : Optimal G w s t p) (hq : Optimal G w s t q) {e : Edge κ} (m : e ∈ p) :
    e.swap ∉ q := by
  obtain ⟨d,adm,att⟩ := distancePotential (Finset.univ.toList) (by simp) pos s
  have a := ((optimal_iff adm (att _ _ hp.1)).mp hp).2 e m
  intro k
  have b := ((optimal_iff adm (att _ _ hq.1)).mp hq).2 e.swap k
  obtain ⟨x,y⟩ := e
  have u := pos x y (walked hp.1 m)
  have v := pos y x (walked hq.1 k)
  simp only [Prod.swap_prod_mk] at a b k
  linarith

theorem bothCost (pos : ∀ x y, G x y → 0 < w (x,y)) {s t : κ} {p : Route κ}
    (hp : Optimal G w s t p) (nd : (p.map Prod.fst).Nodup) (f : Edge κ → ℝ) :
    ∑ e ∈ both p, f e = cost (fun e => f e + f e.swap) p := by
  have dis : Disjoint p.toFinset (p.toFinset.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro e he h'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h'
    exact noOpposite pos hp hp (List.mem_toFinset.mp hu) (List.mem_toFinset.mp he)
  unfold both
  rw [sum_union dis,Finset.sum_image (by
    intro a _ b _ e
    simpa using congrArg Prod.swap e),←sum_add_distrib]
  exact List.sum_toFinset _ (List.Nodup.of_map _ nd)

theorem orientSame (pos : ∀ x y, G x y → 0 < w (x,y)) {s t : κ} {p q : Route κ}
    (hp : Optimal G w s t p) (hq : Optimal G w s t q) (e : Edge κ)
    (eq : both p = both q) (he : e ∈ p) : e ∈ q := by
  have g : e ∈ both q := eq ▸ (show e ∈ both p from mem_union.mpr (.inl (List.mem_toFinset.mpr he)))
  rcases mem_union.mp g with a|b
  · exact List.mem_toFinset.mp a
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp b
    exact (noOpposite pos hq hp (List.mem_toFinset.mp hu) he).elim
theorem symmetricTies (sym : ∀ x y, w (x,y) = w (y,x)) (pos : ∀ x y, G x y → 0 < w (x,y)) :
    ∃ W : Edge κ → ℝ, (∀ x y, W (x,y) = W (y,x)) ∧ (∀ x y, G x y → 0 < W (x,y)) ∧
      ∀ s t p, Optimal G W s t p → Optimal G w s t p ∧ Unique G W s t p := by
  classical
  let vs := (Finset.univ : Finset κ).toList
  have allv (x : κ) : x ∈ vs := by simp [vs]
  let S := (candidates vs vs.length).toFinset
  have cover (t : κ) (p : Route κ) (hp : (vertices t p).Nodup) : p ∈ S := by
    have h := hp.length_le_of_subset (l₂:=vs) (fun _ _ => allv _)
    simp [vertices] at h
    exact List.mem_toFinset.mpr (covers vs allv p _ (by omega))
  obtain ⟨g,gp,sep⟩ := separatedSums (Finset.univ : Finset (Edge κ))
  let f := fun e : Edge κ => g e + g e.swap
  have fp (e) : 0 < f e := add_pos (gp _) (gp _)
  obtain ⟨r,rp,keep⟩ := perturb S w f
  let W := fun e => w e + r*f e
  have pos' (x y : κ) (e : G x y) : 0 < W (x,y) := add_pos (pos _ _ e) (mul_pos rp (fp _))
  have nd {s t : κ} {p : Route κ} (o : Optimal G W s t p) : (vertices t p).Nodup := by
    obtain ⟨q,hq,n,le,eq⟩ := simplifyWalk pos' o.1
    rw [← eq (le_antisymm le (o.2 _ hq))]
    exact n
  have old {s t : κ} {p : Route κ} (o : Optimal G W s t p) : Optimal G w s t p := by
    refine ⟨o.1,?_⟩
    intro q hq
    obtain ⟨u,hu,n,le,_⟩ := simplifyWalk pos hq
    apply le_trans _ le
    by_contra! h
    exact (not_lt.mpr (o.2 _ hu)) (keep _ (cover t _ n) _ (cover t _ (nd o)) h)
  have add (p : Route κ) : cost W p = cost w p + r*cost f p := by
    induction p with
    | nil => simp [cost]
    | cons a p ih =>
      simp only [cost,List.map_cons,List.sum_cons,W] at *
      linarith
  have sy (x y : κ) : W (x,y) = W (y,x) := by
    unfold W f
    rw [sym x y]
    simp [add_comm]
  refine ⟨W,sy,pos',fun s t p h => ⟨old h,uniqueByOpt.mpr ⟨h,?_⟩⟩⟩
  intro q hq
  have eq := le_antisymm (h.2 q hq.1) (hq.2 p h.1)
  have ec := le_antisymm ((old h).2 q hq.1) ((old hq).2 p h.1)
  rw [add,add,ec] at eq
  have ef := mul_left_cancel₀ rp.ne' (add_left_cancel eq)
  have a := (nd h).of_append_left
  have b := (nd hq).of_append_left
  have sets := sep (both p) (subset_univ _) (both q) (subset_univ _) (by
    rw [bothCost pos' h a g,bothCost pos' hq b g]; exact ef)
  exact pathsEq h.1 hq.1 a b (fun e =>
    ⟨orientSame pos' h hq e sets,orientSame pos' hq h e sets.symm⟩)
#print axioms symmetricTies
end KleinSwap

namespace KleinSwap
open BitScale Finset Real
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {G H : κ → κ → Prop} {w : Edge κ → ℝ}

def UndirectedMinimal (G H : κ → κ → Prop) (w : Edge κ → ℝ)
    (requests : Finset (κ × κ)) :=
  Preserves G H w requests ∧
  ∀ J, Preserves G J w requests → (∀ x y, J x y → J y x) →
    (∀ x y, J x y → H x y) → ∀ x y, H x y → J x y

/-- Count both orientations, with requests given one orientation each. -/
theorem theoremOneUndirected (requests : Finset (κ × κ))
    (pos : ∀ x y, G x y → 0 < w (x,y)) (sw : ∀ x y, w (x,y) = w (y,x))
    (sym : ∀ x y, H x y → H y x) (nonempty : 1 ≤ Fintype.card κ)
    (small : UndirectedMinimal G H w requests) :
    ((arcs H).card:ℝ) ≤ 4*segmentTarget (Fintype.card κ) requests.card := by
  classical
  let ord := Fintype.equivFin (κ × κ)
  letI : LinearOrder (κ × κ) := LinearOrder.lift' ord ord.injective
  have pos' := fun x y e => pos x y (small.1.1 x y e)
  obtain ⟨W,sy,wp,keep⟩ := symmetricTies sw pos'
  have ex (i : κ × κ) : ∃ q, i ∈ requests → Optimal H W i.1 i.2 q := by
    by_cases hi : i ∈ requests
    · obtain ⟨p,hp,_⟩ := small.1.2 i hi
      obtain ⟨q,hq⟩ := existsOptimal (Finset.univ.toList) (by simp) wp hp
      exact ⟨q,fun _ => hq⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  choose p best using ex
  have opt (i : κ × κ) (hi : i ∈ requests) := (keep _ _ _ (best i hi)).1
  let U := routeUnion requests p
  let J := fun x y => (x,y) ∈ U ∨ (y,x) ∈ U
  have base (x y) (e : (x,y) ∈ U) : H x y := by
    obtain ⟨i,hi,m⟩ := Finset.mem_biUnion.mp e
    exact walked (opt i hi).1 (List.mem_toFinset.mp m)
  have sub : ∀ x y, J x y → H x y := fun x y h =>
    h.elim (base x y) (fun m => sym y x (base y x m))
  have pres : Preserves G J w requests := by
    refine ⟨fun x y e => small.1.1 x y (sub x y e),?_⟩
    intro i hi
    obtain ⟨r,hr,old⟩ := small.1.2 i hi
    have a := opt i hi
    refine ⟨p i,walkMono a.1 ?_,walkMono a.1 ?_,?_⟩
    · intro x y m
      exact .inl (Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr m⟩)
    · exact fun x y m => small.1.1 x y (walked a.1 m)
    · exact fun q hq => (a.2 r hr).trans (old.2 q hq)
  have cover : arcs H ⊆ U ∪ U.image Prod.swap := by
    rintro ⟨x,y⟩ e
    have a := small.2 J pres (fun _ _ g => g.symm) sub x y (mem_filter.mp e).2
    rcases a with a|a
    · exact mem_union.mpr (.inl a)
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨(y,x),a,rfl⟩))
  have count : (arcs H).card ≤ 2 * U.card := by
    have e := (card_le_card cover).trans (card_union_le _ _)
    have f : (U.image Prod.swap).card ≤ U.card := card_image_le
    omega
  have cap : requests.card ≤ Fintype.card κ ^ 2 := by
    simpa [pow_two] using Finset.card_le_univ requests
  have b := undirectedUnion requests Prod.fst Prod.snd p sym sy wp
    (fun i hi => (keep _ _ _ (best i hi)).2)
    (by exact_mod_cast nonempty) (by exact_mod_cast cap)
  have a : ((arcs H).card:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast count
  unfold U at a
  linarith only [a,b]
#print axioms theoremOneUndirected
end KleinSwap
