module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXVIIIPhaseTwo

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
section StarTransfer
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- An edge coloring with exactly one edge of each color at every vertex. -/
def StarTait (G : CubicMultiGraph V E) (c : E → Fin 3) : Prop :=
  ∀ v j, ((Finset.univ.filter fun e => Incident G e v ∧ c e = j).card = 1)

/-- The replicated template distinguishes a matched zero from an unmatched zero. -/
def CurrentStarTemplate (m : Fin 6 → Fin 3) (r : Fin 6 → Fin 3 → ZMod 5)
    (I : Finset (Fin 6)) : Prop :=
  (∀ j, (Finset.univ.filter fun i => m i = j).card = 2) ∧
  (∀ i, r i (m i) = 0) ∧ (∀ i, ∑ j, r i j = 0) ∧
  (∀ i, i ∉ I → r i = 0) ∧ (∀ j, (∑ i, r i j) ≠ 0)

def starOut (G : CubicMultiGraph V E) (s : Bool) (b : V → Bool)
    (c : E → Fin 3) (r : Fin 6 → Fin 3 → ZMod 5) (i : Fin 6) (e : E) : ZMod 5 :=
  if b (G.src e) = s then r i (c e) else -r i (c e)

omit [DecidableEq E] in
theorem starOut_vertex (G : CubicMultiGraph V E) (s : Bool) (b : V → Bool)
    (hb : ∀ e, b (G.src e) ≠ b (G.tgt e))
    (c : E → Fin 3) (r : Fin 6 → Fin 3 → ZMod 5) (i : Fin 6) (e : E) (v : V) :
    (if G.src e = v then starOut G s b c r i e else 0) -
      (if G.tgt e = v then starOut G s b c r i e else 0) =
    if Incident G e v then (if b v = s then r i (c e) else -r i (c e)) else 0 := by
  by_cases hs : G.src e = v
  · have ht : G.tgt e ≠ v := fun h => G.loopless e (hs.trans h.symm)
    simp [Incident,hs,ht,starOut]
  · by_cases ht : G.tgt e = v
    · have hb' := hb e
      rw [ht] at hb'
      cases s <;> cases hsB : b (G.src e) <;> cases htB : b v <;>
        simp_all [Incident,starOut]
    · simp [Incident,hs,ht]

omit [DecidableEq E] in
theorem star_sum_colors (G : CubicMultiGraph V E) (c : E → Fin 3)
    (hc : StarTait G c) (v : V) (f : Fin 3 → ZMod 5) :
    (∑ e, if Incident G e v then f (c e) else 0) = ∑ j, f j := by
  classical
  rw [← Finset.sum_filter]
  let A := Finset.univ.filter fun e => Incident G e v
  change (∑ e ∈ A, f (c e)) = ∑ j, f j
  calc
    _ = ∑ j : Fin 3, ∑ e ∈ A.filter (fun e => c e = j), f (c e) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = ∑ j : Fin 3, f j := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨e,he⟩ := Finset.card_eq_one.mp (hc v j)
      have hA : A.filter (fun e=>c e=j) = {e} := by
        simpa [A, Finset.filter_filter] using he
      rw [hA,Finset.sum_singleton]
      have hj : c e=j := ((Finset.mem_filter.mp (show e ∈ A.filter (fun e=>c e=j) from by rw [hA]; simp)).2)
      rw [hj]

theorem bipartite_star_template (G : CubicMultiGraph V E) (s : Bool)
    (b : V → Bool) (hb : ∀ e, b (G.src e) ≠ b (G.tgt e))
    (c : E → Fin 3) (hc : StarTait G c)
    (m : Fin 6 → Fin 3) (r : Fin 6 → Fin 3 → ZMod 5)
    (I : Finset (Fin 6)) (ht : CurrentStarTemplate m r I) :
    BFCover G (fun i=>Finset.univ.filter fun e=>c e=m i) ∧
    (∀ i, ComplementSupported G (Finset.univ.filter fun e=>c e=m i) (starOut G s b c r i)) ∧
    (∀ i, i ∉ I → starOut G s b c r i = 0) ∧
    NowhereZeroFlow G (fun e=>∑ i, starOut G s b c r i e) := by
  classical
  obtain ⟨hm,hr0,hrsum,hrI,hn⟩ := ht
  have hM : BFCover G (fun i=>Finset.univ.filter fun e=>c e=m i) := by
    constructor
    · intro i v
      change ((Finset.univ.filter fun e=>c e=m i).filter fun e=>Incident G e v).card=1
      rw [Finset.filter_filter]
      simpa [and_comm] using hc v (m i)
    · intro e
      simpa [eq_comm] using hm (c e)
  have hf : ∀ i, ComplementSupported G (Finset.univ.filter fun e=>c e=m i) (starOut G s b c r i) := by
    intro i
    constructor
    · intro v
      simp_rw [starOut_vertex G s b hb c r i]
      rw [star_sum_colors G c hc v (fun j=>if b v=s then r i j else -r i j)]
      by_cases h : b v=s
      · simp [h,hrsum]
      · simp [h, Finset.sum_neg_distrib,hrsum]
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      simp [starOut,he',hr0]
  refine ⟨hM,hf,?_,?_,?_⟩
  · intro i hi
    funext e
    simp [starOut,hrI i hi]
  · exact flow_finset_sum G Finset.univ _ (fun i _=>(hf i).1)
  · intro e
    by_cases hs : b (G.src e)=s
    · simpa [starOut,hs] using hn (c e)
    · simpa [starOut,hs,Finset.sum_neg_distrib] using hn (c e)

theorem bipartite_star_template_active (G : CubicMultiGraph V E) (s : Bool)
    (b : V → Bool) (hb : ∀ e, b (G.src e) ≠ b (G.tgt e))
    (c : E → Fin 3) (hc : StarTait G c)
    (m : Fin 6 → Fin 3) (r : Fin 6 → Fin 3 → ZMod 5)
    (I : Finset (Fin 6)) (ht : CurrentStarTemplate m r I) {k : ℕ} (hk : I.card ≤ k) :
    ActiveComplementWitness G k := by
  obtain ⟨hM,hf,hI,hn⟩ := bipartite_star_template G s b hb c hc m r I ht
  refine ⟨_,_,hM,hf,?_ ,hn⟩
  exact (Finset.card_le_card (show (Finset.univ.filter fun i=>starOut G s b c r i≠0) ⊆ I by
    intro i hi
    by_contra h
    exact (Finset.mem_filter.mp hi).2 (hI i h))).trans hk

/-- A zero on either of the two complement edges at a vertex forces the other
complement current to vanish. This uses the actual cubic incidence carrier. -/
theorem complement_zero_star (G : CubicMultiGraph V E) (M : Finset E)
    (f : E → ZMod 5) (hM : IsPerfectMatching G M) (hf : ComplementSupported G M f)
    (v : V) (e : E) (he : Incident G e v) (heM : e ∉ M) (hz : f e = 0) :
    ∀ a, Incident G a v → f a = 0 := by
  classical
  let C := (Finset.univ \ M).filter fun a=>Incident G a v
  have hC : C.card=2 := complement_degree_two G M hM v
  have heC : e∈C := by simp [C,he,heM]
  have hflow := hf.1 v
  let t : E→ZMod 5 := fun a => (if G.src a=v then f a else 0) - (if G.tgt a=v then f a else 0)
  have ht : ∀ a, a∉C → t a=0 := by
    intro a ha
    by_cases haM : a∈M
    · simp [t,hf.2 a haM]
    · have hna : ¬ Incident G a v := fun h => ha (by simp [C,haM,h])
      have hs : G.src a≠v := fun h=>hna (Or.inl h)
      have ht : G.tgt a≠v := fun h=>hna (Or.inr h)
      simp [t,hs,ht]
  have hsum : ∑ a∈C, t a=0 := by
    rw [Finset.sum_subset (Finset.subset_univ C) (fun a _ ha=>ht a ha)]
    exact hflow
  intro a ha
  by_cases haM : a∈M
  · exact hf.2 a haM
  by_cases hae : a=e
  · simpa [hae] using hz
  have haC : a∈C := by simp [C,ha,haM]
  have hCA : C={e,a} := (Finset.eq_of_subset_of_card_le
    (show {e,a} ⊆ C by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact heC
      · exact haC) (by rw [hC]; simp [Ne.symm hae])).symm
  rw [hCA,Finset.sum_insert (by simp [Ne.symm hae]),Finset.sum_singleton] at hsum
  have hta : t a=0 := by simpa [t,hz] using hsum
  rcases ha with h|h
  · have hn : G.tgt a≠v := fun h' => G.loopless a (h.trans h'.symm)
    simpa [t,h,hn] using hta
  · have hn : G.src a≠v := fun h' => G.loopless a (h'.trans h.symm)
    simpa [t,h,hn] using hta

/-- The code with no active matched row and a single nonzero active current
on the marked edge is impossible on *every* cubic multigraph. -/
theorem single_current_unmatched_port_impossible (G : CubicMultiGraph V E)
    (M : Fin 6 → Finset E) (f : Fin 6 → E → ZMod 5) (I : Finset (Fin 6))
    (hM : BFCover G M) (hf : ∀ i, ComplementSupported G (M i) (f i))
    (hI : ∀ i, i∉I → f i=0) (hn : ∀ e, (∑ i,f i e)≠0)
    (e : E) (j : Fin 6) (hm : ∀ i∈I, e∉M i)
    (hzero : ∀ i, i≠j → f i e=0) : False := by
  classical
  let v := G.src e
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (hM.1 j v)
  have ha' : a ∈ (M j).filter (fun a=>Incident G a v) := by rw [ha]; simp
  obtain ⟨haM,hav⟩ := Finset.mem_filter.mp ha'
  apply hn a
  apply Finset.sum_eq_zero
  intro i _
  by_cases hij : i=j
  · subst i
    exact (hf j).2 a haM
  by_cases hi : i∈I
  · exact complement_zero_star G (M i) (f i) (hM.1 i) (hf i) v e
      (Or.inl rfl) (hm i hi) (hzero i hij) a hav
  · simp [hI i hi]

/-- A star in any cubic graph is exactly a three-element finite set. -/
noncomputable def incidentStarEquiv (G : CubicMultiGraph V E) (v : V) :
    Fin 3 ≃ {e : E // Incident G e v} := by
  classical
  have h : Fintype.card {e : E // Incident G e v} = 3 := by
    rw [Fintype.card_subtype]
    exact G.degree v
  exact (Fintype.equivFinOfCardEq h).symm

def outwardAtVertex (G : CubicMultiGraph V E) (v : V) (f : E → ZMod 5) (e : E) :
    ZMod 5 := (if G.src e=v then f e else 0) - (if G.tgt e=v then f e else 0)

omit [DecidableEq E] in
theorem outwardAtVertex_nonzero_sum (G : CubicMultiGraph V E) (v : V)
    (f : Fin 6 → E → ZMod 5) (e : E) (he : Incident G e v)
    (hn : (∑ i,f i e) ≠ 0) : (∑ i, outwardAtVertex G v (f i) e) ≠ 0 := by
  rcases he with h|h
  · have hn' : G.tgt e≠v := fun h' => G.loopless e (h.trans h'.symm)
    simpa [outwardAtVertex,h,hn'] using hn
  · have hn' : G.src e≠v := fun h' => G.loopless e (h'.trans h.symm)
    simpa [outwardAtVertex,h,hn',Finset.sum_neg_distrib] using hn

theorem extract_current_star (G : CubicMultiGraph V E) (v : V)
    (p : Fin 3 ≃ {e : E // Incident G e v})
    (M : Fin 6 → Finset E) (f : Fin 6 → E → ZMod 5) (I : Finset (Fin 6))
    (hM : BFCover G M) (hf : ∀ i, ComplementSupported G (M i) (f i))
    (hI : ∀ i, i∉I → f i=0) (hn : ∀ e,(∑ i,f i e)≠0) :
    ∃ m : Fin 6 → Fin 3,
      (∀ i j, (p j).val ∈ M i ↔ m i = j) ∧
      CurrentStarTemplate m (fun i j=>outwardAtVertex G v (f i) (p j).val) I := by
  classical
  have hm : ∀ i : Fin 6, ∃ e : E, (M i).filter (fun e=>Incident G e v) = {e} :=
    fun i => Finset.card_eq_one.mp (hM.1 i v)
  let a : Fin 6 → E := fun i => Classical.choose (hm i)
  have ha (i : Fin 6) : (M i).filter (fun e=>Incident G e v) = {a i} :=
    Classical.choose_spec (hm i)
  have hai (i : Fin 6) : Incident G (a i) v := by
    have h : a i ∈ (M i).filter (fun e=>Incident G e v) := by rw [ha]; simp
    exact (Finset.mem_filter.mp h).2
  let m : Fin 6 → Fin 3 := fun i=>p.symm ⟨a i,hai i⟩
  have hmem (i : Fin 6) (j : Fin 3) : (p j).val ∈ M i ↔ m i=j := by
    have h : (p j).val ∈ M i ↔ (p j).val ∈ (M i).filter (fun e=>Incident G e v) := by
      simp [(p j).property]
    rw [h,ha,Finset.mem_singleton]
    constructor
    · intro hj
      apply p.injective
      rw [show p (m i) = ⟨a i,hai i⟩ from p.apply_symm_apply _]
      exact Subtype.ext hj.symm
    · intro hj
      have h' := congrArg (fun j => (p j).val) hj
      simpa [m,Equiv.apply_symm_apply,eq_comm] using h'
  refine ⟨m,hmem,?_,?_,?_,?_,?_⟩
  · intro j
    have h : (Finset.univ.filter fun i=>m i=j) =
        Finset.univ.filter (fun i=>(p j).val∈M i) := by
      ext i
      simp [hmem]
    rw [h]
    exact hM.2 (p j).val
  · intro i
    have h := (hmem i (m i)).2 rfl
    simp [outwardAtVertex,(hf i).2 _ h]
  · intro i
    have h := (hf i).1 v
    calc
      _ = ∑ e : {e : E // Incident G e v}, outwardAtVertex G v (f i) e.val :=
        Equiv.sum_comp p _
      _ = ∑ e : E, outwardAtVertex G v (f i) e := by
        rw [← Finset.subtype_univ (Incident G · v),Finset.sum_subtype_eq_sum_filter]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ he
        have hne : ¬ Incident G e v := by simpa using he
        have hs : G.src e ≠ v := fun h => hne (Or.inl h)
        have ht : G.tgt e ≠ v := fun h => hne (Or.inr h)
        simp [outwardAtVertex,hs,ht]
      _ = 0 := h
  · intro i hi
    funext j
    simp [hI i hi,outwardAtVertex]
  · intro j
    exact outwardAtVertex_nonzero_sum G v f (p j).val (p j).property (hn (p j).val)

/-- Every actual witness star extends to every bipartite Tait-colored target
graph with the same row labels, matching masks, and outward port values. -/
theorem bipartite_replicate_actual_star
    {V' : Type*} {E' : Type*} [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : CubicMultiGraph V E) (v : V)
    (p : Fin 3 ≃ {e : E // Incident G e v})
    (M : Fin 6 → Finset E) (f : Fin 6 → E → ZMod 5)
    (I : Finset (Fin 6)) (hM : BFCover G M)
    (hf : ∀ i, ComplementSupported G (M i) (f i)) (hI : ∀ i, i∉I → f i=0)
    (hn : ∀ e,(∑ i,f i e)≠0)
    (H : CubicMultiGraph V' E') (w : V') (b : V' → Bool)
    (hb : ∀ e, b (H.src e) ≠ b (H.tgt e)) (c : E' → Fin 3)
    (hc : StarTait H c) :
    ∃ N : Fin 6 → Finset E', ∃ g : Fin 6 → E' → ZMod 5,
      BFCover H N ∧ (∀ i, ComplementSupported H (N i) (g i)) ∧
      (∀ i, i∉I → g i=0) ∧ NowhereZeroFlow H (fun e=>∑ i,g i e) ∧
      (∀ i e, e∈N i ↔ (p (c e)).val∈M i) ∧
      (∀ i e, Incident H e w →
        outwardAtVertex H w (g i) e = outwardAtVertex G v (f i) (p (c e)).val) := by
  obtain ⟨m,hm,ht⟩ := extract_current_star G v p M f I hM hf hI hn
  let r := fun i j=>outwardAtVertex G v (f i) (p j).val
  obtain ⟨hN,hg,hgI,hng⟩ := bipartite_star_template H (b w) b hb c hc m r I ht
  refine ⟨_,_,hN,hg,hgI,hng,?_,?_⟩
  · intro i e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hm,eq_comm]
  · intro i e he
    unfold outwardAtVertex
    rw [starOut_vertex H (b w) b hb c r i e w]
    simp [he,r,outwardAtVertex]


/-- The ten feasible normalized sorted edge profiles. Matched zeros come
first and are counted by the first coordinate; the remaining zeros are
unmatched zeros. The eleventh algebraic code (0,001) is impossible by
single_current_unmatched_port_impossible. -/
def normalizedPortCodes : Fin 10 → Fin 3 × (Fin 3 → ZMod 5) :=
  ![(0,![0,2,4]),(0,![0,3,3]),(0,![1,1,4]),(0,![1,2,3]),(0,![2,2,2]),(0,![3,4,4]),(1,![0,0,1]),(1,![0,2,4]),(1,![0,3,3]),(2,![0,0,1])]

def portTemplateMatching : Fin 10 → Fin 6 → Fin 3 :=
  ![![1,1,2,0,0,2],
    ![1,1,2,0,0,2],
    ![1,1,2,0,0,2],
    ![1,1,2,0,0,2],
    ![1,1,2,0,0,2],
    ![1,1,2,0,0,2],
    ![0,1,1,0,2,2],
    ![0,1,1,0,2,2],
    ![0,1,1,0,2,2],
    ![0,0,1,1,2,2]]

def portTemplateRows : Fin 10 → Fin 6 → Fin 3 → ZMod 5 :=
  ![![![0,0,0],![2,0,3],![4,1,0],![0,0,0],![0,0,0],![0,0,0]],
    ![![0,0,0],![3,0,2],![3,2,0],![0,0,0],![0,0,0],![0,0,0]],
    ![![1,0,4],![1,0,4],![4,1,0],![0,0,0],![0,0,0],![0,0,0]],
    ![![1,0,4],![2,0,3],![3,2,0],![0,0,0],![0,0,0],![0,0,0]],
    ![![2,0,3],![2,0,3],![2,3,0],![0,0,0],![0,0,0],![0,0,0]],
    ![![3,0,2],![4,0,1],![4,1,0],![0,0,0],![0,0,0],![0,0,0]],
    ![![0,1,4],![0,0,0],![1,0,4],![0,0,0],![0,0,0],![0,0,0]],
    ![![0,1,4],![2,0,3],![4,0,1],![0,0,0],![0,0,0],![0,0,0]],
    ![![0,1,4],![3,0,2],![3,0,2],![0,0,0],![0,0,0],![0,0,0]],
    ![![0,0,0],![0,1,4],![1,0,4],![0,0,0],![0,0,0],![0,0,0]]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem normalizedPortCodes_complete :
    ∀ (r : Fin 3) (a b c : ZMod 5),
      a.val ≤ b.val → b.val ≤ c.val → a+b+c=1 →
      (r=1 → a=0) → (r=2 → a=0 ∧ b=0) →
      (r=0 → ¬ (a=0 ∧ b=0 ∧ c=1)) →
      ∃ i : Fin 10, normalizedPortCodes i=(r,![a,b,c]) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem portTemplate_valid :
    ∀ i, CurrentStarTemplate (portTemplateMatching i) (portTemplateRows i) ({0,1,2}:Finset (Fin 6)) := by
  unfold CurrentStarTemplate
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem portTemplate_code_exact :
    ∀ i : Fin 10,
      (Finset.univ.filter (fun j : Fin 3 =>
        portTemplateMatching i (⟨j.val,by omega⟩ : Fin 6)=0)).card = (normalizedPortCodes i).1.val ∧
      (∀ j : Fin 3, portTemplateRows i ((⟨j.val,by omega⟩ : Fin 6)) 0 = (normalizedPortCodes i).2 j) := by decide

/-- Every color-zero edge of a bipartite Tait graph realizes each of
the ten possible local profiles, with the selected row labels fixed and
aggregate marked-edge current one. -/
theorem bipartite_port_profile_realizable (G : CubicMultiGraph V E)
    (b : V → Bool) (hb : ∀ e, b (G.src e) ≠ b (G.tgt e))
    (c : E → Fin 3) (hc : StarTait G c) (i : Fin 10) (e : E) (he : c e=0) :
    ∃ M : Fin 6 → Finset E, ∃ f : Fin 6 → E → ZMod 5,
      BFCover G M ∧ (∀ j, ComplementSupported G (M j) (f j)) ∧
      (∀ j, j∉({0,1,2}:Finset (Fin 6)) → f j=0) ∧
      NowhereZeroFlow G (fun a=>∑ j,f j a) ∧
      (Finset.univ.filter (fun j : Fin 3 => e∈M ⟨j.val,by omega⟩)).card =
        (normalizedPortCodes i).1.val ∧
      (∀ j : Fin 3, f ⟨j.val,by omega⟩ e = (normalizedPortCodes i).2 j) := by
  obtain ⟨hM,hf,hI,hn⟩ := bipartite_star_template G (b (G.src e)) b hb c hc
    (portTemplateMatching i) (portTemplateRows i) {0,1,2} (portTemplate_valid i)
  refine ⟨_,_,hM,hf,hI,hn,?_,?_⟩
  · simpa [he,eq_comm] using (portTemplate_code_exact i).1
  · intro j
    simpa [starOut,he] using (portTemplate_code_exact i).2 j

end StarTransfer
end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
section CapStar
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Colors identify the star of any vertex bijectively with three ports. -/
noncomputable def starColorEquiv (G : CubicMultiGraph V E) (c : E → Fin 3)
    (hc : StarTait G c) (v : V) : {e : E // Incident G e v} ≃ Fin 3 := by
  classical
  apply Equiv.ofBijective (fun e => c e.val)
  constructor
  · intro a b hab
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (hc v (c a.val))
    have ha : a.val ∈ (Finset.univ.filter fun e=>Incident G e v ∧ c e=c a.val) := by
      simp [a.property]
    have hb : b.val ∈ (Finset.univ.filter fun e=>Incident G e v ∧ c e=c a.val) := by
      simp [b.property,hab]
    rw [hx,Finset.mem_singleton] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  · intro j
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (hc v j)
    have h : x ∈ (Finset.univ.filter fun e=>Incident G e v ∧ c e=j) := by rw [hx]; simp
    exact ⟨⟨x,(Finset.mem_filter.mp h).2.1⟩,(Finset.mem_filter.mp h).2.2⟩

omit [Fintype V] [DecidableEq E] in
def capPortEquiv (G : CubicMultiGraph V E) (S : Finset V) (hc : (cutEdges G S).card=3) :
    {e : CapEdge G S // Incident (threeCutCap G S hc) e none} ≃
    {e : E // e∈cutEdges G S} where
  toFun e := ⟨e.val.val,(threeCutCap_port_incident G S hc e.val).mp e.property⟩
  invFun e := by
    have h : Crosses G S e.val := (Finset.mem_filter.mp e.property).2
    let x : CapEdge G S := ⟨e.val,crosses_left_touch G S e.val h⟩
    exact ⟨x,(threeCutCap_port_incident G S hc x).mpr e.property⟩
  left_inv e := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv e := rfl

def cutComplementEquiv (G : CubicMultiGraph V E) (S : Finset V) :
    {e : E // e∈cutEdges G S} ≃ {e : E // e∈cutEdges G (Finset.univ\S)} where
  toFun e := ⟨e.val,by rw [cutEdges_complement]; exact e.property⟩
  invFun e := ⟨e.val,by simpa only [cutEdges_complement] using e.property⟩
  left_inv e := rfl
  right_inv e := rfl

/-- Exact matching and current extension for a three-edge cap on the
other shore whenever that cap has an explicit bipartite Tait coloring.
No fixed-cover choice or signature alignment is imposed on the source. -/
theorem threeCut_bipartiteTaitCap_glue (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card=3) {k : ℕ}
    (b : CapVertex (Finset.univ\S) → Bool)
    (hb : ∀ e, b ((threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])).src e) ≠
      b ((threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])).tgt e))
    (c : CapEdge G (Finset.univ\S) → Fin 3)
    (ht : StarTait (threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])) c)
    (h : ActiveComplementWitness (threeCutCap G S hc) k) :
    ActiveComplementWitness G k := by
  classical
  let T := Finset.univ\S
  have hc' : (cutEdges G T).card=3 := by simpa only [T,cutEdges_complement] using hc
  let HL := threeCutCap G S hc
  let HR := threeCutCap G T hc'
  obtain ⟨M,f,hM,hf,hk,hn⟩ := h
  let I : Finset (Fin 6) := Finset.univ.filter fun i=>f i≠0
  let fn : Fin 6 → CapEdge G S → ZMod 5 := fun i e=> -f i e
  have hf' : ∀ i, ComplementSupported HL (M i) (fn i) := by
    intro i
    exact ⟨by simpa [fn] using flow_scale HL (f i) (hf i).1 (-1),
      fun e he=>by simp [fn,(hf i).2 e he]⟩
  have hI : ∀ i, i∉I → f i=0 := by
    intro i hi
    simpa [I] using hi
  have hI' : ∀ i, i∉I → fn i=0 := by
    intro i hi
    funext e
    simp [fn,hI i hi]
  have hn' : ∀ e,(∑ i,fn i e)≠0 := by
    intro e
    simpa [fn,Finset.sum_neg_distrib] using hn.2 e
  let q := (capPortEquiv G S hc).trans ((cutComplementEquiv G S).trans
    (capPortEquiv G T hc').symm)
  let p := (q.trans (starColorEquiv HR c ht none)).symm
  obtain ⟨N,g,hN,hg,hgI,hng,hmatch,hcur⟩ :=
    bipartite_replicate_actual_star HL none p M fn I hM hf' hI' hn' HR none b hb c ht
  apply threeCutCaps_glue G S hc I hk M f N g hM hN hf hg hI hgI hn.2 hng.2
  · intro i e he
    let l : CapEdge G S := ⟨e,crosses_left_touch G S e he⟩
    let r : CapEdge G T := ⟨e,crosses_right_touch G S e he⟩
    have hl : Incident HL l none := (threeCutCap_port_incident G S hc l).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hr : Incident HR r none := (threeCutCap_port_incident G T hc' r).mpr
      (by change e∈cutEdges G (Finset.univ\S); rw [cutEdges_complement]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hp : p (c r)=⟨l,hl⟩ := by
      apply p.symm.injective
      rw [Equiv.symm_apply_apply]
      change c r = (starColorEquiv HR c ht none) (q ⟨l,hl⟩)
      rfl
    rw [hmatch i r,hp]
  · intro i e he
    let l : CapEdge G S := ⟨e,crosses_left_touch G S e he⟩
    let r : CapEdge G T := ⟨e,crosses_right_touch G S e he⟩
    have hl : Incident HL l none := (threeCutCap_port_incident G S hc l).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hr : Incident HR r none := (threeCutCap_port_incident G T hc' r).mpr
      (by change e∈cutEdges G (Finset.univ\S); rw [cutEdges_complement]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have hp : p (c r)=⟨l,hl⟩ := by
      apply p.symm.injective
      rw [Equiv.symm_apply_apply]
      change c r = (starColorEquiv HR c ht none) (q ⟨l,hl⟩)
      rfl
    have hv := hcur i r hr
    rw [hp] at hv
    change outwardAtVertex HR none (g i) r=outwardAtVertex HL none (fn i) l at hv
    change ((if capEndpoint T (G.src e)=none then g i r else 0)-
      (if capEndpoint T (G.tgt e)=none then g i r else 0)) =
      ((if capEndpoint S (G.src e)=none then -f i l else 0)-
      (if capEndpoint S (G.tgt e)=none then -f i l else 0)) at hv
    rcases he with hs|hs
    · have hst : G.src e∉T := by simp [T,hs.1]
      have htt : G.tgt e∈T := by simp [T,hs.2]
      simp [capEndpoint_none_iff,hst,htt,hs.1,hs.2] at hv
      exact hv.symm
    · have hst : G.src e∈T := by simp [T,hs.2]
      have htt : G.tgt e∉T := by simp [T,hs.1]
      simp [capEndpoint_none_iff,hst,htt,hs.1,hs.2] at hv
      exact hv.symm


omit [Fintype V] in
/-- A global witness restricts to either three-cut cap with no increase
of the active-layer budget, preserving each original edge occurrence. -/
theorem threeCutCap_restrict_witness (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card=3) {k : ℕ} (h : ActiveComplementWitness G k) :
    ActiveComplementWitness (threeCutCap G S hc) k := by
  classical
  obtain ⟨M,f,hM,hf,hk,hn⟩ := h
  let H := threeCutCap G S hc
  let N (i : Fin 6) : Finset (CapEdge G S) := Finset.univ.filter fun e=>e.val∈M i
  let g (i : Fin 6) (e : CapEdge G S) := f i e.val
  have hN : BFCover H N := by
    constructor
    · intro i v
      have he := capSide_filter_map G S (fun e=> e∈M i ∧
        (capEndpoint S (G.src e)=v ∨ capEndpoint S (G.tgt e)=v))
      rw [← Finset.card_map (f:=capEdgeEmbedding G S)]
      change (((Finset.univ.filter fun e : CapEdge G S=>e.val∈M i).filter
        (fun e=> capEndpoint S (G.src e.val)=v ∨ capEndpoint S (G.tgt e.val)=v)).map
        (capEdgeEmbedding G S)).card=1
      rw [Finset.filter_filter,he]
      cases v with
      | none =>
        have heq : (Finset.univ.filter fun e=>TouchesSide G S e ∧
          (e∈M i ∧ (capEndpoint S (G.src e)=none ∨ capEndpoint S (G.tgt e)=none))) =
          M i ∩ cutEdges G S := by
          ext e
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,TouchesSide,
            capEndpoint_none_iff,cutEdges,Crosses,Finset.mem_inter]
          tauto
        rw [heq]
        exact bfCover_threeCut_one_port G S M hM hc i
      | some w =>
        have heq : (Finset.univ.filter fun e=>TouchesSide G S e ∧
          (e∈M i ∧ (capEndpoint S (G.src e)=some w ∨ capEndpoint S (G.tgt e)=some w))) =
          (M i).filter fun e=>Incident G e w.val := by
          ext e
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,TouchesSide,
            capEndpoint_some_iff,Incident]
          constructor
          · intro hx
            exact Finset.mem_filter.mpr hx.2
          · intro hm
            have he' := Finset.mem_filter.mp hm
            refine ⟨?_,he'⟩
            rcases he'.2 with he'|he'
            · exact Or.inl (he'.symm ▸ w.property)
            · exact Or.inr (he'.symm ▸ w.property)
        rw [heq]
        exact hM.1 i w.val
    · intro e
      simpa [N] using hM.2 e.val
  have hg : ∀ i, ComplementSupported H (N i) (g i) := by
    intro i
    constructor
    · intro v
      let A := Finset.univ.map (capEdgeEmbedding G S)
      let t (e : E) := (if capEndpoint S (G.src e)=v then f i e else 0) -
        (if capEndpoint S (G.tgt e)=v then f i e else 0)
      change (∑ e : CapEdge G S,t e.val)=0
      change (∑ e ∈ Finset.univ,t ((capEdgeEmbedding G S) e))=0
      rw [← Finset.sum_map]
      change (∑ e∈A,t e)=0
      have hA : ∀ e, e∈A ↔ TouchesSide G S e := by
        intro e
        simp only [A,Finset.mem_map,Finset.mem_univ,true_and]
        exact ⟨fun ⟨x,hx⟩=>show TouchesSide G S e from hx ▸ x.property,
          fun h=>⟨⟨e,h⟩,rfl⟩⟩
      cases v with
      | some w =>
        have hzero : ∀ e, e∉A → t e=0 := by
          intro e he
          have hnt : ¬ TouchesSide G S e := fun h=>he ((hA e).2 h)
          have hs : G.src e≠w.val := fun h=>hnt (Or.inl (h.symm ▸ w.property))
          have ht : G.tgt e≠w.val := fun h=>hnt (Or.inr (h.symm ▸ w.property))
          simp [t,capEndpoint_some_iff,hs,ht]
        rw [Finset.sum_subset (Finset.subset_univ A) (fun e _ he=>hzero e he)]
        simpa [t,capEndpoint_some_iff] using (hf i).1 w.val
      | none =>
        have heq : ∀ e∈A, t e = -outward G S (f i) e := by
          intro e _
          by_cases hs : G.src e∈S <;> by_cases ht : G.tgt e∈S <;>
            simp [t,capEndpoint_none_iff,outward,hs,ht]
        rw [Finset.sum_congr rfl heq,Finset.sum_neg_distrib]
        have hz : ∀ e, e∉A → outward G S (f i) e=0 := by
          intro e he
          have hnt : ¬ TouchesSide G S e := fun h=>he ((hA e).2 h)
          have hs : G.src e∉S := fun h=>hnt (Or.inl h)
          have ht : G.tgt e∉S := fun h=>hnt (Or.inr h)
          simp [outward,hs,ht]
        have hbal := flow_cut_balance G (f i) (hf i).1 S
        change (∑ e, outward G S (f i) e)=0 at hbal
        rw [Finset.sum_subset (Finset.subset_univ A) (fun e _ he=>hz e he),hbal,neg_zero]
    · intro e he
      exact (hf i).2 e.val (Finset.mem_filter.mp he).2
  refine ⟨N,g,hN,hg,?_,?_,?_⟩
  · apply (Finset.card_le_card ?_).trans hk
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hzero
    apply (Finset.mem_filter.mp hi).2
    funext e
    simp [g,hzero]
  · exact flow_finset_sum H Finset.univ g (fun i _=>(hg i).1)
  · intro e
    exact hn.2 e.val

theorem threeCut_bipartiteTaitCap_iff (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card=3) {k : ℕ}
    (b : CapVertex (Finset.univ\S) → Bool)
    (hb : ∀ e, b ((threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])).src e) ≠
      b ((threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])).tgt e))
    (c : CapEdge G (Finset.univ\S) → Fin 3)
    (ht : StarTait (threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])) c) :
    ActiveComplementWitness G k ↔ ActiveComplementWitness (threeCutCap G S hc) k :=
  ⟨threeCutCap_restrict_witness G S hc, threeCut_bipartiteTaitCap_glue G S hc b hb c ht⟩

end CapStar
end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem cut_singleton_not_bridgeless (G:CubicMultiGraph V E) (S:Finset V)
    (e:E) (hcut:cutEdges G S={e}) : ¬Bridgeless G := by
  intro hb
  have hcross : Crosses G S e := Finset.mem_filter.mp (hcut.symm ▸ Finset.mem_singleton_self e) |>.2
  let R (x y:V) := ∃ g:E,g≠e ∧ ((G.src g=x∧G.tgt g=y)∨(G.tgt g=x∧G.src g=y))
  have hs (x y:V) (h:R x y) : x∈S ↔ y∈S := by
    obtain ⟨g,hg,hxy⟩ := h
    have hn : ¬ Crosses G S g := by
      intro hc
      have he : g∈cutEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
      rw [hcut,Finset.mem_singleton] at he
      exact hg he
    rcases hxy with ⟨h1,h2⟩|⟨h1,h2⟩
    · simp only [Crosses,h1,h2] at hn
      tauto
    · simp only [Crosses,h1,h2] at hn
      tauto
  have path {x y:V} (h:Relation.ReflTransGen R x y) : x∈S ↔ y∈S := by
    induction h with
    | refl => rfl
    | tail _ hlast ih => exact ih.trans (hs _ _ hlast)
  have hbad := path (hb e)
  unfold Crosses at hcross
  tauto

omit [Fintype V] [DecidableEq E] in
def portInside (G:CubicMultiGraph V E) (S:Finset V) (e:E) (he:Crosses G S e) : {x:V // x∈S} :=
  if h:G.src e∈S then ⟨G.src e,h⟩ else ⟨G.tgt e,by
    rcases he with h'|h'
    · exact (h h'.1).elim
    · exact h'.1⟩

omit [Fintype V] [DecidableEq E] in
theorem portInside_incident (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) : Incident G e (portInside G S e he).val := by
  unfold portInside Incident
  split_ifs <;> simp

omit [Fintype V] [DecidableEq E] in
theorem portInside_eq_iff (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) (x:{v:V // v∈S}) :
    portInside G S e he=x ↔ Incident G e x.val := by
  rcases he with ⟨hs,ht⟩|⟨ht,hs⟩
  · have hn : G.tgt e≠x.val := fun h=>ht (h.symm ▸ x.property)
    simp only [portInside,hs,dite_true,Incident,hn,or_false]
    exact Subtype.ext_iff
  · have hn : G.src e≠x.val := fun h=>hs (h.symm ▸ x.property)
    simp only [portInside,hs,dite_false,Incident,hn,false_or]
    exact Subtype.ext_iff

omit [Fintype V] in
theorem twoCut_distinct_inside (G:CubicMultiGraph V E) (S:Finset V)
    {a b:E} (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (hbridge:Bridgeless G) :
    portInside G S a ha≠portInside G S b hb := by
  classical
  intro hEq
  let x := (portInside G S a ha).val
  have hx : x∈S := (portInside G S a ha).property
  have hia : Incident G a x := portInside_incident G S a ha
  have hib : Incident G b x := by
    change Incident G b (portInside G S a ha).val
    rw [hEq]
    exact portInside_incident G S b hb
  let A := Finset.univ.filter fun e=>Incident G e x
  have hA : A.card=3 := G.degree x
  have hsub : ({a,b}:Finset E)⊆A := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hib⟩
  have hsingle : (A\{a,b}).card=1 := by
    rw [Finset.card_sdiff_of_subset hsub,hA]
    simp [hab]
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hsingle
  have hcut' : cutEdges G (S.erase x)=A\{a,b} := by
    ext g
    change g∈cutEdges G (S.erase x) ↔ g∈((Finset.univ.filter fun e=>Incident G e x)\{a,b})
    simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
      Finset.mem_insert,Finset.mem_singleton]
    unfold Crosses Incident
    simp only [Finset.mem_erase]
    have hcross : Crosses G S g ↔ g=a∨g=b := by
      have hh := congrArg (fun T:Finset E=>g∈T) hcut
      simpa [cutEdges] using hh.to_iff
    have hlo := G.loopless g
    by_cases hga:g=a
    · subst g
      unfold Incident at hia
      unfold Crosses at ha
      simp only [eq_self, true_or,not_true, and_false, iff_false]
      rcases hia with h|h <;> simp [h,hx] at ha ⊢ <;> tauto
    · by_cases hgb:g=b
      · subst g
        unfold Incident at hib
        unfold Crosses at hb
        simp only [eq_self,or_true,not_true,and_false,iff_false]
        rcases hib with h|h <;> simp [h,hx] at hb ⊢ <;> tauto
      · have hn : ¬Crosses G S g := by rw [hcross]; simp [hga,hgb]
        unfold Crosses at hn
        simp only [hga,hgb,or_false,not_false_eq_true,and_true]
        by_cases hs:G.src g=x <;> by_cases ht:G.tgt g=x
        · exact (hlo (hs.trans ht.symm)).elim
        · simp [hs,ht,hx] at hn ⊢
          tauto
        · simp [hs,ht,hx] at hn ⊢
          tauto
        · simp [hs,ht] at hn ⊢
          tauto
  rw [he] at hcut'
  exact cut_singleton_not_bridgeless G _ e hcut' hbridge

abbrev TwoCapVertex (S:Finset V) := {v:V // v∈S}
abbrev TwoCapEdge (G:CubicMultiGraph V E) (S:Finset V) := Option {e:E // e∈insideEdges G S}

omit [Fintype V] [DecidableEq E] in
theorem insideEndpoints (G:CubicMultiGraph V E) (S:Finset V)
    (e:{e:E // e∈insideEdges G S}) : G.src e.val∈S ∧ G.tgt e.val∈S :=
  (Finset.mem_filter.mp e.property).2

def twoCapSrc (G:CubicMultiGraph V E) (S:Finset V) (x:TwoCapVertex S) :
    TwoCapEdge G S→TwoCapVertex S
  | none=>x
  | some e=>⟨G.src e.val,(insideEndpoints G S e).1⟩

def twoCapTgt (G:CubicMultiGraph V E) (S:Finset V) (y:TwoCapVertex S) :
    TwoCapEdge G S→TwoCapVertex S
  | none=>y
  | some e=>⟨G.tgt e.val,(insideEndpoints G S e).2⟩

omit [Fintype V] in
theorem incidence_internal_or_cut (G:CubicMultiGraph V E) (S:Finset V)
    (x:TwoCapVertex S) :
    Finset.univ.filter (fun e=>Incident G e x.val) =
      ((insideEdges G S).filter (fun e=>Incident G e x.val)) ∪
      ((cutEdges G S).filter (fun e=>Incident G e x.val)) := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,insideEdges,cutEdges]
  have hx := x.property
  unfold Incident Crosses
  constructor
  · intro he
    rcases he with hs|ht
    · by_cases h:G.tgt e∈S
      · exact Or.inl ⟨⟨hs.symm ▸ hx,h⟩,Or.inl hs⟩
      · exact Or.inr ⟨Or.inl ⟨hs.symm ▸ hx,h⟩,Or.inl hs⟩
    · by_cases h:G.src e∈S
      · exact Or.inl ⟨⟨h,ht.symm ▸ hx⟩,Or.inr ht⟩
      · exact Or.inr ⟨Or.inr ⟨ht.symm ▸ hx,h⟩,Or.inr ht⟩
  · rintro (h|h)
    · exact h.2
    · exact h.2

omit [Fintype V] [DecidableEq E] in
theorem incidence_internal_cut_disjoint (G:CubicMultiGraph V E) (S:Finset V)
    (x:TwoCapVertex S) :
    Disjoint ((insideEdges G S).filter (fun e=>Incident G e x.val))
      ((cutEdges G S).filter (fun e=>Incident G e x.val)) := by
  apply Finset.disjoint_left.mpr
  intro e hi hc
  have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hi).1
  have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
  have hI : G.src e∈S ∧ G.tgt e∈S := h1.2
  have hC : Crosses G S e := h2.2
  unfold Crosses at hC
  tauto

omit [Fintype V] in
theorem twoCut_vertex_degree_sum (G:CubicMultiGraph V E) (S:Finset V)
    (x:TwoCapVertex S) :
    ((insideEdges G S).filter (fun e=>Incident G e x.val)).card+
      ((cutEdges G S).filter (fun e=>Incident G e x.val)).card=3 := by
  rw [←Finset.card_union_of_disjoint (incidence_internal_cut_disjoint G S x),
    ←incidence_internal_or_cut G S x]
  exact G.degree x.val

end NextRiemannChallenge.CampaignXXVIIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem finsetSubtype_filter_card {A:Type*} [DecidableEq A] (P:Finset A)
    (p:A→Prop) [DecidablePred p] :
    (Finset.univ.filter fun e:P=>p e.val).card=(P.filter p).card := by
  let emb : P ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (Finset.univ.filter (fun e:P=>p e.val)).map emb=P.filter p := by
    ext e
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨h,hp⟩
      exact ⟨⟨e,h⟩,hp,rfl⟩
  rw [←he,Finset.card_map]

omit [Fintype V] in
theorem twoCut_port_incidence_card (G:CubicMultiGraph V E) (S:Finset V)
    {a b:E} (_hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (hne:portInside G S a ha≠portInside G S b hb)
    (w:TwoCapVertex S) :
    ((cutEdges G S).filter (fun e=>Incident G e w.val)).card=
      if portInside G S a ha=w ∨ portInside G S b hb=w then 1 else 0 := by
  rw [hcut]
  by_cases hx:portInside G S a ha=w <;> by_cases hy:portInside G S b hb=w
  · exact (hne (hx.trans hy.symm)).elim
  · have h1 := (portInside_eq_iff G S a ha w).mp hx
    have h2 : ¬ Incident G b w.val := fun h=>hy ((portInside_eq_iff G S b hb w).mpr h)
    simp [Finset.filter_insert,Finset.filter_singleton,h1,h2,hx,hy]
  · have h1 : ¬ Incident G a w.val := fun h=>hx ((portInside_eq_iff G S a ha w).mpr h)
    have h2 := (portInside_eq_iff G S b hb w).mp hy
    simp [Finset.filter_insert,Finset.filter_singleton,h1,h2,hx,hy]
  · have h1 : ¬ Incident G a w.val := fun h=>hx ((portInside_eq_iff G S a ha w).mpr h)
    have h2 : ¬ Incident G b w.val := fun h=>hy ((portInside_eq_iff G S b hb w).mpr h)
    simp [Finset.filter_insert,Finset.filter_singleton,h1,h2,hx,hy]

/-- Genuine cubic 2-cut cap: internal labelled occurrences plus one new
edge joining the two distinct inside endpoints of the ports. -/
def twoCutCap (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (hne:portInside G S a ha≠portInside G S b hb) :
    CubicMultiGraph (TwoCapVertex S) (TwoCapEdge G S) where
  src := twoCapSrc G S (portInside G S a ha)
  tgt := twoCapTgt G S (portInside G S b hb)
  loopless e := by
    cases e with
    | none => exact hne
    | some e =>
      exact fun h=>G.loopless e.val (congrArg Subtype.val h)
  degree w := by
    rw [Finset.card_filter,Fintype.sum_option,←Finset.card_filter]
    change (if portInside G S a ha=w ∨ portInside G S b hb=w then 1 else 0)+
      (Finset.univ.filter (fun e:{e:E // e∈insideEdges G S}=>
        twoCapSrc G S (portInside G S a ha) (some e)=w ∨
        twoCapTgt G S (portInside G S b hb) (some e)=w)).card=3
    have h : (Finset.univ.filter (fun e:{e:E // e∈insideEdges G S}=>
        twoCapSrc G S (portInside G S a ha) (some e)=w ∨
        twoCapTgt G S (portInside G S b hb) (some e)=w)).card=
        ((insideEdges G S).filter (fun e=>Incident G e w.val)).card := by
      simp only [twoCapSrc,twoCapTgt,Subtype.ext_iff]
      exact finsetSubtype_filter_card (insideEdges G S) (fun e=>Incident G e w.val)
    rw [h,←twoCut_port_incidence_card G S hab ha hb hcut hne w,add_comm]
    exact twoCut_vertex_degree_sum G S w

omit [Fintype V] in
theorem twoCutCap_bridgeless (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (hne:portInside G S a ha≠portInside G S b hb)
    (hbridge:Bridgeless G) :
    Bridgeless (twoCutCap G S a b hab ha hb hcut hne) := by
  classical
  let x := portInside G S a ha
  let y := portInside G S b hb
  let H := twoCutCap G S a b hab ha hb hcut hne
  let q (v:V) : TwoCapVertex S := if hv:v∈S then ⟨v,hv⟩ else x
  have q_inside (v:TwoCapVertex S) : q v.val=v := by simp [q,v.property]
  have q_outside (v:V) (hv:v∉S) : q v=x := by simp [q,hv]
  have q_a : q (G.src a)=x ∧ q (G.tgt a)=x := by
    rcases ha with ⟨hs,ht⟩|⟨ht,hs⟩
    · exact ⟨by simp [q,x,portInside,hs],q_outside _ ht⟩
    · exact ⟨q_outside _ hs,by simp [q,x,portInside,hs,ht]⟩
  have q_b : (q (G.src b)=x ∧ q (G.tgt b)=y) ∨
      (q (G.src b)=y ∧ q (G.tgt b)=x) := by
    rcases hb with ⟨hs,ht⟩|⟨ht,hs⟩
    · exact Or.inr ⟨by simp [q,y,portInside,hs],q_outside _ ht⟩
    · exact Or.inl ⟨q_outside _ hs,by simp [q,y,portInside,hs,ht]⟩
  intro e
  let deleted : E := e.elim b Subtype.val
  let R (v w:V) := ∃ g:E,g≠deleted ∧ ((G.src g=v∧G.tgt g=w)∨(G.tgt g=v∧G.src g=w))
  let R' (v w:TwoCapVertex S) := ∃ g:TwoCapEdge G S,g≠e ∧
    ((H.src g=v∧H.tgt g=w)∨(H.tgt g=v∧H.src g=w))
  have step (v w:V) (h:R v w) : Relation.ReflTransGen R' (q v) (q w) := by
    obtain ⟨g,hg,hends⟩ := h
    by_cases ha':g=a
    · subst g
      have heq : q v=q w := by
        rcases hends with ⟨hs,ht⟩|⟨ht,hs⟩
        · rw [←hs,←ht,q_a.1,q_a.2]
        · rw [←hs,←ht,q_a.1,q_a.2]
      rw [heq]
    · by_cases hb':g=b
      · subst g
        have he : (none:TwoCapEdge G S)≠e := by
          intro he
          change b≠e.elim b Subtype.val at hg
          rw [←he] at hg
          exact hg rfl
        apply Relation.ReflTransGen.single
        refine ⟨none,he,?_⟩
        change (x=q v∧y=q w)∨(y=q v∧x=q w)
        rcases hends with ⟨hs,ht⟩|⟨ht,hs⟩
        · rw [←hs,←ht]
          rcases q_b with h|h
          · exact Or.inl ⟨h.1.symm,h.2.symm⟩
          · exact Or.inr ⟨h.1.symm,h.2.symm⟩
        · rw [←ht,←hs]
          rcases q_b with h|h
          · exact Or.inr ⟨h.2.symm,h.1.symm⟩
          · exact Or.inl ⟨h.2.symm,h.1.symm⟩
      · have hnc : ¬Crosses G S g := by
          intro h
          have hm : g∈cutEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
          rw [hcut] at hm
          simp [ha',hb'] at hm
        by_cases hs:G.src g∈S
        · have ht:G.tgt g∈S := by by_contra h; exact hnc (Or.inl ⟨hs,h⟩)
          let z : {g:E // g∈insideEdges G S} := ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,ht⟩⟩
          have hne' : (some z:TwoCapEdge G S)≠e := by
            intro he
            apply hg
            change g=e.elim b Subtype.val
            rw [←he]
            rfl
          apply Relation.ReflTransGen.single
          refine ⟨some z,hne',?_⟩
          have hs' : H.src (some z)=q (G.src g) := by
            change (⟨G.src g,hs⟩:TwoCapVertex S)=q (G.src g)
            simp [q,hs]
          have ht' : H.tgt (some z)=q (G.tgt g) := by
            change (⟨G.tgt g,ht⟩:TwoCapVertex S)=q (G.tgt g)
            simp [q,ht]
          rcases hends with ⟨h1,h2⟩|⟨h1,h2⟩
          · exact Or.inl ⟨hs'.trans (congrArg q h1),ht'.trans (congrArg q h2)⟩
          · exact Or.inr ⟨ht'.trans (congrArg q h1),hs'.trans (congrArg q h2)⟩
        · have ht:G.tgt g∉S := fun h=>hnc (Or.inr ⟨h,hs⟩)
          have heq : q v=q w := by
            rcases hends with ⟨h1,h2⟩|⟨h1,h2⟩
            · rw [←h1,←h2,q_outside _ hs,q_outside _ ht]
            · rw [←h1,←h2,q_outside _ ht,q_outside _ hs]
          rw [heq]
  have lift {v w:V} (h:Relation.ReflTransGen R v w) :
      Relation.ReflTransGen R' (q v) (q w) := by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.trans (step _ _ he)
  have hp := lift (hbridge deleted)
  cases e with
  | none =>
    change Relation.ReflTransGen R' x y
    change Relation.ReflTransGen R' (q (G.src b)) (q (G.tgt b)) at hp
    rcases q_b with h|h
    · simpa [h.1,h.2] using hp
    · have hrev : ∀ {u v:TwoCapVertex S}, R' u v → R' v u := by
        intro x y h
        obtain ⟨g,hg,hgg⟩ := h
        exact ⟨g,hg,hgg.elim (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩)⟩
      rw [h.1,h.2] at hp
      have rev {r s:TwoCapVertex S} (h:Relation.ReflTransGen R' r s) :
          Relation.ReflTransGen R' s r := by
        induction h with
        | refl => exact .refl
        | tail _ he ih => exact (Relation.ReflTransGen.single (hrev he)).trans ih
      exact rev hp
  | some e =>
    have hs := (insideEndpoints G S e).1
    have ht := (insideEndpoints G S e).2
    change Relation.ReflTransGen R' (q (G.src e.val)) (q (G.tgt e.val)) at hp
    change Relation.ReflTransGen R' (⟨G.src e.val,hs⟩:TwoCapVertex S) ⟨G.tgt e.val,ht⟩
    simpa [q,hs,ht] using hp

end NextRiemannChallenge.CampaignXXVIIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem port_not_inside (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) : e∉insideEdges G S := by
  simp only [insideEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold Crosses at he
  tauto

omit [Fintype V] [DecidableEq E] in
theorem touches_inside_or_cross (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (h:TouchesSide G S e) : e∈insideEdges G S ∨ Crosses G S e := by
  simp only [insideEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold Crosses TouchesSide at *
  tauto

def orientPort (G:CubicMultiGraph V E) (S:Finset V) (e:E) (z:ZMod 5) : ZMod 5 :=
  if G.src e∈S then z else -z

omit [Fintype V] [DecidableEq E] in
theorem orientPort_term (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) (w:TwoCapVertex S) (z:ZMod 5) :
    (if G.src e=w.val then orientPort G S e z else 0) -
      (if G.tgt e=w.val then orientPort G S e z else 0) =
      if portInside G S e he=w then z else 0 := by
  rcases he with ⟨hs,ht⟩|⟨ht,hs⟩
  · have hn : G.tgt e≠w.val := fun h=>ht (h.symm ▸ w.property)
    simp [portInside,hs,hn,orientPort,Subtype.ext_iff]
  · have hn : G.src e≠w.val := fun h=>hs (h.symm ▸ w.property)
    by_cases h:G.tgt e=w.val <;> simp [portInside,hs,hn,orientPort,Subtype.ext_iff,h]

omit [Fintype V] [DecidableEq E] in
theorem orientPort_outward (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) (z:ZMod 5) :
    outward G S (fun _=>orientPort G S e z) e=z := by
  rcases he with ⟨hs,ht⟩|⟨ht,hs⟩ <;> simp [outward,orientPort,hs,ht]

def twoCapExtendMatching (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (M:Finset (TwoCapEdge G S)) : Finset E :=
  Finset.univ.filter (fun e=>if h:e∈insideEdges G S then some ⟨e,h⟩∈M
    else (e=a∨e=b)∧none∈M)

def twoCapExtendCurrent (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (f:TwoCapEdge G S→ZMod 5) : E→ZMod 5 := fun e=>
  if h:e∈insideEdges G S then f (some ⟨e,h⟩)
  else if e=a then orientPort G S e (f none)
  else if e=b then orientPort G S e (-f none) else 0

omit [Fintype V] in
theorem twoCapMatching_inside (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (M:Finset (TwoCapEdge G S)) (e:{e:E // e∈insideEdges G S}) :
    e.val∈twoCapExtendMatching G S a b M ↔ some e∈M := by
  simp [twoCapExtendMatching,e.property]

omit [Fintype V] in
theorem twoCapMatching_port_left (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (ha:Crosses G S a) (M:Finset (TwoCapEdge G S)) :
    a∈twoCapExtendMatching G S a b M ↔ none∈M := by
  simp [twoCapExtendMatching,port_not_inside G S a ha]

omit [Fintype V] in
theorem twoCapMatching_port_right (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (hb:Crosses G S b) (M:Finset (TwoCapEdge G S)) :
    b∈twoCapExtendMatching G S a b M ↔ none∈M := by
  simp [twoCapExtendMatching,port_not_inside G S b hb]

omit [Fintype V] in
theorem twoCapCurrent_inside (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (f:TwoCapEdge G S→ZMod 5) (e:{e:E // e∈insideEdges G S}) :
    twoCapExtendCurrent G S a b f e.val=f (some e) := by
  simp [twoCapExtendCurrent,e.property]

omit [Fintype V] in
theorem twoCapCurrent_port_left (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (ha:Crosses G S a) (f:TwoCapEdge G S→ZMod 5) :
    twoCapExtendCurrent G S a b f a=orientPort G S a (f none) := by
  simp [twoCapExtendCurrent,port_not_inside G S a ha]

omit [Fintype V] in
theorem twoCapCurrent_port_right (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (hab:a≠b) (hb:Crosses G S b) (f:TwoCapEdge G S→ZMod 5) :
    twoCapExtendCurrent G S a b f b=orientPort G S b (-f none) := by
  simp [twoCapExtendCurrent,port_not_inside G S b hb,Ne.symm hab]

omit [Fintype V] in
theorem twoCap_side_sum {A:Type*} [AddCommMonoid A] (G:CubicMultiGraph V E)
    (S:Finset V) (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (f:E→A) (h0:∀e,e∉insideEdges G S→e≠a→e≠b→f e=0) :
    (∑e,f e)=f a+f b+∑e:{e:E // e∈insideEdges G S},f e.val := by
  let T := insideEdges G S
  have hdis : Disjoint ({a,b}:Finset E) T := by
    apply Finset.disjoint_left.mpr
    intro e he ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact port_not_inside G S _ ha ht
    · exact port_not_inside G S _ hb ht
  have he : (∑e:T,f e.val)=∑e∈T,f e := by
    let emb : T↪E := ⟨Subtype.val,Subtype.val_injective⟩
    have hm : (Finset.univ:Finset T).map emb=T := by
      ext e
      simp only [Finset.mem_map,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨x,rfl⟩
        exact x.property
      · intro he
        exact ⟨⟨e,he⟩,rfl⟩
    calc
      _ = ∑e∈(Finset.univ:Finset T).map emb,f e := by rw [Finset.sum_map]; rfl
      _ = _ := by rw [hm]
  rw [he]
  calc
    _ = ∑e∈({a,b}:Finset E)∪T,f e := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at he
      exact h0 e he.2 he.1.1 he.1.2
    _ = _ := by rw [Finset.sum_union hdis,Finset.sum_insert (by simpa using hab),Finset.sum_singleton]

end NextRiemannChallenge.CampaignXXVIIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] in
theorem twoCap_matching_restrict_count (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (hne:portInside G S a ha≠portInside G S b hb)
    (M:Finset (TwoCapEdge G S)) (v:TwoCapVertex S) :
    ((twoCapExtendMatching G S a b M).filter (fun e=>Incident G e v.val)).card =
      (M.filter (fun e=>Incident (twoCutCap G S a b hab ha hb hcut hne) e v)).card := by
  classical
  let H := twoCutCap G S a b hab ha hb hcut hne
  let T := twoCapExtendMatching G S a b M
  let f (e:E) : ℕ := if e∈T ∧ Incident G e v.val then 1 else 0
  have h0 (e:E) (he:e∉insideEdges G S) (hea:e≠a) (heb:e≠b) : f e=0 := by
    simp [f,T,twoCapExtendMatching,he,hea,heb]
  have h1 : (T.filter (fun e=>Incident G e v.val)).card = ∑e,f e := by
    rw [Finset.card_filter]
    symm
    rw [←Finset.sum_filter]
    have he : (Finset.univ.filter fun e=>e∈T ∧ Incident G e v.val)=T.filter (fun e=>Incident G e v.val) := by
      ext; simp
    rw [he]
    simp
  -- The left and right cut ports jointly reproduce exactly the fresh-edge term.
  have hport : f a + f b = (if none∈M ∧ Incident H none v then 1 else 0) := by
    have ha' : a∈T ↔ none∈M := twoCapMatching_port_left G S a b ha M
    have hb' : b∈T ↔ none∈M := twoCapMatching_port_right G S a b hb M
    have hi : Incident H none v ↔ portInside G S a ha=v ∨ portInside G S b hb=v := Iff.rfl
    by_cases hm:none∈M
    · by_cases hx:portInside G S a ha=v <;> by_cases hy:portInside G S b hb=v
      · exact (hne (hx.trans hy.symm)).elim
      · simp [f,ha',hb',hm,hi,hx,hy,←portInside_eq_iff G S a ha v,←portInside_eq_iff G S b hb v]
      · simp [f,ha',hb',hm,hi,hx,hy,←portInside_eq_iff G S a ha v,←portInside_eq_iff G S b hb v]
      · simp [f,ha',hb',hm,hi,hx,hy,←portInside_eq_iff G S a ha v,←portInside_eq_iff G S b hb v]
    · simp [f,ha',hb',hm]
  have hinter (e:{e:E // e∈insideEdges G S}) :
      f e.val=(if some e∈M ∧ Incident H (some e) v then 1 else 0) := by
    have he : Incident H (some e) v ↔ Incident G e.val v.val := by
      change ((⟨G.src e.val,(insideEndpoints G S e).1⟩:TwoCapVertex S)=v ∨
        (⟨G.tgt e.val,(insideEndpoints G S e).2⟩:TwoCapVertex S)=v) ↔ _
      simp [Subtype.ext_iff,Incident]
    simp [f,T,twoCapMatching_inside,he]
  change (T.filter _).card=(M.filter (fun e=>Incident H e v)).card
  rw [h1,twoCap_side_sum G S a b hab ha hb f h0,hport]
  simp_rw [hinter]
  rw [←Fintype.sum_option (fun e : TwoCapEdge G S => if e∈M ∧ Incident H e v then (1:ℕ) else 0)]
  rw [Finset.card_filter]
  rw [←Finset.sum_filter]
  have he : (Finset.univ.filter fun e=>e∈M ∧ Incident H e v)=M.filter (fun e=>Incident H e v) := by
    ext; simp
  rw [he]
  simp

omit [Fintype V] in
theorem twoCap_flow_term_sum (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (hne:portInside G S a ha≠portInside G S b hb)
    (f:TwoCapEdge G S→ZMod 5) (v:TwoCapVertex S) :
    (∑e, ((if G.src e=v.val then twoCapExtendCurrent G S a b f e else 0)-
      (if G.tgt e=v.val then twoCapExtendCurrent G S a b f e else 0)))=
      ∑ e, ((if (twoCutCap G S a b hab ha hb hcut hne).src e=v then f e else 0)-
      (if (twoCutCap G S a b hab ha hb hcut hne).tgt e=v then f e else 0)) := by
  classical
  let H := twoCutCap G S a b hab ha hb hcut hne
  let q (e:E) := ((if G.src e=v.val then twoCapExtendCurrent G S a b f e else 0)-
      (if G.tgt e=v.val then twoCapExtendCurrent G S a b f e else 0))
  have h0 (e:E) (he:e∉insideEdges G S) (hea:e≠a) (heb:e≠b) : q e=0 := by
    simp [q,twoCapExtendCurrent,he,hea,heb]
  change (∑e,q e)=∑e, ((if H.src e=v then f e else 0)-(if H.tgt e=v then f e else 0))
  rw [twoCap_side_sum G S a b hab ha hb q h0,Fintype.sum_option]
  have hport : q a+q b=((if H.src none=v then f none else 0)-(if H.tgt none=v then f none else 0)) := by
    dsimp [q]
    rw [twoCapCurrent_port_left G S a b ha,twoCapCurrent_port_right G S a b hab hb,
      orientPort_term G S a ha v,orientPort_term G S b hb v]
    change (if portInside G S a ha=v then f none else 0)+(if portInside G S b hb=v then -f none else 0)=
      (if portInside G S a ha=v then f none else 0)-(if portInside G S b hb=v then f none else 0)
    split_ifs <;> ring
  rw [hport]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hs : H.src (some e)=v ↔ G.src e.val=v.val := Subtype.ext_iff
  have ht : H.tgt (some e)=v ↔ G.tgt e.val=v.val := Subtype.ext_iff
  simp [q,twoCapCurrent_inside,hs,ht]

omit [Fintype V] in
theorem twoCapWitness_to_side (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (hne:portInside G S a ha≠portInside G S b hb)
    (I:Finset (Fin 6)) (M:Fin 6→Finset (TwoCapEdge G S)) (f:Fin 6→TwoCapEdge G S→ZMod 5)
    (hm:BFCover (twoCutCap G S a b hab ha hb hcut hne) M)
    (hf:∀ i, ComplementSupported (twoCutCap G S a b hab ha hb hcut hne) (M i) (f i))
    (hi:∀ i,i∉I→f i=0)
    (hn:∀e,(∑i,f i e)≠0) :
    CutSideWitness G S I (fun i=>twoCapExtendMatching G S a b (M i))
      (fun i=>twoCapExtendCurrent G S a b (f i)) := by
  classical
  have hcases (e:E) (he:TouchesSide G S e) : e∈insideEdges G S ∨ e=a ∨ e=b := by
    rcases touches_inside_or_cross G S e he with h|h
    · exact Or.inl h
    · right
      have hh : e∈cutEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [hcut] at hh
      simpa using hh
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i v hv
    rw [twoCap_matching_restrict_count G S a b hab ha hb hcut hne (M i) ⟨v,hv⟩]
    exact hm.1 i ⟨v,hv⟩
  · intro e he
    rcases hcases e he with h|hea|heb
    · have heq : (Finset.univ.filter fun i=>e∈twoCapExtendMatching G S a b (M i)) =
          Finset.univ.filter (fun i=>some ⟨e,h⟩∈M i) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact twoCapMatching_inside G S a b (M i) ⟨e,h⟩
      rw [heq]; exact hm.2 _
    · subst e
      have heq : (Finset.univ.filter fun i=>a∈twoCapExtendMatching G S a b (M i)) =
          Finset.univ.filter (fun i=>none∈M i) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact twoCapMatching_port_left G S a b ha (M i)
      rw [heq]; exact hm.2 none
    · subst e
      have heq : (Finset.univ.filter fun i=>b∈twoCapExtendMatching G S a b (M i)) =
          Finset.univ.filter (fun i=>none∈M i) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact twoCapMatching_port_right G S a b hb (M i)
      rw [heq]; exact hm.2 none
  · intro i v hv
    rw [twoCap_flow_term_sum G S a b hab ha hb hcut hne (f i) ⟨v,hv⟩]
    exact (hf i).1 ⟨v,hv⟩
  · intro i e he heM
    rcases hcases e he with h|hea|heb
    · have hh := (hf i).2 (some ⟨e,h⟩) ((twoCapMatching_inside G S a b (M i) ⟨e,h⟩).mp heM)
      exact (twoCapCurrent_inside G S a b (f i) ⟨e,h⟩).trans hh
    · subst e
      change twoCapExtendCurrent G S a b (f i) a=0
      rw [twoCapCurrent_port_left G S a b ha]
      have hh := (hf i).2 none ((twoCapMatching_port_left G S a b ha _).mp heM)
      simp [orientPort,hh]
    · subst e
      change twoCapExtendCurrent G S a b (f i) b=0
      rw [twoCapCurrent_port_right G S a b hab hb]
      have hh := (hf i).2 none ((twoCapMatching_port_right G S a b hb _).mp heM)
      simp [orientPort,hh]
  · intro i e h _
    simp [hi i h,twoCapExtendCurrent,orientPort]
  · intro e he
    rcases hcases e he with h|hea|heb
    · simp_rw [twoCapCurrent_inside G S a b _ ⟨e,h⟩]
      exact hn (some ⟨e,h⟩)
    · subst e
      simp_rw [twoCapCurrent_port_left G S a b ha]
      by_cases hs:G.src a∈S
      · simpa [orientPort,hs] using hn none
      · simpa [orientPort,hs,Finset.sum_neg_distrib] using hn none
    · subst e
      simp_rw [twoCapCurrent_port_right G S a b hab hb]
      by_cases hs:G.src b∈S
      · simpa [orientPort,hs,Finset.sum_neg_distrib] using hn none
      · simpa [orientPort,hs] using hn none

end NextRiemannChallenge.CampaignXXVIIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def twoCutCapOfBridge (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (hab:a≠b) (hcut:cutEdges G S={a,b}) (hbridge:Bridgeless G) :
    CubicMultiGraph (TwoCapVertex S) (TwoCapEdge G S) :=
  let ha : Crosses G S a := (Finset.mem_filter.mp (hcut.symm ▸ Finset.mem_insert_self _ _)).2
  let hb : Crosses G S b := (Finset.mem_filter.mp (hcut.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  twoCutCap G S a b hab ha hb hcut (twoCut_distinct_inside G S hab ha hb hcut hbridge)

omit [Fintype V] in
theorem twoCutCapOfBridge_bridgeless (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (hab:a≠b) (hcut:cutEdges G S={a,b}) (hbridge:Bridgeless G) :
    Bridgeless (twoCutCapOfBridge G S a b hab hcut hbridge) := by
  unfold twoCutCapOfBridge
  exact twoCutCap_bridgeless G S a b hab _ _ hcut _ hbridge

theorem twoCutPorts_matching_align {A B:Type*} [DecidableEq A] [DecidableEq B]
    (a:A) (b:B) (M:Fin 6→Finset A) (N:Fin 6→Finset B)
    (hM:(Finset.univ.filter fun i=>a∈M i).card=2)
    (hN:(Finset.univ.filter fun i=>b∈N i).card=2) :
    ∃ π:Equiv.Perm (Fin 6), ∀ i, a∈M i ↔ b∈N (π i) := by
  let p (i:Fin 6) := decide (a∈M i)
  let q (i:Fin 6) := decide (b∈N i)
  have hc (z:Bool) : (Finset.univ.filter fun i=>p i=z).card=
      (Finset.univ.filter fun i=>q i=z).card := by
    cases z
    · have hmp := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i=>a∈M i)
      have hnp := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i=>b∈N i)
      simp only [p,q,decide_eq_false_iff_not]
      rw [hM] at hmp
      rw [hN] at hnp
      norm_num at hmp hnp
      omega
    · simpa [p,q] using hM.trans hN.symm
  obtain ⟨π,hπ⟩ := equalFiberCounts_align p q hc
  refine ⟨π,fun i=>?_⟩
  have hh := hπ i
  constructor
  · intro h
    have h' : p i=true := by simp [p,h]
    have he : q (π i)=true := hh.trans h'
    simpa [q] using he
  · intro h
    have h' : q (π i)=true := by simp [q,h]
    have he : p i=true := hh.symm.trans h'
    simpa [p] using he

omit [DecidableEq E] in
theorem orientPort_compl_neg (G:CubicMultiGraph V E) (S:Finset V) (e:E) (z:ZMod 5) :
    orientPort G S e z=orientPort G (Finset.univ\S) e (-z) := by
  by_cases h:G.src e∈S <;> simp [orientPort,h]

/-- Conditional native two-cap gluing. The cap edge is oriented from the
inside endpoint of port a to the inside endpoint of port b on BOTH sides.
Thus the port currents must be negatives of one another across the cut. -/
theorem twoCutCaps_glue (G:CubicMultiGraph V E) (S:Finset V) (a b:E)
    (hab:a≠b) (hcut:cutEdges G S={a,b}) (hbridge:Bridgeless G)
    (I:Finset (Fin 6)) {k:ℕ} (hI:I.card≤k)
    (M:Fin 6→Finset (TwoCapEdge G S)) (f:Fin 6→TwoCapEdge G S→ZMod 5)
    (N:Fin 6→Finset (TwoCapEdge G (Finset.univ\S))) (g:Fin 6→TwoCapEdge G (Finset.univ\S)→ZMod 5)
    (hM:BFCover (twoCutCapOfBridge G S a b hab hcut hbridge) M)
    (hN:BFCover (twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge) N)
    (hf:∀ i, ComplementSupported (twoCutCapOfBridge G S a b hab hcut hbridge) (M i) (f i))
    (hg:∀ i, ComplementSupported (twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge) (N i) (g i))
    (hfi:∀ i,i∉I→f i=0) (hgi:∀ i,i∉I→g i=0)
    (hnf:∀ e,(∑i,f i e)≠0) (hng:∀ e,(∑i,g i e)≠0)
    (hmatch:∀i, none∈M i ↔ none∈N i)
    (hcur:∀i, f i none = -g i none) :
    ActiveComplementWitness G k := by
  classical
  let R := Finset.univ\S
  have hcutR : cutEdges G R={a,b} := by simp [R,cutEdges_complement,hcut]
  have ha : Crosses G S a := (Finset.mem_filter.mp (hcut.symm ▸ Finset.mem_insert_self _ _)).2
  have hb : Crosses G S b := (Finset.mem_filter.mp (hcut.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have haR : Crosses G R a := (Finset.mem_filter.mp (hcutR.symm ▸ Finset.mem_insert_self _ _)).2
  have hbR : Crosses G R b := (Finset.mem_filter.mp (hcutR.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hne := twoCut_distinct_inside G S hab ha hb hcut hbridge
  have hneR := twoCut_distinct_inside G R hab haR hbR hcutR hbridge
  apply compatible_cut_gluing G S I hI
    (fun i=>twoCapExtendMatching G S a b (M i))
    (fun i=>twoCapExtendMatching G R a b (N i))
    (fun i=>twoCapExtendCurrent G S a b (f i))
    (fun i=>twoCapExtendCurrent G R a b (g i))
    (twoCapWitness_to_side G S a b hab ha hb hcut hne I M f hM hf hfi hnf)
    (twoCapWitness_to_side G R a b hab haR hbR hcutR hneR I N g hN hg hgi hng)
  · intro i e he
    have hh : e∈cutEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    rw [hcut] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h|h
    · subst e
      exact (twoCapMatching_port_left G S a b ha _).trans
        ((hmatch i).trans (twoCapMatching_port_left G R a b haR _).symm)
    · subst e
      exact (twoCapMatching_port_right G S a b hb _).trans
        ((hmatch i).trans (twoCapMatching_port_right G R a b hbR _).symm)
  · intro i e he
    have hh : e∈cutEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    rw [hcut] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h|h
    · subst e
      change twoCapExtendCurrent G S a b (f i) a=twoCapExtendCurrent G R a b (g i) a
      rw [twoCapCurrent_port_left G S a b ha,twoCapCurrent_port_left G R a b haR,
        orientPort_compl_neg G S a, hcur i, neg_neg]
    · subst e
      change twoCapExtendCurrent G S a b (f i) b=twoCapExtendCurrent G R a b (g i) b
      rw [twoCapCurrent_port_right G S a b hab hb,twoCapCurrent_port_right G R a b hab hbR,
        orientPort_compl_neg G S b, hcur i, neg_neg]

end NextRiemannChallenge.CampaignXXVIIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def twoCapRestrictMatching (G:CubicMultiGraph V E) (S:Finset V) (a:E) (M:Finset E) :
    Finset (TwoCapEdge G S) :=
  @Finset.filter _ (fun e=>e.elim (a∈M) (fun z=>z.val∈M))
    (fun e=>by cases e <;> dsimp <;> infer_instance) Finset.univ

def twoCapRestrictCurrent (G:CubicMultiGraph V E) (S:Finset V) (a:E) (f:E→ZMod 5) :
    TwoCapEdge G S→ZMod 5 :=
  fun e=>e.elim (outward G S f a) (fun z=>f z.val)

omit [Fintype V] [DecidableEq E] in
theorem orientPort_recovers (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) (f:E→ZMod 5) :
    orientPort G S e (outward G S f e)=f e := by
  rcases he with ⟨hs,ht⟩|⟨ht,hs⟩ <;> simp [orientPort,outward,hs,ht]

omit [Fintype V] in
theorem twoCap_matching_extend_restrict (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (M:Finset E) (hm:IsPerfectMatching G M)
    (e:E) (he:TouchesSide G S e) :
    e∈twoCapExtendMatching G S a b (twoCapRestrictMatching G S a M) ↔ e∈M := by
  rcases touches_inside_or_cross G S e he with h|h
  · rw [twoCapMatching_inside G S a b _ ⟨e,h⟩]
    simp [twoCapRestrictMatching]
  · have hm' : e∈cutEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [hcut] at hm'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm'
    rcases hm' with h'|h'
    · subst e
      rw [twoCapMatching_port_left G S a b ha]
      simp [twoCapRestrictMatching]
    · subst e
      rw [twoCapMatching_port_right G S a b hb]
      simpa [twoCapRestrictMatching] using matching_twoCut_both_or_neither G S M hm hab hcut

omit [Fintype V] in
theorem twoCap_current_extend_restrict (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (ha:Crosses G S a) (hb:Crosses G S b)
    (hcut:cutEdges G S={a,b}) (f:E→ZMod 5) (hf:Flow G f)
    (e:E) (he:TouchesSide G S e) :
    twoCapExtendCurrent G S a b (twoCapRestrictCurrent G S a f) e=f e := by
  rcases touches_inside_or_cross G S e he with h|h
  · rw [twoCapCurrent_inside G S a b _ ⟨e,h⟩]
    rfl
  · have hm' : e∈cutEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [hcut] at hm'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm'
    rcases hm' with h'|h'
    · subst e
      rw [twoCapCurrent_port_left G S a b ha]
      exact orientPort_recovers G S a ha f
    · subst e
      rw [twoCapCurrent_port_right G S a b hab hb]
      change orientPort G S b (-outward G S f a)=f b
      rw [twoCut_signed_opposite G S f hf hab hcut,neg_neg]
      exact orientPort_recovers G S b hb f

omit [Fintype V] in
/-- Restriction is the converse of the conditional extension on the
actual cubic two-cut cap. It preserves all matching, flow and active-row
budgets, including the freshly restored cut edge. -/
theorem activeComplementWitness_twoCap_restrict (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (hcut:cutEdges G S={a,b}) (hbridge:Bridgeless G) {k:ℕ}
    (h:ActiveComplementWitness G k) :
    ActiveComplementWitness (twoCutCapOfBridge G S a b hab hcut hbridge) k := by
  classical
  obtain ⟨M,f,hM,hf,hk,hNZ⟩ := h
  have ha:Crosses G S a := (Finset.mem_filter.mp (hcut.symm ▸ Finset.mem_insert_self _ _)).2
  have hb:Crosses G S b := (Finset.mem_filter.mp (hcut.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hne := twoCut_distinct_inside G S hab ha hb hcut hbridge
  let H := twoCutCap G S a b hab ha hb hcut hne
  let N (i:Fin 6) := twoCapRestrictMatching G S a (M i)
  let g (i:Fin 6) := twoCapRestrictCurrent G S a (f i)
  have ht (e:E) (v:TwoCapVertex S) (he:Incident G e v.val) : TouchesSide G S e := by
    rcases he with h|h
    · exact Or.inl (h.symm ▸ v.property)
    · exact Or.inr (h.symm ▸ v.property)
  have hcov : BFCover H N := by
    constructor
    · intro i v
      rw [←twoCap_matching_restrict_count G S a b hab ha hb hcut hne (N i) v]
      have heq : (twoCapExtendMatching G S a b (N i)).filter (fun e=>Incident G e v.val) =
          (M i).filter (fun e=>Incident G e v.val) := by
        ext e
        simp only [Finset.mem_filter]
        by_cases he:Incident G e v.val
        · simp only [he,and_true]
          exact twoCap_matching_extend_restrict G S a b hab ha hb hcut (M i) (hM.1 i) e (ht e v he)
        · simp [he]
      rw [heq]
      exact hM.1 i v.val
    · intro e
      cases e with
      | none => simpa [N,twoCapRestrictMatching] using hM.2 a
      | some e => simpa [N,twoCapRestrictMatching] using hM.2 e.val
  have hflow : ∀i, ComplementSupported H (N i) (g i) := by
    intro i
    constructor
    · intro v
      rw [←twoCap_flow_term_sum G S a b hab ha hb hcut hne (g i) v]
      calc
        _ = ∑ e, ((if G.src e=v.val then f i e else 0)-(if G.tgt e=v.val then f i e else 0)) := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he:Incident G e v.val
          · exact congrArg (fun t:ZMod 5=>(if G.src e=v.val then t else 0)-(if G.tgt e=v.val then t else 0))
              (twoCap_current_extend_restrict G S a b hab ha hb hcut (f i) (hf i).1 e (ht e v he))
          · simp only [Incident,not_or] at he
            simp [he.1,he.2]
        _ = 0 := (hf i).1 v.val
    · intro e hem
      cases e with
      | none =>
        have he : a∈M i := by simpa [N,twoCapRestrictMatching] using hem
        have hz := (hf i).2 a he
        simp [g,twoCapRestrictCurrent,outward,hz]
      | some e =>
        have he : e.val∈M i := by simpa [N,twoCapRestrictMatching] using hem
        exact (hf i).2 e.val he
  change ActiveComplementWitness H k
  apply (activeComplementWitness_iff_nonvanishing H k).mpr
  refine ⟨N,g,hcov,hflow,?_,?_⟩
  · have hs : (Finset.univ.filter fun i=>g i≠0) ⊆ Finset.univ.filter (fun i=>f i≠0) := by
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      intro h0
      apply hi
      funext e
      cases e <;> simp [g,twoCapRestrictCurrent,outward,h0]
    exact (Finset.card_le_card hs).trans hk
  · intro e
    cases e with
    | none =>
      rcases ha with ⟨hs,ht'⟩|⟨ht',hs⟩
      · simpa [g,twoCapRestrictCurrent,outward,hs,ht'] using hNZ.2 a
      · simpa [g,twoCapRestrictCurrent,outward,hs,ht',Finset.sum_neg_distrib] using hNZ.2 a
    | some e => exact hNZ.2 e.val

end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Transport the full actual star at the source endpoint of the left fresh
edge to the target endpoint of the right fresh edge. This forces the
correct negated current signature, preserving the active row budget. -/
theorem twoCut_bipartiteTaitCap_glue (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (hcut:cutEdges G S={a,b}) (hbridge:Bridgeless G) {k:ℕ}
    (β:TwoCapVertex (Finset.univ\S)→Bool)
    (hβ:∀e, β ((twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge).src e) ≠
      β ((twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge).tgt e))
    (c:TwoCapEdge G (Finset.univ\S)→Fin 3)
    (hc:StarTait (twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge) c)
    (h:ActiveComplementWitness (twoCutCapOfBridge G S a b hab hcut hbridge) k) :
    ActiveComplementWitness G k := by
  classical
  let R := Finset.univ\S
  have hcutR : cutEdges G R={a,b} := by rwa [cutEdges_complement]
  let HL := twoCutCapOfBridge G S a b hab hcut hbridge
  let HR := twoCutCapOfBridge G R a b hab hcutR hbridge
  let x := HL.src none
  let y := HR.tgt none
  obtain ⟨M,f,hM,hf,hk,hn⟩ := h
  let I : Finset (Fin 6) := Finset.univ.filter fun i=>f i≠0
  have hI : ∀ i,i∉I→f i=0 := by
    intro i hi
    simpa [I] using hi
  have hcard : Fintype.card {e:TwoCapEdge G S // Incident HL e x}=3 := by
    rw [Fintype.card_subtype]
    exact HL.degree x
  let p0 : Fin 3 ≃ {e:TwoCapEdge G S // Incident HL e x} :=
    Fintype.equivOfCardEq (by simpa using hcard.symm)
  let z : {e:TwoCapEdge G S // Incident HL e x} := ⟨none,Or.inl rfl⟩
  let p : Fin 3 ≃ {e:TwoCapEdge G S // Incident HL e x} :=
    (Equiv.swap (c none) (p0.symm z)).trans p0
  have hp : p (c none)=z := by simp [p]
  obtain ⟨N,g,hN,hg,hgI,hng,hm,hcur⟩ :=
    bipartite_replicate_actual_star HL x p M f I hM hf hI hn.2 HR y β hβ c hc
  apply twoCutCaps_glue G S a b hab hcut hbridge I hk M f N g hM hN hf hg hI hgI hn.2 hng.2
  · intro i
    have he := hm i none
    rw [hp] at he
    exact he.symm
  · intro i
    have he := hcur i none (Or.inr rfl)
    rw [hp] at he
    change outwardAtVertex HR y (g i) none=outwardAtVertex HL x (f i) none at he
    have hL : HL.tgt none≠x := (HL.loopless none).symm
    have hR : HR.src none≠y := HR.loopless none
    simp [outwardAtVertex,x,y,hL,hR] at he
    exact he.symm

theorem twoCut_bipartiteTaitCap_iff (G:CubicMultiGraph V E) (S:Finset V)
    (a b:E) (hab:a≠b) (hcut:cutEdges G S={a,b}) (hbridge:Bridgeless G) {k:ℕ}
    (β:TwoCapVertex (Finset.univ\S)→Bool)
    (hβ:∀e, β ((twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge).src e) ≠
      β ((twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge).tgt e))
    (c:TwoCapEdge G (Finset.univ\S)→Fin 3)
    (hc:StarTait (twoCutCapOfBridge G (Finset.univ\S) a b hab (by rwa [cutEdges_complement]) hbridge) c) :
    ActiveComplementWitness G k ↔ ActiveComplementWitness (twoCutCapOfBridge G S a b hab hcut hbridge) k :=
  ⟨activeComplementWitness_twoCap_restrict G S a b hab hcut hbridge,
    twoCut_bipartiteTaitCap_glue G S a b hab hcut hbridge β hβ c hc⟩

end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators

universe u v

/-- Integer Kirchhoff law, independent of the modulus-five flow law. -/
def IntegerFlow {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) (f : E → ℤ) : Prop :=
  ∀ v, ∑ e, ((if G.src e=v then f e else 0) - (if G.tgt e=v then f e else 0)) = 0

/-- A full oriented complement, not an arbitrary current supported on it:
every edge off the matching is used with coefficient +1 or −1. -/
def IntegerComplementOrientation {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CubicMultiGraph V E)
    (M : Finset E) (f : E → ℤ) : Prop :=
  IntegerFlow G f ∧ ∀ e, if e∈M then f e=0 else (f e=1 ∨ f e=(-1))

/-- An oriented six-cycle quadruple cover on the ACTUAL six complementary
2-factors of a specified Berge–Fulkerson cover. Aggregate signed flow is
zero on every edge, so exactly two of its four traversals go each way. -/
def IsO6C4C {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E) : Prop :=
  BFCover G Ms ∧ ∃ fs : Fin 6 → E → ℤ,
    (∀ i, IntegerComplementOrientation G (Ms i) (fs i)) ∧
    (∀ e, ∑ i, fs i e=0)

def FixedActiveComplementWitness {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CubicMultiGraph V E)
    (Ms : Fin 6 → Finset E) (k : ℕ) : Prop :=
  BFCover G Ms ∧ ∃ fs : Fin 6 → E → ZMod 5,
    (∀ i, ComplementSupported G (Ms i) (fs i)) ∧
    ((Finset.univ.filter fun i => fs i ≠ 0).card ≤ k) ∧
    NowhereZeroFlow G (fun e => ∑ i, fs i e)

theorem fixedActiveTwo_disjoint {V : Type u} {E : Type v}
    [Fintype E] [Nonempty V] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E)
    (h : FixedActiveComplementWitness G Ms 2) :
    ∃ i j : Fin 6, Disjoint (Ms i) (Ms j) := by
  classical
  obtain ⟨hcover,fs,hfs,hcard,hz⟩ := h
  let A : Finset (Fin 6) := Finset.univ.filter fun i => fs i≠0
  have hnon (e : E) : ∃ i ∈ A, e ∉ Ms i := by
    by_contra! hn
    apply hz.2 e
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈A
    · exact (hfs i).2 e (hn i hi)
    · have he : fs i=0 := by simpa [A] using hi
      simp [he]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := (hcover.1 0) v
  obtain ⟨e,he⟩ : ((Ms 0).filter (fun e=>Incident G e v)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i,hi,_⟩ := hnon e
  have hmi := (hcover.1 i) v
  obtain ⟨f,hf⟩ : ((Ms i).filter (fun e=>Incident G e v)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨j,hj,hjout⟩ := hnon f
  have hij : i≠j := fun heq => hjout (heq ▸ (Finset.mem_filter.mp hf).1)
  have hsub : {i,j} ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hi
    · exact hj
  have hA : A={i,j} := (Finset.eq_of_subset_of_card_le hsub (by
    change A.card≤2 at hcard
    simpa [hij] using hcard)).symm
  refine ⟨i,j,Finset.disjoint_left.mpr ?_⟩
  intro e hei hej
  obtain ⟨l,hl,hout⟩ := hnon e
  rw [hA] at hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact hout hei
  · exact hout hej

theorem badFlowerIntFlow_local_eq (f : Fin 42 → ℤ) (v : Fin 28) :
    (∑ e ∈ badFlowerIncidence v,
      ((if badFlowerGraph.src e = v then f e else 0) -
        (if badFlowerGraph.tgt e = v then f e else 0))) =
      ∑ e : Fin 42, ((if badFlowerGraph.src e = v then f e else 0) -
        (if badFlowerGraph.tgt e = v then f e else 0)) := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  rw [← badFlowerIncidence_eq] at he
  have hn : ¬ Incident badFlowerGraph e v := fun h =>
    he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  simp [show badFlowerGraph.src e ≠ v from fun h => hn (Or.inl h),
    show badFlowerGraph.tgt e ≠ v from fun h => hn (Or.inr h)]

def badFlowerO6Flow (i : Fin 6) (e : Fin 42) : ℤ :=
  (([[0,-1,1,1,-1,-1,0,0,1,0,1,-1,1,0,-1,-1,1,0,0,1,-1,-1,0,1,-1,1,0,1,0,-1,0,1,-1,1,-1,0,1,0,-1,0,-1,1],[1,0,-1,0,1,1,-1,-1,0,-1,0,1,-1,1,0,0,-1,1,-1,0,1,0,1,-1,-1,1,0,0,-1,1,-1,0,1,0,1,-1,-1,1,0,0,-1,1],[-1,1,0,0,-1,1,0,-1,1,-1,0,1,-1,1,0,1,0,-1,0,1,-1,1,-1,0,1,0,-1,0,-1,1,1,-1,0,-1,0,1,0,-1,1,1,0,-1],[1,0,-1,1,0,-1,1,0,-1,0,1,-1,1,0,-1,0,-1,1,1,-1,0,-1,0,1,0,-1,1,-1,1,0,-1,0,1,0,1,-1,-1,1,0,1,0,-1],[0,-1,1,-1,1,0,-1,1,0,1,-1,0,0,-1,1,-1,1,0,-1,0,1,1,-1,0,0,-1,1,1,0,-1,1,-1,0,-1,0,1,0,-1,1,-1,1,0],[-1,1,0,-1,0,0,1,1,-1,1,-1,0,0,-1,1,1,0,-1,1,-1,0,0,1,-1,1,0,-1,-1,1,0,0,1,-1,1,-1,0,1,0,-1,-1,1,0]] : List (List ℤ)).getD i.val []).getD e.val 0

theorem badFlowerO6Support (i : Fin 6) :
    IntegerComplementOrientation badFlowerGraph (badFlowerCover i) (badFlowerO6Flow i) := by
  constructor
  · intro v
    rw [← badFlowerIntFlow_local_eq]
    fin_cases i <;> fin_cases v <;> decide
  · fin_cases i <;> intro e <;> fin_cases e <;> decide

theorem badFlowerO6Balance : ∀ e : Fin 42, (∑ i : Fin 6, badFlowerO6Flow i e)=0 := by
  intro e
  fin_cases e <;> decide

theorem badFlower_isO6C4C : IsO6C4C badFlowerGraph badFlowerCover :=
  ⟨badFlowerBF,badFlowerO6Flow,badFlowerO6Support,badFlowerO6Balance⟩

theorem badFlower_noFixedActiveThree :
    ¬ FixedActiveComplementWitness badFlowerGraph badFlowerCover 3 := by
  rintro ⟨_,fs,hfs,ha,hflow,hnz⟩
  exact badFlower_fixedCover_noThree fs hfs ha hnz

/-- A single specified cover is orientable as an integer balanced six-cycle
quadruple-cover, yet does not support the three-active modulus-five law.
This is fixed-cover separation, not graph-wide logical independence. -/
theorem badFlower_o6_not_activeThree :
    IsO6C4C badFlowerGraph badFlowerCover ∧
      ¬ FixedActiveComplementWitness badFlowerGraph badFlowerCover 3 :=
  ⟨badFlower_isO6C4C,badFlower_noFixedActiveThree⟩

end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators

def o6ConverseGraph : CubicMultiGraph (Fin 8) (Fin 12) where
  src := ![0,0,0,1,1,2,2,3,3,4,4,5]
  tgt := ![1,6,7,2,4,3,7,5,6,5,6,7]
  loopless := by decide
  degree := by decide
def o6ConverseCover : Fin 6 → Finset (Fin 12) := ![{0,5,10,11},{0,6,7,10},{1,4,5,11},{1,4,6,7},{2,3,8,9},{2,3,8,9}]
theorem o6ConverseBF : BFCover o6ConverseGraph o6ConverseCover := by
  unfold BFCover IsPerfectMatching Incident
  decide
theorem o6ConverseBridgeless : Bridgeless o6ConverseGraph := bfCover_bridgeless _ _ o6ConverseBF
def o6ConverseFlow : Fin 6 → Fin 12 → ZMod 5 := ![![0,0,0,0,0,0,0,0,0,0,0,0],![0,1,4,4,1,4,0,0,4,1,0,1],![2,0,3,2,0,0,2,2,3,3,2,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0]]
theorem o6Converse_fixedActiveTwo : FixedActiveComplementWitness o6ConverseGraph o6ConverseCover 2 := by
  refine ⟨o6ConverseBF,o6ConverseFlow,?_,?_,?_⟩
  · unfold ComplementSupported Flow
    decide
  · decide
  · unfold NowhereZeroFlow Flow
    decide
theorem o6ConverseKirchhoff0 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (f 0 + f 1 + f 2) - (0) = 0 := by
  have hh := h (0:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change (((f 0)-0)+(((f 1)-0)+(((f 2)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseKirchhoff1 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (f 3 + f 4) - (f 0) = 0 := by
  have hh := h (1:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-(f 0))+((0-0)+((0-0)+(((f 3)-0)+(((f 4)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseKirchhoff2 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (f 5 + f 6) - (f 3) = 0 := by
  have hh := h (2:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-(f 3))+((0-0)+(((f 5)-0)+(((f 6)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseKirchhoff3 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (f 7 + f 8) - (f 5) = 0 := by
  have hh := h (3:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 5))+((0-0)+(((f 7)-0)+(((f 8)-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseKirchhoff4 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (f 9 + f 10) - (f 4) = 0 := by
  have hh := h (4:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 4))+((0-0)+((0-0)+((0-0)+((0-0)+(((f 9)-0)+(((f 10)-0)+((0-0)+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseKirchhoff5 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (f 11) - (f 7 + f 9) = 0 := by
  have hh := h (5:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 7))+((0-0)+((0-(f 9))+((0-0)+(((f 11)-0)+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseKirchhoff6 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (0) - (f 1 + f 8 + f 10) = 0 := by
  have hh := h (6:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-(f 1))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 8))+((0-0)+((0-(f 10))+((0-0)+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseKirchhoff7 (f : Fin 12 → ℤ) (h : IntegerFlow o6ConverseGraph f) :
    (0) - (f 2 + f 6 + f 11) = 0 := by
  have hh := h (7:Fin 8)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-(f 2))+((0-0)+((0-0)+((0-0)+((0-(f 6))+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 11))+(0))))))))))))) = 0 at hh
  omega
theorem o6ConverseRelation0 (f : Fin 12 → ℤ)
    (h : IntegerComplementOrientation o6ConverseGraph (o6ConverseCover 0) f) :
    f 1 + f 4 = 0 := by
  have z0 : f 0 = 0 := by
    have hz := h.2 (0:Fin 12)
    simpa only [ite_eq_left (show (0:Fin 12) ∈ o6ConverseCover 0 by decide)] using hz
  have z5 : f 5 = 0 := by
    have hz := h.2 (5:Fin 12)
    simpa only [ite_eq_left (show (5:Fin 12) ∈ o6ConverseCover 0 by decide)] using hz
  have z10 : f 10 = 0 := by
    have hz := h.2 (10:Fin 12)
    simpa only [ite_eq_left (show (10:Fin 12) ∈ o6ConverseCover 0 by decide)] using hz
  have z11 : f 11 = 0 := by
    have hz := h.2 (11:Fin 12)
    simpa only [ite_eq_left (show (11:Fin 12) ∈ o6ConverseCover 0 by decide)] using hz
  have h0 := o6ConverseKirchhoff0 f h.1
  have h1 := o6ConverseKirchhoff1 f h.1
  have h2 := o6ConverseKirchhoff2 f h.1
  have h3 := o6ConverseKirchhoff3 f h.1
  have h4 := o6ConverseKirchhoff4 f h.1
  have h5 := o6ConverseKirchhoff5 f h.1
  have h6 := o6ConverseKirchhoff6 f h.1
  have h7 := o6ConverseKirchhoff7 f h.1
  omega
theorem o6ConverseRelation1 (f : Fin 12 → ℤ)
    (h : IntegerComplementOrientation o6ConverseGraph (o6ConverseCover 1) f) :
    f 1 - f 4 = 0 := by
  have z0 : f 0 = 0 := by
    have hz := h.2 (0:Fin 12)
    simpa only [ite_eq_left (show (0:Fin 12) ∈ o6ConverseCover 1 by decide)] using hz
  have z6 : f 6 = 0 := by
    have hz := h.2 (6:Fin 12)
    simpa only [ite_eq_left (show (6:Fin 12) ∈ o6ConverseCover 1 by decide)] using hz
  have z7 : f 7 = 0 := by
    have hz := h.2 (7:Fin 12)
    simpa only [ite_eq_left (show (7:Fin 12) ∈ o6ConverseCover 1 by decide)] using hz
  have z10 : f 10 = 0 := by
    have hz := h.2 (10:Fin 12)
    simpa only [ite_eq_left (show (10:Fin 12) ∈ o6ConverseCover 1 by decide)] using hz
  have h0 := o6ConverseKirchhoff0 f h.1
  have h1 := o6ConverseKirchhoff1 f h.1
  have h2 := o6ConverseKirchhoff2 f h.1
  have h3 := o6ConverseKirchhoff3 f h.1
  have h4 := o6ConverseKirchhoff4 f h.1
  have h5 := o6ConverseKirchhoff5 f h.1
  have h6 := o6ConverseKirchhoff6 f h.1
  have h7 := o6ConverseKirchhoff7 f h.1
  omega
theorem o6ConverseRelation4 (f : Fin 12 → ℤ)
    (h : IntegerComplementOrientation o6ConverseGraph (o6ConverseCover 4) f) :
    f 1 + f 4 = 0 := by
  have z2 : f 2 = 0 := by
    have hz := h.2 (2:Fin 12)
    simpa only [ite_eq_left (show (2:Fin 12) ∈ o6ConverseCover 4 by decide)] using hz
  have z3 : f 3 = 0 := by
    have hz := h.2 (3:Fin 12)
    simpa only [ite_eq_left (show (3:Fin 12) ∈ o6ConverseCover 4 by decide)] using hz
  have z8 : f 8 = 0 := by
    have hz := h.2 (8:Fin 12)
    simpa only [ite_eq_left (show (8:Fin 12) ∈ o6ConverseCover 4 by decide)] using hz
  have z9 : f 9 = 0 := by
    have hz := h.2 (9:Fin 12)
    simpa only [ite_eq_left (show (9:Fin 12) ∈ o6ConverseCover 4 by decide)] using hz
  have h0 := o6ConverseKirchhoff0 f h.1
  have h1 := o6ConverseKirchhoff1 f h.1
  have h2 := o6ConverseKirchhoff2 f h.1
  have h3 := o6ConverseKirchhoff3 f h.1
  have h4 := o6ConverseKirchhoff4 f h.1
  have h5 := o6ConverseKirchhoff5 f h.1
  have h6 := o6ConverseKirchhoff6 f h.1
  have h7 := o6ConverseKirchhoff7 f h.1
  omega
theorem o6ConverseRelation5 (f : Fin 12 → ℤ)
    (h : IntegerComplementOrientation o6ConverseGraph (o6ConverseCover 5) f) :
    f 1 + f 4 = 0 := by
  have z2 : f 2 = 0 := by
    have hz := h.2 (2:Fin 12)
    simpa only [ite_eq_left (show (2:Fin 12) ∈ o6ConverseCover 5 by decide)] using hz
  have z3 : f 3 = 0 := by
    have hz := h.2 (3:Fin 12)
    simpa only [ite_eq_left (show (3:Fin 12) ∈ o6ConverseCover 5 by decide)] using hz
  have z8 : f 8 = 0 := by
    have hz := h.2 (8:Fin 12)
    simpa only [ite_eq_left (show (8:Fin 12) ∈ o6ConverseCover 5 by decide)] using hz
  have z9 : f 9 = 0 := by
    have hz := h.2 (9:Fin 12)
    simpa only [ite_eq_left (show (9:Fin 12) ∈ o6ConverseCover 5 by decide)] using hz
  have h0 := o6ConverseKirchhoff0 f h.1
  have h1 := o6ConverseKirchhoff1 f h.1
  have h2 := o6ConverseKirchhoff2 f h.1
  have h3 := o6ConverseKirchhoff3 f h.1
  have h4 := o6ConverseKirchhoff4 f h.1
  have h5 := o6ConverseKirchhoff5 f h.1
  have h6 := o6ConverseKirchhoff6 f h.1
  have h7 := o6ConverseKirchhoff7 f h.1
  omega

theorem o6Converse_notO6C4C : ¬ IsO6C4C o6ConverseGraph o6ConverseCover := by
  rintro ⟨_,fs,hfs,hbal⟩
  have h0 := o6ConverseRelation0 (fs 0) (hfs 0)
  have h1 := o6ConverseRelation1 (fs 1) (hfs 1)
  have h4 := o6ConverseRelation4 (fs 4) (hfs 4)
  have h5 := o6ConverseRelation5 (fs 5) (hfs 5)

  have z21 : fs 2 1 = 0 := by
    have hz := (hfs 2).2 (1:Fin 12)
    simpa only [ite_eq_left (show (1:Fin 12) ∈ o6ConverseCover 2 by decide)] using hz
  have z24 : fs 2 4 = 0 := by
    have hz := (hfs 2).2 (4:Fin 12)
    simpa only [ite_eq_left (show (4:Fin 12) ∈ o6ConverseCover 2 by decide)] using hz
  have z31 : fs 3 1 = 0 := by
    have hz := (hfs 3).2 (1:Fin 12)
    simpa only [ite_eq_left (show (1:Fin 12) ∈ o6ConverseCover 3 by decide)] using hz
  have z34 : fs 3 4 = 0 := by
    have hz := (hfs 3).2 (4:Fin 12)
    simpa only [ite_eq_left (show (4:Fin 12) ∈ o6ConverseCover 3 by decide)] using hz

  have hb1 := hbal (1:Fin 12)
  have hb4 := hbal (4:Fin 12)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hb1 hb4
  change fs 0 1 + (fs 1 1 + (fs 2 1 + (fs 3 1 + (fs 4 1 + (fs 5 1 + 0))))) = 0 at hb1
  change fs 0 4 + (fs 1 4 + (fs 2 4 + (fs 3 4 + (fs 4 4 + (fs 5 4 + 0))))) = 0 at hb4
  have hc : fs 1 1 = 1 ∨ fs 1 1 = (-1) := by
    have hh := (hfs 1).2 (1:Fin 12)
    simpa only [ite_eq_right (show (1:Fin 12) ∉ o6ConverseCover 1 by decide)] using hh
  rcases hc with hc|hc <;> omega

theorem activeTwo_not_o6 :
    FixedActiveComplementWitness o6ConverseGraph o6ConverseCover 2 ∧
      ¬ IsO6C4C o6ConverseGraph o6ConverseCover :=
  ⟨o6Converse_fixedActiveTwo,o6Converse_notO6C4C⟩

end NextRiemannChallenge.CampaignXXVIIIPhaseThree



namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators

def o6DistinctGraph : CubicMultiGraph (Fin 20) (Fin 30) where
  src := ![0,0,0,1,1,2,2,2,3,3,4,4,5,5,7,7,8,8,8,9,9,10,10,11,11,12,15,15,16,17]
  tgt := ![1,3,18,4,13,6,13,18,5,6,6,7,10,13,9,14,12,15,17,11,19,14,16,12,18,14,16,17,19,19]
  loopless := by decide
  degree := by decide
def o6DistinctCover : Fin 6 → Finset (Fin 30) := ![{0,6,8,10,14,16,21,24,27,28},{0,7,9,11,13,16,19,21,27,28},{1,3,5,13,14,17,22,24,25,29},{1,4,7,10,12,15,18,20,23,26},{2,3,6,9,12,15,18,20,23,26},{2,4,5,8,11,17,19,22,25,29}]
theorem o6DistinctBF : BFCover o6DistinctGraph o6DistinctCover := by
  unfold BFCover IsPerfectMatching Incident
  decide
theorem o6DistinctBridgeless : Bridgeless o6DistinctGraph := bfCover_bridgeless _ _ o6DistinctBF
def o6DistinctFlow : Fin 6 → Fin 30 → ZMod 5 := ![![0,0,0,1,4,0,0,0,0,0,0,1,4,1,0,1,0,1,4,4,1,0,4,4,0,4,1,0,0,4],![0,2,3,1,4,4,1,0,2,0,1,0,2,0,3,2,0,3,2,0,3,0,2,3,2,3,3,0,0,2],![4,0,1,0,4,0,1,4,2,3,2,3,2,0,0,3,3,0,2,2,3,2,0,2,0,0,2,3,2,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
theorem o6Distinct_fixedActiveThree : FixedActiveComplementWitness o6DistinctGraph o6DistinctCover 3 := by
  refine ⟨o6DistinctBF,o6DistinctFlow,?_,?_,?_⟩
  · unfold ComplementSupported Flow
    decide
  · decide
  · unfold NowhereZeroFlow Flow
    decide
theorem o6DistinctKirchhoff0 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 0 + f 1 + f 2) - (0) = 0 := by
  have hh := h (0:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change (((f 0)-0)+(((f 1)-0)+(((f 2)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff1 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 3 + f 4) - (f 0) = 0 := by
  have hh := h (1:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-(f 0))+((0-0)+((0-0)+(((f 3)-0)+(((f 4)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff3 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 8 + f 9) - (f 1) = 0 := by
  have hh := h (3:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-(f 1))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(((f 8)-0)+(((f 9)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff4 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 10 + f 11) - (f 3) = 0 := by
  have hh := h (4:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-(f 3))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(((f 10)-0)+(((f 11)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff5 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 12 + f 13) - (f 8) = 0 := by
  have hh := h (5:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 8))+((0-0)+((0-0)+((0-0)+(((f 12)-0)+(((f 13)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff7 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 14 + f 15) - (f 11) = 0 := by
  have hh := h (7:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 11))+((0-0)+((0-0)+(((f 14)-0)+(((f 15)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff10 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 21 + f 22) - (f 12) = 0 := by
  have hh := h (10:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 12))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(((f 21)-0)+(((f 22)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff11 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 23 + f 24) - (f 19) = 0 := by
  have hh := h (11:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 19))+((0-0)+((0-0)+((0-0)+(((f 23)-0)+(((f 24)-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff12 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (f 25) - (f 16 + f 23) = 0 := by
  have hh := h (12:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 16))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 23))+((0-0)+(((f 25)-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff13 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (0) - (f 4 + f 6 + f 13) = 0 := by
  have hh := h (13:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 4))+((0-0)+((0-(f 6))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 13))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff14 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (0) - (f 15 + f 21 + f 25) = 0 := by
  have hh := h (14:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 15))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 21))+((0-0)+((0-0)+((0-0)+((0-(f 25))+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctKirchhoff18 (f : Fin 30 → ℤ) (h : IntegerFlow o6DistinctGraph f) :
    (0) - (f 2 + f 7 + f 24) = 0 := by
  have hh := h (18:Fin 20)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hh
  change ((0-0)+((0-0)+((0-(f 2))+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 7))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+((0-(f 24))+((0-0)+((0-0)+((0-0)+((0-0)+((0-0)+(0))))))))))))))))))))))))))))))) = 0 at hh
  omega
theorem o6DistinctRelation0 (f : Fin 30 → ℤ)
    (h : IntegerComplementOrientation o6DistinctGraph (o6DistinctCover 0) f) :
    f 12 + f 15 = 0 := by
  have z8 : f 8 = 0 := by
    have hz := h.2 (8:Fin 30)
    simpa only [ite_eq_left (show (8:Fin 30) ∈ o6DistinctCover 0 by decide)] using hz
  have z6 : f 6 = 0 := by
    have hz := h.2 (6:Fin 30)
    simpa only [ite_eq_left (show (6:Fin 30) ∈ o6DistinctCover 0 by decide)] using hz
  have z0 : f 0 = 0 := by
    have hz := h.2 (0:Fin 30)
    simpa only [ite_eq_left (show (0:Fin 30) ∈ o6DistinctCover 0 by decide)] using hz
  have z10 : f 10 = 0 := by
    have hz := h.2 (10:Fin 30)
    simpa only [ite_eq_left (show (10:Fin 30) ∈ o6DistinctCover 0 by decide)] using hz
  have z14 : f 14 = 0 := by
    have hz := h.2 (14:Fin 30)
    simpa only [ite_eq_left (show (14:Fin 30) ∈ o6DistinctCover 0 by decide)] using hz
  have h5 := o6DistinctKirchhoff5 f h.1
  have h13 := o6DistinctKirchhoff13 f h.1
  have h1 := o6DistinctKirchhoff1 f h.1
  have h4 := o6DistinctKirchhoff4 f h.1
  have h7 := o6DistinctKirchhoff7 f h.1
  omega
theorem o6DistinctRelation1 (f : Fin 30 → ℤ)
    (h : IntegerComplementOrientation o6DistinctGraph (o6DistinctCover 1) f) :
    f 12 - f 15 = 0 := by
  have z13 : f 13 = 0 := by
    have hz := h.2 (13:Fin 30)
    simpa only [ite_eq_left (show (13:Fin 30) ∈ o6DistinctCover 1 by decide)] using hz
  have z9 : f 9 = 0 := by
    have hz := h.2 (9:Fin 30)
    simpa only [ite_eq_left (show (9:Fin 30) ∈ o6DistinctCover 1 by decide)] using hz
  have z0 : f 0 = 0 := by
    have hz := h.2 (0:Fin 30)
    simpa only [ite_eq_left (show (0:Fin 30) ∈ o6DistinctCover 1 by decide)] using hz
  have z7 : f 7 = 0 := by
    have hz := h.2 (7:Fin 30)
    simpa only [ite_eq_left (show (7:Fin 30) ∈ o6DistinctCover 1 by decide)] using hz
  have z19 : f 19 = 0 := by
    have hz := h.2 (19:Fin 30)
    simpa only [ite_eq_left (show (19:Fin 30) ∈ o6DistinctCover 1 by decide)] using hz
  have z16 : f 16 = 0 := by
    have hz := h.2 (16:Fin 30)
    simpa only [ite_eq_left (show (16:Fin 30) ∈ o6DistinctCover 1 by decide)] using hz
  have z21 : f 21 = 0 := by
    have hz := h.2 (21:Fin 30)
    simpa only [ite_eq_left (show (21:Fin 30) ∈ o6DistinctCover 1 by decide)] using hz
  have h5 := o6DistinctKirchhoff5 f h.1
  have h3 := o6DistinctKirchhoff3 f h.1
  have h0 := o6DistinctKirchhoff0 f h.1
  have h18 := o6DistinctKirchhoff18 f h.1
  have h11 := o6DistinctKirchhoff11 f h.1
  have h12 := o6DistinctKirchhoff12 f h.1
  have h14 := o6DistinctKirchhoff14 f h.1
  omega
theorem o6DistinctRelation2 (f : Fin 30 → ℤ)
    (h : IntegerComplementOrientation o6DistinctGraph (o6DistinctCover 2) f) :
    f 12 + f 15 = 0 := by
  have z22 : f 22 = 0 := by
    have hz := h.2 (22:Fin 30)
    simpa only [ite_eq_left (show (22:Fin 30) ∈ o6DistinctCover 2 by decide)] using hz
  have z25 : f 25 = 0 := by
    have hz := h.2 (25:Fin 30)
    simpa only [ite_eq_left (show (25:Fin 30) ∈ o6DistinctCover 2 by decide)] using hz
  have h10 := o6DistinctKirchhoff10 f h.1
  have h14 := o6DistinctKirchhoff14 f h.1
  omega
theorem o6DistinctRelation5 (f : Fin 30 → ℤ)
    (h : IntegerComplementOrientation o6DistinctGraph (o6DistinctCover 5) f) :
    f 12 + f 15 = 0 := by
  have z22 : f 22 = 0 := by
    have hz := h.2 (22:Fin 30)
    simpa only [ite_eq_left (show (22:Fin 30) ∈ o6DistinctCover 5 by decide)] using hz
  have z25 : f 25 = 0 := by
    have hz := h.2 (25:Fin 30)
    simpa only [ite_eq_left (show (25:Fin 30) ∈ o6DistinctCover 5 by decide)] using hz
  have h10 := o6DistinctKirchhoff10 f h.1
  have h14 := o6DistinctKirchhoff14 f h.1
  omega

theorem o6Distinct_notO6C4C : ¬ IsO6C4C o6DistinctGraph o6DistinctCover := by
  rintro ⟨_,fs,hfs,hbal⟩
  have h0 := o6DistinctRelation0 (fs 0) (hfs 0)
  have h1 := o6DistinctRelation1 (fs 1) (hfs 1)
  have h2 := o6DistinctRelation2 (fs 2) (hfs 2)
  have h5 := o6DistinctRelation5 (fs 5) (hfs 5)

  have z312 : fs 3 12 = 0 := by
    have hz := (hfs 3).2 (12:Fin 30)
    simpa only [ite_eq_left (show (12:Fin 30) ∈ o6DistinctCover 3 by decide)] using hz
  have z315 : fs 3 15 = 0 := by
    have hz := (hfs 3).2 (15:Fin 30)
    simpa only [ite_eq_left (show (15:Fin 30) ∈ o6DistinctCover 3 by decide)] using hz
  have z412 : fs 4 12 = 0 := by
    have hz := (hfs 4).2 (12:Fin 30)
    simpa only [ite_eq_left (show (12:Fin 30) ∈ o6DistinctCover 4 by decide)] using hz
  have z415 : fs 4 15 = 0 := by
    have hz := (hfs 4).2 (15:Fin 30)
    simpa only [ite_eq_left (show (15:Fin 30) ∈ o6DistinctCover 4 by decide)] using hz

  have hb1 := hbal (12:Fin 30)
  have hb4 := hbal (15:Fin 30)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hb1 hb4
  change fs 0 12 + (fs 1 12 + (fs 2 12 + (fs 3 12 + (fs 4 12 + (fs 5 12 + 0))))) = 0 at hb1
  change fs 0 15 + (fs 1 15 + (fs 2 15 + (fs 3 15 + (fs 4 15 + (fs 5 15 + 0))))) = 0 at hb4
  have hc : fs 1 12 = 1 ∨ fs 1 12 = (-1) := by
    have hh := (hfs 1).2 (12:Fin 30)
    simpa only [ite_eq_right (show (12:Fin 30) ∉ o6DistinctCover 1 by decide)] using hh
  rcases hc with hc|hc <;> omega

theorem activeThree_distinct_not_o6 :
    FixedActiveComplementWitness o6DistinctGraph o6DistinctCover 3 ∧
      ¬ IsO6C4C o6DistinctGraph o6DistinctCover :=
  ⟨o6Distinct_fixedActiveThree,o6Distinct_notO6C4C⟩

theorem o6Distinct_allDistinct : Function.Injective o6DistinctCover := by decide

theorem o6Distinct_pairIntersect :
    ∀ i j : Fin 6, ¬ Disjoint (o6DistinctCover i) (o6DistinctCover j) := by decide

theorem o6Distinct_noFixedTwo : ¬ FixedActiveComplementWitness o6DistinctGraph o6DistinctCover 2 := by
  intro h
  obtain ⟨i,j,hd⟩ := fixedActiveTwo_disjoint _ _ h
  exact o6Distinct_pairIntersect i j hd

theorem o6Distinct_activeThree_exact :
    FixedActiveComplementWitness o6DistinctGraph o6DistinctCover 3 ∧
      ¬ FixedActiveComplementWitness o6DistinctGraph o6DistinctCover 2 ∧
      ¬ IsO6C4C o6DistinctGraph o6DistinctCover :=
  ⟨o6Distinct_fixedActiveThree,o6Distinct_noFixedTwo,o6Distinct_notO6C4C⟩

end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe u v

theorem o6c4c_edge_two_each {V : Type u} {E : Type v}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (f : Fin 6 → E → ℤ) (hM : BFCover G M)
    (hf : ∀ i,IntegerComplementOrientation G (M i) (f i))
    (hbal : ∀ e,(∑ i,f i e)=0) (e : E) :
    (Finset.univ.filter fun i=>f i e=1).card=2 ∧
    (Finset.univ.filter fun i=>f i e=(-1)).card=2 := by
  have hcases (i : Fin 6) :
      (if e∈M i then (1:ℤ) else 0)+(if f i e=1 then 1 else 0)+
      (if f i e=(-1) then 1 else 0)=1 ∧
      f i e=(if f i e=1 then 1 else 0)-(if f i e=(-1) then 1 else 0) := by
    have h := (hf i).2 e
    by_cases hm : e∈M i
    · simp [hm] at h
      simp [hm,h]
    · simp [hm] at h
      rcases h with h|h <;> simp [hm,h]
  have ht : (∑ i : Fin 6,
      ((if e∈M i then (1:ℤ) else 0)+(if f i e=1 then 1 else 0)+
        (if f i e=(-1) then 1 else 0)))=6 := by
    simp_rw [(hcases _).1]
    decide
  have hb : (∑ i : Fin 6,
      ((if f i e=1 then (1:ℤ) else 0)-(if f i e=(-1) then 1 else 0)))=0 := by
    exact (Finset.sum_congr rfl (fun i _=>(hcases i).2.symm)).trans (hbal e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at ht
  rw [Finset.sum_sub_distrib] at hb
  have hcount (p : Fin 6→Prop) [DecidablePred p] :
      (∑ i : Fin 6, if p i then (1:ℤ) else 0)=
        ((Finset.univ.filter p).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hcount,hcount,hcount,hM.2] at ht
  rw [hcount,hcount] at hb
  omega

end NextRiemannChallenge.CampaignXXVIIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII
open scoped BigOperators
abbrev WChainV (k : ℕ) := Fin 44 ⊕ (Fin (k+1) × Fin 8)
abbrev WChainE (k : ℕ) :=
  (Fin 64 ⊕ Fin 4) ⊕ ((Fin (k+1) × Fin 10) ⊕ (Fin k × Fin 2))

def wChainOuterBase (e : Fin 64) : Fin 78 := ⟨e.val+14, by omega⟩
def wChainPortBase (p : Fin 4) : Fin 78 :=
  (![2,12,8,13] : Fin 4 → Fin 78) p
def wChainInnerBase (e : Fin 10) : Fin 78 :=
  (![0,1,3,4,5,6,7,9,10,11] : Fin 10 → Fin 78) e
def wChainOuterSrc (e : Fin 64) : Fin 44 :=
  ⟨(g52aSrc (wChainOuterBase e)).val-8, by have h := (g52aSrc (wChainOuterBase e)).isLt; omega⟩
def wChainOuterTgt (e : Fin 64) : Fin 44 :=
  ⟨(g52aTgt (wChainOuterBase e)).val-8, by have h := (g52aTgt (wChainOuterBase e)).isLt; omega⟩
def wChainPortInner (p : Fin 4) : Fin 8 := (![0,5,3,6] : Fin 4 → Fin 8) p
def wChainPortOuter (p : Fin 4) : Fin 44 := (![31,9,8,0] : Fin 4 → Fin 44) p
def wChainPortBlock (k : ℕ) (p : Fin 4) : Fin (k+1) :=
  if p.val < 2 then 0 else Fin.last k
def wChainInnerSrc (e : Fin 10) : Fin 8 := (![0,0,1,1,2,2,3,4,4,5] : Fin 10 → Fin 8) e
def wChainInnerTgt (e : Fin 10) : Fin 8 := (![1,4,2,5,3,6,7,6,7,7] : Fin 10 → Fin 8) e
def wChainLinkSrc (i : Fin 2) : Fin 8 := (![3,6] : Fin 2 → Fin 8) i
def wChainLinkTgt (i : Fin 2) : Fin 8 := (![0,5] : Fin 2 → Fin 8) i
def wChainLinkBase (i : Fin 2) : Fin 78 := (![8,13] : Fin 2 → Fin 78) i
def wChainLinkInputBase (i : Fin 2) : Fin 78 := (![2,12] : Fin 2 → Fin 78) i

def wChainSrc {k : ℕ} : WChainE k → WChainV k
  | .inl (.inl e) => .inl (wChainOuterSrc e)
  | .inl (.inr p) => .inr (wChainPortBlock k p,wChainPortInner p)
  | .inr (.inl p) => .inr (p.1,wChainInnerSrc p.2)
  | .inr (.inr p) => .inr (p.1.castSucc,wChainLinkSrc p.2)
def wChainTgt {k : ℕ} : WChainE k → WChainV k
  | .inl (.inl e) => .inl (wChainOuterTgt e)
  | .inl (.inr p) => .inl (wChainPortOuter p)
  | .inr (.inl p) => .inr (p.1,wChainInnerTgt p.2)
  | .inr (.inr p) => .inr (p.1.succ,wChainLinkTgt p.2)
def wChainBase {k : ℕ} : WChainE k → Fin 78
  | .inl (.inl e) => wChainOuterBase e
  | .inl (.inr p) => wChainPortBase p
  | .inr (.inl p) => wChainInnerBase p.2
  | .inr (.inr p) => wChainLinkBase p.2
theorem wChainCardV (k : ℕ) : Fintype.card (WChainV k) = 52+8*k := by
  simp [WChainV]; omega
theorem wChainCardE (k : ℕ) : Fintype.card (WChainE k) = 78+12*k := by
  simp [WChainE]; omega

theorem wChainLoopless {k : ℕ} (e : WChainE k) : wChainSrc e ≠ wChainTgt e := by
  rcases e with (e | p) | (⟨j,e⟩ | ⟨j,i⟩)
  · intro hh
    have h : wChainOuterSrc e = wChainOuterTgt e := Sum.inl.inj hh
    have hn : wChainOuterSrc e ≠ wChainOuterTgt e := by
      fin_cases e <;> decide
    exact hn h
  · simp [wChainSrc,wChainTgt]
  · fin_cases e <;> simp [wChainSrc,wChainTgt,wChainInnerSrc,wChainInnerTgt]
  · fin_cases i <;> simp [wChainSrc,wChainTgt,wChainLinkSrc,wChainLinkTgt]

variable {R : Type*} [AddCommMonoid R]

def wChainBalance (k : ℕ) (A B : Fin 78 → R) (v : WChainV k) : R :=
  (∑ e : WChainE k, if wChainSrc e=v then A (wChainBase e) else 0) +
  (∑ e : WChainE k, if wChainTgt e=v then B (wChainBase e) else 0)

def wChainExteriorBalance (A B : Fin 78 → R) (v : Fin 44) : R :=
  (∑ e : Fin 64, if wChainOuterSrc e=v then A (wChainOuterBase e) else 0) +
  (∑ e : Fin 64, if wChainOuterTgt e=v then B (wChainOuterBase e) else 0) +
  (∑ p : Fin 4, if wChainPortOuter p=v then B (wChainPortBase p) else 0)

def wChainInteriorBalance (A B : Fin 78 → R) (v : Fin 8) : R :=
  (∑ e : Fin 10, if wChainInnerSrc e=v then A (wChainInnerBase e) else 0) +
  (∑ e : Fin 10, if wChainInnerTgt e=v then B (wChainInnerBase e) else 0) +
  (∑ p : Fin 4, if wChainPortInner p=v then A (wChainPortBase p) else 0)

theorem wChainBalance_outer (k : ℕ) (A B : Fin 78 → R) (v : Fin 44) :
    wChainBalance k A B (.inl v) = wChainExteriorBalance A B v := by
  simp [wChainBalance,wChainExteriorBalance,Fintype.sum_sum_type,wChainBase,wChainSrc,wChainTgt]; ac_rfl

theorem wChainSumProd {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (i : I) (p : J → Prop) [DecidablePred p] (a : J → R) :
    (∑ x : I × J, if x.1=i ∧ p x.2 then a x.2 else 0) =
    ∑ y : J, if p y then a y else 0 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : p y <;> simp [h]

theorem wChainSumCast (k : ℕ) (j : Fin (k+1)) (c : R) :
    (∑ i : Fin k, if i.castSucc=j then c else 0) = if j.val<k then c else 0 := by
  split_ifs with h
  · let i : Fin k := ⟨j.val,h⟩
    have hi : i.castSucc=j := Fin.ext rfl
    rw [← hi]
    simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro hh
    have he := congrArg Fin.val hh
    exact h (he ▸ i.isLt)

theorem wChainSumSucc (k : ℕ) (j : Fin (k+1)) (c : R) :
    (∑ i : Fin k, if i.succ=j then c else 0) = if 0<j.val then c else 0 := by
  split_ifs with h
  · let i : Fin k := ⟨j.val-1,by omega⟩
    have hi : i.succ=j := Fin.ext (by simp [i]; omega)
    rw [← hi]
    simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro hh
    have he := congrArg Fin.val hh
    simp at he
    omega

theorem wChainSumProdCast (k : ℕ) (j : Fin (k+1)) (p : Fin 2 → Prop)
    [DecidablePred p] (a : Fin 2 → R) :
    (∑ x : Fin k × Fin 2, if x.1.castSucc=j ∧ p x.2 then a x.2 else 0) =
    ∑ i : Fin 2, if j.val<k ∧ p i then a i else 0 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h,wChainSumCast]

theorem wChainSumProdSucc (k : ℕ) (j : Fin (k+1)) (p : Fin 2 → Prop)
    [DecidablePred p] (a : Fin 2 → R) :
    (∑ x : Fin k × Fin 2, if x.1.succ=j ∧ p x.2 then a x.2 else 0) =
    ∑ i : Fin 2, if 0<j.val ∧ p i then a i else 0 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h,wChainSumSucc]

theorem wChainBalance_inner (k : ℕ) (A B : Fin 78 → R) (j : Fin (k+1))
    (v : Fin 8) (h : ∀ i : Fin 2, B (wChainLinkBase i) = A (wChainLinkInputBase i)) :
    wChainBalance k A B (.inr (j,v)) = wChainInteriorBalance A B v := by
  simp only [wChainBalance,wChainInteriorBalance,Fintype.sum_sum_type,wChainBase,wChainSrc,wChainTgt,
    Sum.inr.injEq,Sum.inl_ne_inr,ite_false,Finset.sum_const_zero,zero_add,add_zero,
    Prod.mk.injEq]
  rw [wChainSumProd j (fun e => wChainInnerSrc e=v) (fun e => A (wChainInnerBase e)),
    wChainSumProdCast k j (fun i => wChainLinkSrc i=v) (fun i => A (wChainLinkBase i)),
    wChainSumProd j (fun e => wChainInnerTgt e=v) (fun e => B (wChainInnerBase e)),
    wChainSumProdSucc k j (fun i => wChainLinkTgt i=v) (fun i => B (wChainLinkBase i))]
  have h0 := h 0
  have h1 := h 1
  simp [wChainLinkBase,wChainLinkInputBase] at h0 h1
  have hj0 : (0 : Fin (k+1))=j ↔ ¬ 0<j.val := by
    constructor
    · intro hh; rw [← hh]; simp
    · intro hh; exact Fin.ext (by simp; omega)
  have hjk : Fin.last k=j ↔ ¬ j.val<k := by
    constructor
    · intro hh; rw [← hh]; simp
    · intro hh; exact Fin.ext (by simp; omega)
  have hjz : j=0 ↔ j.val=0 := by
    constructor
    · intro hh; rw [hh]; rfl
    · intro hh; exact Fin.ext hh
  fin_cases v <;> simp [Fin.sum_univ_succ,wChainPortBlock,wChainPortInner,wChainPortBase,
    wChainInnerSrc,wChainInnerTgt,wChainInnerBase,wChainLinkSrc,wChainLinkTgt,wChainLinkBase,
    hj0,hjk,h0,h1] <;> split_ifs <;>
    simp only [Fin.lt_def,Fin.val_zero,hjz,zero_add,add_zero] at * <;> first | omega | ac_rfl

-- Cardinalities, perfect matchings and flow conservation all use the same endpoint-sum calculation.
theorem wChainIncidentSum {k : ℕ} (v : WChainV k) (P : WChainE k → Prop)
    [DecidablePred P] :
    ((Finset.univ.filter fun e => P e ∧ (wChainSrc e=v ∨ wChainTgt e=v)).card) =
    (∑ e : WChainE k, if wChainSrc e=v then (if P e then 1 else 0) else 0) +
    (∑ e : WChainE k, if wChainTgt e=v then (if P e then 1 else 0) else 0) := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ e : WChainE k, if P e ∧ (wChainSrc e=v ∨ wChainTgt e=v) then (1:ℕ) else 0 := by
      exact Finset.natCast_card_filter (R:=ℕ) _ _
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : wChainSrc e=v <;> by_cases ht : wChainTgt e=v <;> by_cases hp : P e <;>
    simp_all
  exact False.elim (wChainLoopless e (hs.trans ht.symm))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wChainDegree (k : ℕ) (v : WChainV k) :
    (Finset.univ.filter fun e => wChainSrc e=v ∨ wChainTgt e=v).card=3 := by
  have h := wChainIncidentSum (k:=k) v (fun _ => True)
  simp only [true_and,ite_true] at h
  rw [h]
  change wChainBalance k (fun _ : Fin 78 => (1:ℕ)) (fun _ => 1) v=3
  rcases v with v | ⟨j,v⟩
  · rw [wChainBalance_outer]; fin_cases v <;> decide
  · rw [wChainBalance_inner k (fun _ => 1) (fun _ => 1) j v (fun _ => rfl)]
    fin_cases v <;> decide

def wChainGraph (k : ℕ) : CubicMultiGraph (WChainV k) (WChainE k) where
  src := wChainSrc
  tgt := wChainTgt
  loopless := wChainLoopless
  degree := wChainDegree k

def wChainMatchings (k : ℕ) (i : Fin 6) : Finset (WChainE k) :=
  Finset.univ.filter (fun e => wChainBase e ∈ g52aMatchings i)
def wChainFlows (k : ℕ) (i : Fin 6) (e : WChainE k) : ZMod 5 :=
  g52aCirculations i (wChainBase e)

theorem wChainMatchingLink (i : Fin 6) (t : Fin 2) :
    (wChainLinkBase t ∈ g52aMatchings i) =
      (wChainLinkInputBase t ∈ g52aMatchings i) := by
  fin_cases i <;> fin_cases t <;> decide

theorem wChainFlowLink (i : Fin 6) (t : Fin 2) :
    -g52aCirculations i (wChainLinkBase t)=g52aCirculations i (wChainLinkInputBase t) := by
  fin_cases i <;> fin_cases t <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wChainBF (k : ℕ) : BFCover (wChainGraph k) (wChainMatchings k) := by
  constructor
  · intro i v
    let a : Fin 78 → ℕ := fun e => if e ∈ g52aMatchings i then 1 else 0
    change ((Finset.univ.filter fun e => wChainBase e ∈ g52aMatchings i).filter
      fun e => wChainSrc e=v ∨ wChainTgt e=v).card=1
    rw [Finset.filter_filter,wChainIncidentSum]
    change wChainBalance k a a v=1
    rcases v with v | ⟨j,v⟩
    · rw [wChainBalance_outer]; fin_cases i <;> fin_cases v <;> decide
    · have hl (t : Fin 2) : a (wChainLinkBase t)=a (wChainLinkInputBase t) := by
        simp only [a,wChainMatchingLink]
      rw [wChainBalance_inner k a a j v hl]
      fin_cases i <;> fin_cases v <;> decide
  · intro e
    simpa [wChainMatchings] using g52aBF.2 (wChainBase e)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wChainSupported (k : ℕ) (i : Fin 6) :
    ComplementSupported (wChainGraph k) (wChainMatchings k i) (wChainFlows k i) := by
  constructor
  · intro v
    change (∑ e : WChainE k, ((if wChainSrc e=v then wChainFlows k i e else 0) -
      (if wChainTgt e=v then wChainFlows k i e else 0)))=0
    rw [Finset.sum_sub_distrib,sub_eq_add_neg,← Finset.sum_neg_distrib]
    simp only [neg_ite,neg_zero]
    change wChainBalance k (g52aCirculations i) (fun e => -g52aCirculations i e) v=0
    rcases v with v | ⟨j,v⟩
    · rw [wChainBalance_outer]; fin_cases i <;> fin_cases v <;> decide
    · rw [wChainBalance_inner k _ _ j v (wChainFlowLink i)]
      fin_cases i <;> fin_cases v <;> decide
  · intro e he
    exact (g52aSupport i).2 _ (by simpa [wChainMatchings] using he)

theorem wChainActiveThree (k : ℕ) : ActiveComplementWitness (wChainGraph k) 3 := by
  refine ⟨wChainMatchings k,wChainFlows k,wChainBF k,wChainSupported k,?_,?_⟩
  · have hs : Finset.univ.filter (fun i => wChainFlows k i ≠ 0) ⊆
        ({0,1,2} : Finset (Fin 6)) := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      fin_cases i
      · simp
      · simp
      · simp
      · exact False.elim (hne (funext fun _ => rfl))
      · exact False.elim (hne (funext fun _ => rfl))
      · exact False.elim (hne (funext fun _ => rfl))
    exact (Finset.card_le_card hs).trans (by decide)
  · constructor
    · exact flow_finset_sum _ Finset.univ _ (fun i _ => (wChainSupported k i).1)
    · intro e
      -- The explicit base rows are already checked for nonzero sum; use direct finite table.
      change (∑ i : Fin 6, g52aCirculations i (wChainBase e)) ≠ 0
      generalize wChainBase e = b
      fin_cases b <;> decide
theorem wChainBridgeless (k : ℕ) : Bridgeless (wChainGraph k) :=
  bfCover_bridgeless _ _ (wChainBF k)
-- Source crossed-coordinate construction: the involution exchanges both port pairs.
def wChainSwap (v : Fin 8) : Fin 8 := (![5,1,2,6,7,0,3,4] : Fin 8 → Fin 8) v
theorem wChainSwap_invol (v : Fin 8) : wChainSwap (wChainSwap v)=v := by
  fin_cases v <;> decide
theorem wChainSwap_preservesInner (e : Fin 10) :
    ∃ f : Fin 10,
      (wChainSwap (wChainInnerSrc e)=wChainInnerSrc f ∧
        wChainSwap (wChainInnerTgt e)=wChainInnerTgt f) ∨
      (wChainSwap (wChainInnerSrc e)=wChainInnerTgt f ∧
        wChainSwap (wChainInnerTgt e)=wChainInnerSrc f) := by
  fin_cases e <;> decide

def wChainCrossMap (k : ℕ) : WChainV k ≃ WChainV k where
  toFun := fun v => match v with
    | .inl v => .inl v
    | .inr (j,v) => .inr (j,if j.val%2=0 then v else wChainSwap v)
  invFun := fun v => match v with
    | .inl v => .inl v
    | .inr (j,v) => .inr (j,if j.val%2=0 then v else wChainSwap v)
  left_inv := by
    intro v; rcases v with v | ⟨j,v⟩
    · rfl
    · by_cases h : j.val%2=0 <;> simp [h,wChainSwap_invol]
  right_inv := by
    intro v; rcases v with v | ⟨j,v⟩
    · rfl
    · by_cases h : j.val%2=0 <;> simp [h,wChainSwap_invol]

def wChainCrossGraph (k : ℕ) : CubicMultiGraph (WChainV k) (WChainE k) where
  src := fun e => wChainCrossMap k (wChainSrc e)
  tgt := fun e => wChainCrossMap k (wChainTgt e)
  loopless := fun e h => wChainLoopless e ((wChainCrossMap k).injective h)
  degree := by
    intro v
    rw [← (wChainCrossMap k).apply_symm_apply v]
    simp only [Equiv.apply_eq_iff_eq]
    exact wChainDegree k ((wChainCrossMap k).symm v)

theorem wChainCrossIncident (k : ℕ) (v : WChainV k) (e : WChainE k) :
    Incident (wChainCrossGraph k) e (wChainCrossMap k v) ↔
    Incident (wChainGraph k) e v := by
  simp [Incident,wChainCrossGraph,wChainGraph]

theorem wChainCrossBF (k : ℕ) : BFCover (wChainCrossGraph k) (wChainMatchings k) := by
  constructor
  · intro i v
    rw [← (wChainCrossMap k).apply_symm_apply v]
    simpa only [wChainCrossIncident] using
      (wChainBF k).1 i ((wChainCrossMap k).symm v)
  · exact (wChainBF k).2

theorem wChainCrossSupport (k : ℕ) (i : Fin 6) :
    ComplementSupported (wChainCrossGraph k) (wChainMatchings k i) (wChainFlows k i) := by
  constructor
  · intro v
    change (∑ e : WChainE k,
      ((if wChainCrossMap k (wChainSrc e)=v then wChainFlows k i e else 0) -
      (if wChainCrossMap k (wChainTgt e)=v then wChainFlows k i e else 0)))=0
    rw [← (wChainCrossMap k).apply_symm_apply v]
    simp only [Equiv.apply_eq_iff_eq]
    exact (wChainSupported k i).1 ((wChainCrossMap k).symm v)
  · exact (wChainSupported k i).2

theorem wChainCrossActiveThree (k : ℕ) : ActiveComplementWitness (wChainCrossGraph k) 3 := by
  refine ⟨wChainMatchings k,wChainFlows k,wChainCrossBF k,wChainCrossSupport k,?_,?_⟩
  · have hs : Finset.univ.filter (fun i => wChainFlows k i ≠ 0) ⊆
        ({0,1,2} : Finset (Fin 6)) := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      fin_cases i
      · simp
      · simp
      · simp
      · exact False.elim (hne (funext fun _ => rfl))
      · exact False.elim (hne (funext fun _ => rfl))
      · exact False.elim (hne (funext fun _ => rfl))
    exact (Finset.card_le_card hs).trans (by decide)
  · constructor
    · exact flow_finset_sum _ Finset.univ _ (fun i _ => (wChainCrossSupport k i).1)
    · intro e
      change (∑ i : Fin 6, g52aCirculations i (wChainBase e)) ≠ 0
      generalize wChainBase e = b
      fin_cases b <;> decide

theorem wChainCrossBridgeless (k : ℕ) : Bridgeless (wChainCrossGraph k) :=
  bfCover_bridgeless _ _ (wChainCrossBF k)

theorem wChainCross_links (k : ℕ) (j : Fin k) (i : Fin 2) :
    let e : WChainE k := .inr (.inr (j,i))
    ((wChainCrossGraph k).src e = .inr (j.castSucc,3) ∧
      (wChainCrossGraph k).tgt e = .inr (j.succ,5)) ∨
    ((wChainCrossGraph k).src e = .inr (j.castSucc,6) ∧
      (wChainCrossGraph k).tgt e = .inr (j.succ,0)) := by
  have hj : (j.succ.val % 2=0) ↔ ¬(j.castSucc.val % 2=0) := by
    simp only [Fin.val_succ,Fin.val_castSucc]; omega
  fin_cases i <;> by_cases h : j.val%2=0 <;>
    simp [wChainCrossGraph,wChainCrossMap,wChainSrc,wChainTgt,wChainLinkSrc,
      wChainLinkTgt,wChainSwap,Fin.val_succ,Fin.val_castSucc,h] <;> omega


-- The k=0 indexing isomorphism to the frozen primary G52a.
def wChainZeroVertex : WChainV 0 → Fin 52
  | .inl v => ⟨v.val+8,by omega⟩
  | .inr (_,v) => ⟨v.val,by omega⟩

def wChainZeroVertexInv (v : Fin 52) : WChainV 0 :=
  if h : v.val<8 then .inr (0,⟨v.val,h⟩) else .inl ⟨v.val-8,by omega⟩

def wChainZeroVertexEquiv : WChainV 0 ≃ Fin 52 where
  toFun := wChainZeroVertex
  invFun := wChainZeroVertexInv
  left_inv := by intro v; fin_cases v <;> decide
  right_inv := by intro v; fin_cases v <;> decide

def wChainZeroEdgeInv (e : Fin 78) : WChainE 0 :=
  if h : e.val<14 then
    (![.inr (.inl (0,0)),.inr (.inl (0,1)),.inl (.inr 0),
      .inr (.inl (0,2)),.inr (.inl (0,3)),.inr (.inl (0,4)),
      .inr (.inl (0,5)),.inr (.inl (0,6)),.inl (.inr 2),
      .inr (.inl (0,7)),.inr (.inl (0,8)),.inr (.inl (0,9)),
      .inl (.inr 1),.inl (.inr 3)] : Fin 14 → WChainE 0) ⟨e.val,h⟩
  else .inl (.inl ⟨e.val-14,by omega⟩)

def wChainZeroEdgeEquiv : WChainE 0 ≃ Fin 78 where
  toFun := wChainBase
  invFun := wChainZeroEdgeInv
  left_inv := by intro e; fin_cases e <;> decide
  right_inv := by intro e; fin_cases e <;> decide

theorem wChainZeroSourceIso (e : WChainE 0) :
    wChainZeroVertexEquiv ((wChainCrossGraph 0).src e)=g52aSrc (wChainZeroEdgeEquiv e) ∧
    wChainZeroVertexEquiv ((wChainCrossGraph 0).tgt e)=g52aTgt (wChainZeroEdgeEquiv e) := by
  fin_cases e <;> decide

-- First nontrivial replacement, the two-copy source W-chain on 60 vertices.
def wChainOneVertex : WChainV 1 → Fin 60
  | .inl v => ⟨v.val+8,by omega⟩
  | .inr (j,v) => if j.val=0 then ⟨v.val,by omega⟩ else ⟨v.val+52,by omega⟩
def wChainOneVertexInv (v : Fin 60) : WChainV 1 :=
  if h : v.val<8 then .inr (0,⟨v.val,h⟩)
  else if h' : v.val<52 then .inl ⟨v.val-8,by omega⟩
  else .inr (1,⟨v.val-52,by omega⟩)
def wChainOneVertexEquiv : WChainV 1 ≃ Fin 60 where
  toFun := wChainOneVertex
  invFun := wChainOneVertexInv
  left_inv := by intro v; fin_cases v <;> decide
  right_inv := by intro v; fin_cases v <;> decide

def wChainOneEdgePair (e : WChainE 1) : Fin 60 × Fin 60 :=
  let a := wChainOneVertexEquiv ((wChainCrossGraph 1).src e)
  let b := wChainOneVertexEquiv ((wChainCrossGraph 1).tgt e)
  (min a b,max a b)

def wChainOneSourceEdgeList : Finset (Fin 60 × Fin 60) :=
  ([(0,1),(0,4),(0,39),(1,2),(1,5),(2,3),(2,6),(3,7),(3,57),(4,6),(4,7),(5,7),(5,17),(6,52),(8,9),(8,12),(8,55),(9,10),(9,13),(10,11),(10,14),(11,15),(11,31),(12,14),(12,15),(13,15),(13,16),(14,45),(16,51),(16,58),(17,18),(17,21),(18,19),(18,22),(19,20),(19,23),(20,24),(20,33),(21,23),(21,24),(22,24),(22,34),(23,25),(25,26),(25,29),(26,27),(26,30),(27,28),(27,31),(28,32),(28,48),(29,31),(29,32),(30,32),(30,33),(33,51),(34,35),(34,38),(35,36),(35,39),(36,37),(36,40),(37,41),(37,50),(38,40),(38,41),(39,41),(40,42),(42,43),(42,46),(43,44),(43,47),(44,45),(44,48),(45,49),(46,48),(46,49),(47,49),(47,50),(50,51),(52,53),(52,56),(53,54),(53,57),(54,55),(54,58),(55,59),(56,58),(56,59),(57,59)] : List (Fin 60 × Fin 60)).toFinset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wChainOneSourceIso :
    (Finset.univ.image wChainOneEdgePair) = wChainOneSourceEdgeList := by decide

end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII

universe u v
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq E] [DecidableEq V]

def TaitColoring (G : CubicMultiGraph V E) (c : E → Fin 3) : Prop :=
  ∀ v e f, Incident G e v → Incident G f v → e ≠ f → c e ≠ c f

def TaitColorable (G : CubicMultiGraph V E) : Prop :=
  ∃ c : E → Fin 3, TaitColoring G c

def PetersenColorable (G : CubicMultiGraph V E) : Prop :=
  ∃ c : E → Fin 15, ∀ v, ∃ u : Fin 10,
    (Finset.univ.filter (fun e => Incident G e v)).image c =
      Finset.univ.filter (fun e => Incident petersenGraph e u)

omit [DecidableEq E] in
theorem matching_incident_unique (G : CubicMultiGraph V E) (A : Finset E)
    (hA : IsPerfectMatching G A) {v : V} {e f : E} (he : e ∈ A)
    (hf : f ∈ A) (hie : Incident G e v) (hif : Incident G f v) : e = f := by
  have h1 : e ∈ A.filter (fun x => Incident G x v) := Finset.mem_filter.mpr ⟨he,hie⟩
  have h2 : f ∈ A.filter (fun x => Incident G x v) := Finset.mem_filter.mpr ⟨hf,hif⟩
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (hA v)
  rw [ha,Finset.mem_singleton] at h1 h2
  exact h1.trans h2.symm

theorem classOne_taitColorable (G : CubicMultiGraph V E) (h : ClassOne G) :
    TaitColorable G := by
  obtain ⟨A,B,hA,hB,hd⟩ := h
  let C : Finset E := Finset.univ \ (A ∪ B)
  have hC : IsPerfectMatching G C := disjointMatching_complement G A B hA hB hd
  refine ⟨fun e => if e ∈ A then 0 else if e ∈ B then 1 else 2, ?_⟩
  intro v e f he hf hne eq
  by_cases eA : e ∈ A <;> by_cases eB : e ∈ B <;>
    by_cases fA : f ∈ A <;> by_cases fB : f ∈ B <;>
    simp [eA,eB,fA,fB] at eq
  all_goals apply hne
  all_goals first
    | exact matching_incident_unique G A hA eA fA he hf
    | exact matching_incident_unique G B hB eB fB he hf
    | exact matching_incident_unique G C hC (by simp [C,eA,eB]) (by simp [C,fA,fB]) he hf

theorem taitColorable_petersenColorable (G : CubicMultiGraph V E) (h : TaitColorable G) :
    PetersenColorable G := by
  obtain ⟨c,hc⟩ := h
  let f : E → Fin 15 := fun e => Fin.castLE (by decide : 3 ≤ 15) (c e)
  refine ⟨f, fun v => ⟨0,?_⟩⟩
  have hstar : Finset.univ.filter (fun e => Incident petersenGraph e (0 : Fin 10)) = {0,1,2} := by decide
  rw [hstar]
  have hs : ((Finset.univ.filter (fun e => Incident G e v)).image f) ⊆ {0,1,2} := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    have hh : ∀ i : Fin 3, Fin.castLE (by decide : 3 ≤ 15) i ∈ ({0,1,2} : Finset (Fin 15)) := by decide
    exact hh (c e)
  apply Finset.eq_of_subset_of_card_le hs
  rw [Finset.card_image_of_injOn]
  · rw [show (Finset.univ.filter (fun e => Incident G e v)).card = 3 from G.degree v]
    decide
  · intro e he f hf hef
    by_contra! hne
    refine hc v e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hne ?_
    exact Fin.ext (congrArg (fun a : Fin 15 => a.val) hef)

theorem classOne_petersenColorable (G : CubicMultiGraph V E) (h : ClassOne G) :
    PetersenColorable G := taitColorable_petersenColorable G (classOne_taitColorable G h)


/-- The local three-colour constraint. -/
def Rainbow (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

instance (a b c : Fin 3) : Decidable (Rainbow a b c) := by
  unfold Rainbow; infer_instance

def thirdColor (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem rainbow_third : ∀ a b c : Fin 3, Rainbow a b c → c = thirdColor a b := by decide

theorem rainbow_rotate : ∀ a b c : Fin 3, Rainbow a b c → Rainbow b c a := by decide

theorem rainbow_swap : ∀ a b c : Fin 3, Rainbow a b c → Rainbow b a c := by decide

omit [DecidableEq E] in
theorem tait_rainbow (G : CubicMultiGraph V E) (c : E → Fin 3)
    (hc : TaitColoring G c) (v : V) (a b d : E)
    (ha : Incident G a v) (hb : Incident G b v) (hd : Incident G d v)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : Rainbow (c a) (c b) (c d) :=
  ⟨hc v a b ha hb hab, hc v a d ha hd had, hc v b d hb hd hbd⟩

/-- Ten internal colours and four semiedge colours on the Petersen deletion 4-pole W. -/
def WRainbow (x : Fin 14 → Fin 3) : Prop :=
  Rainbow (x 0) (x 1) (x 10) ∧
  Rainbow (x 0) (x 2) (x 3) ∧
  Rainbow (x 2) (x 4) (x 5) ∧
  Rainbow (x 4) (x 6) (x 12) ∧
  Rainbow (x 1) (x 7) (x 8) ∧
  Rainbow (x 3) (x 9) (x 11) ∧
  Rainbow (x 5) (x 7) (x 13) ∧
  Rainbow (x 6) (x 8) (x 9)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem wRainbow_finiteCore : ∀ a b c d e f : Fin 3,
    let i := thirdColor a b
    let t := thirdColor a c
    let u := thirdColor c d
    let o := thirdColor d e
    let v := thirdColor b f
    let q := thirdColor u f
    let z := thirdColor e v
    let j := thirdColor t z
    Rainbow a b i → Rainbow a c t → Rainbow c d u →
    Rainbow d e o → Rainbow b f v → Rainbow t z j →
    Rainbow u f q → Rainbow e v z → i = o ∧ j = q := by decide

theorem wRainbow_portEquality (x : Fin 14 → Fin 3) (h : WRainbow x) :
    x 10 = x 12 ∧ x 11 = x 13 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  have eq10 := rainbow_third _ _ _ h0
  have eq3 := rainbow_third _ _ _ h1
  have eq5 := rainbow_third _ _ _ h2
  have eq12 := rainbow_third _ _ _ h3
  have eq8 := rainbow_third _ _ _ h4
  have eq13 := rainbow_third _ _ _ h6
  have eq9 := rainbow_third _ _ _ h7
  have eq11 := rainbow_third _ _ _ h5
  rw [eq10, eq12, eq11, eq13, eq3, eq5, eq9, eq8]
  rw [eq10] at h0
  rw [eq3] at h1
  rw [eq5] at h2
  rw [eq12] at h3
  rw [eq8] at h4
  rw [eq11, eq3, eq9, eq8] at h5
  rw [eq13, eq5] at h6
  rw [eq9, eq8] at h7
  exact wRainbow_finiteCore _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7



/-- The obstruction lies in the unchanged exterior and is independent of the
    number of inserted W patches. -/
theorem wChainOuter_not_tait (k : ℕ)
    (G : CubicMultiGraph (WChainV k) (WChainE k))
    (hs : G.src = wChainSrc) (ht : G.tgt = wChainTgt) :
    ¬ TaitColorable G := by
  rintro ⟨c,hc⟩
  let ex : Fin 64 → WChainE k := fun e => .inl (.inl e)
  let pt : Fin 4 → WChainE k := fun e => .inl (.inr e)
  let x0 : Fin 14 → Fin 3 := ![c (ex 14), c (ex 15), c (ex 16), c (ex 17), c (ex 18), c (ex 19), c (ex 20), c (ex 22), c (ex 23), c (ex 24), c (pt 1), c (ex 25), c (ex 21), c (ex 26)]
  have W0 : WRainbow x0 := by
    unfold WRainbow
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact tait_rainbow G c hc (.inl 9) (ex 14) (ex 15) (pt 1)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex,pt]) (by simp [ex,pt])
    · exact tait_rainbow G c hc (.inl 10) (ex 14) (ex 16) (ex 17)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 11) (ex 16) (ex 18) (ex 19)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 12) (ex 18) (ex 20) (ex 21)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 13) (ex 15) (ex 22) (ex 23)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 14) (ex 17) (ex 24) (ex 25)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 15) (ex 19) (ex 22) (ex 26)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 16) (ex 20) (ex 23) (ex 24)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H0 := wRainbow_portEquality x0 W0
  let x1 : Fin 14 → Fin 3 := ![c (ex 27), c (ex 28), c (ex 29), c (ex 30), c (ex 31), c (ex 32), c (ex 33), c (ex 35), c (ex 36), c (ex 37), c (ex 26), c (ex 38), c (ex 34), c (ex 7)]
  have W1 : WRainbow x1 := by
    unfold WRainbow
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact tait_rainbow G c hc (.inl 17) (ex 27) (ex 28) (ex 26)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 18) (ex 27) (ex 29) (ex 30)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 19) (ex 29) (ex 31) (ex 32)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 20) (ex 31) (ex 33) (ex 34)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 21) (ex 28) (ex 35) (ex 36)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 22) (ex 30) (ex 37) (ex 38)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 23) (ex 32) (ex 35) (ex 7)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 24) (ex 33) (ex 36) (ex 37)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H1 := wRainbow_portEquality x1 W1
  let x2 : Fin 14 → Fin 3 := ![c (ex 40), c (ex 41), c (ex 42), c (ex 43), c (ex 44), c (ex 45), c (ex 46), c (ex 48), c (ex 49), c (ex 50), c (ex 25), c (pt 0), c (ex 47), c (ex 51)]
  have W2 : WRainbow x2 := by
    unfold WRainbow
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact tait_rainbow G c hc (.inl 26) (ex 40) (ex 41) (ex 25)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 27) (ex 40) (ex 42) (ex 43)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 28) (ex 42) (ex 44) (ex 45)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 29) (ex 44) (ex 46) (ex 47)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 30) (ex 41) (ex 48) (ex 49)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 31) (ex 43) (ex 50) (pt 0)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex,pt]) (by simp [ex,pt])
    · exact tait_rainbow G c hc (.inl 32) (ex 45) (ex 48) (ex 51)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 33) (ex 46) (ex 49) (ex 50)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H2 := wRainbow_portEquality x2 W2
  let x3 : Fin 14 → Fin 3 := ![c (ex 52), c (ex 53), c (ex 54), c (ex 55), c (ex 56), c (ex 57), c (ex 58), c (ex 59), c (ex 60), c (ex 61), c (ex 51), c (ex 62), c (ex 12), c (ex 34)]
  have W3 : WRainbow x3 := by
    unfold WRainbow
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact tait_rainbow G c hc (.inl 34) (ex 52) (ex 53) (ex 51)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 35) (ex 52) (ex 54) (ex 55)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 36) (ex 54) (ex 56) (ex 57)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 37) (ex 56) (ex 58) (ex 12)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 38) (ex 53) (ex 59) (ex 60)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 39) (ex 55) (ex 61) (ex 62)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 40) (ex 57) (ex 59) (ex 34)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact tait_rainbow G c hc (.inl 41) (ex 58) (ex 60) (ex 61)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H3 := wRainbow_portEquality x3 W3
  have h25_26 : c (ex 25) = c (ex 26) := H0.2
  have h26_34 : c (ex 26) = c (ex 34) := H1.1
  have h25_47 : c (ex 25) = c (ex 47) := H2.1
  have h62_34 : c (ex 62) = c (ex 34) := H3.2
  have h47_62 := hc (.inl 42) (ex 47) (ex 62)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl) (by simp [ex])
  exact h47_62 (h25_47.symm.trans (h25_26.trans (h26_34.trans h62_34.symm)))

theorem wChainOuter_not_classOne (k : ℕ)
    (G : CubicMultiGraph (WChainV k) (WChainE k))
    (hs : G.src = wChainSrc) (ht : G.tgt = wChainTgt) :
    ¬ ClassOne G := fun h => wChainOuter_not_tait k G hs ht (classOne_taitColorable G h)

end NextRiemannChallenge.CampaignXXVIIIPhaseThree


namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Exact star table of the frozen Petersen graph. -/
def pNativeStar : Fin 10 → Finset (Fin 15) := ![{0,1,2},{0,3,4},{3,5,6},{5,7,8},{1,7,9},{2,10,11},{4,12,13},{6,10,14},{8,11,12},{9,13,14}]

theorem pNativeStar_eq : ∀ u : Fin 10,
    Finset.univ.filter (fun e => Incident petersenGraph e u) = pNativeStar u := by decide

def pThirdTable (a b : Fin 15) : Option (Fin 15) :=
  ([[none,some 2,some 1,some 4,some 3,none,none,none,none,none,none,none,none,none,none],
    [some 2,none,some 0,none,none,none,none,some 9,none,some 7,none,none,none,none,none],
    [some 1,some 0,none,none,none,none,none,none,none,none,some 11,some 10,none,none,none],
    [some 4,none,none,none,some 0,some 6,some 5,none,none,none,none,none,none,none,none],
    [some 3,none,none,some 0,none,none,none,none,none,none,none,none,some 13,some 12,none],
    [none,none,none,some 6,none,none,some 3,some 8,some 7,none,none,none,none,none,none],
    [none,none,none,some 5,none,some 3,none,none,none,none,some 14,none,none,none,some 10],
    [none,some 9,none,none,none,some 8,none,none,some 5,some 1,none,none,none,none,none],
    [none,none,none,none,none,some 7,none,some 5,none,none,none,some 12,some 11,none,none],
    [none,some 7,none,none,none,none,none,some 1,none,none,none,none,none,some 14,some 13],
    [none,none,some 11,none,none,none,some 14,none,none,none,none,some 2,none,none,some 6],
    [none,none,some 10,none,none,none,none,none,some 12,none,some 2,none,some 8,none,none],
    [none,none,none,none,some 13,none,none,none,some 11,none,none,some 8,none,some 4,none],
    [none,none,none,none,some 12,none,none,none,none,some 14,none,none,some 4,none,some 9],
    [none,none,none,none,none,none,some 10,none,none,some 13,some 6,none,none,some 9,none]] : List (List (Option (Fin 15)))).getD a.val [] |>.getD b.val (by exact none)

def pStar (a b c : Fin 15) : Prop := pThirdTable a b = some c

instance (a b c : Fin 15) : Decidable (pStar a b c) := by unfold pStar; infer_instance

def pAdjacent (a b : Fin 15) : Bool := (pThirdTable a b).isSome

def pThird (a b : Fin 15) : Fin 15 := (pThirdTable a b).getD 0

theorem pStar_third (a b c : Fin 15) (h : pStar a b c) : c = pThird a b := by
  simp [pThird, pStar] at h ⊢
  rw [h]
  rfl

theorem pStar_adjacent (a b c : Fin 15) (h : pStar a b c) : pAdjacent a b = true := by
  unfold pStar at h
  simp [pAdjacent,h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pStar_nativeCore :
    ∀ u : Fin 10, ∀ a : Fin 15, a ∈ pNativeStar u →
      ∀ b : Fin 15, b ∈ pNativeStar u → ∀ c : Fin 15, c ∈ pNativeStar u →
      a ≠ b → a ≠ c → b ≠ c → pStar a b c := by decide

theorem pColoring_localStar (G : CubicMultiGraph V E) (c : E → Fin 15)
    (hc : ∀ v, ∃ u : Fin 10, (Finset.univ.filter (fun e => Incident G e v)).image c =
      Finset.univ.filter (fun e => Incident petersenGraph e u))
    (v : V) (a b d : E)
    (ha : Incident G a v) (hb : Incident G b v) (hd : Incident G d v)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : pStar (c a) (c b) (c d) := by
  obtain ⟨u,hu⟩ := hc v
  rw [pNativeStar_eq] at hu
  have hsrc : ({a,b,d} : Finset E) = Finset.univ.filter (fun e => Incident G e v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> simp [ha,hb,hd]
    · rw [show (Finset.univ.filter (fun e => Incident G e v)).card = 3 from G.degree v]
      simp [hab,had,hbd]
  rw [← hsrc] at hu
  simp only [Finset.image_insert,Finset.image_singleton] at hu
  have hcard : ({c a,c b,c d} : Finset (Fin 15)).card = 3 := by
    rw [hu,← pNativeStar_eq]
    exact petersenGraph.degree u
  apply pStar_nativeCore u (c a) (by rw [← hu]; simp) (c b) (by rw [← hu]; simp)
    (c d) (by rw [← hu]; simp)
  · intro h; rw [h] at hcard
    have hle : ({c b,c b,c d} : Finset (Fin 15)).card ≤ 2 := by
      simp only [Finset.insert_idem]
      exact Finset.card_insert_le _ _
    omega
  · intro h; rw [h] at hcard
    have hle : ({c d,c b,c d} : Finset (Fin 15)).card ≤ 2 :=
      Finset.card_le_card (by simp : ({c d,c b,c d} : Finset (Fin 15)) ⊆ {c b,c d}) |>.trans
        (Finset.card_insert_le _ _)
    omega
  · intro h; rw [h] at hcard
    have hle : ({c a,c d,c d} : Finset (Fin 15)).card ≤ 2 := by
      exact Finset.card_le_card (by simp : ({c a,c d,c d} : Finset (Fin 15)) ⊆ {c a,c d}) |>.trans
        (Finset.card_insert_le _ _)
    omega

/-- W pair relation: input and output pair either equal or the unique third-colour mate.
    Entries are the at-most-two partners on 225 ordered pairs (315 tuples total).
    Soundness is checked from all eight trivalent vertex constraints below. -/
def pWOut (a b : Fin 15) : List (Fin 15 × Fin 15) :=
  ([[[(0,0)],[(0,1)],[(0,2)],[(0,3)],[(0,4)],[(0,5),(4,6)],[(0,6),(4,5)],[(0,7),(2,9)],[],[(0,9),(2,7)],[(0,10),(1,11)],[(0,11),(1,10)],[(0,12),(3,13)],[(0,13),(3,12)],[]],
    [[(1,0)],[(1,1)],[(1,2)],[(1,3),(2,4)],[(1,4),(2,3)],[(1,5),(9,8)],[],[(1,7)],[(1,8),(9,5)],[(1,9)],[(1,10),(0,11)],[(1,11),(0,10)],[],[(1,13),(7,14)],[(1,14),(7,13)]],
    [[(2,0)],[(2,1)],[(2,2)],[(2,3),(1,4)],[(2,4),(1,3)],[],[(2,6),(11,14)],[(2,7),(0,9)],[(2,8),(10,12)],[(2,9),(0,7)],[(2,10)],[(2,11)],[(2,12),(10,8)],[],[(2,14),(11,6)]],
    [[(3,0)],[(3,1),(4,2)],[(3,2),(4,1)],[(3,3)],[(3,4)],[(3,5)],[(3,6)],[(3,7),(6,8)],[(3,8),(6,7)],[],[(3,10),(5,14)],[],[(3,12),(0,13)],[(3,13),(0,12)],[(3,14),(5,10)]],
    [[(4,0)],[(4,1),(3,2)],[(4,2),(3,1)],[(4,3)],[(4,4)],[(4,5),(0,6)],[(4,6),(0,5)],[],[(4,8),(13,11)],[(4,9),(12,14)],[],[(4,11),(13,8)],[(4,12)],[(4,13)],[(4,14),(12,9)]],
    [[(5,0),(6,4)],[(5,1),(8,9)],[],[(5,3)],[(5,4),(6,0)],[(5,5)],[(5,6)],[(5,7)],[(5,8)],[(5,9),(8,1)],[(5,10),(3,14)],[(5,11),(7,12)],[(5,12),(7,11)],[],[(5,14),(3,10)]],
    [[(6,0),(5,4)],[],[(6,2),(14,11)],[(6,3)],[(6,4),(5,0)],[(6,5)],[(6,6)],[(6,7),(3,8)],[(6,8),(3,7)],[(6,9),(10,13)],[(6,10)],[(6,11),(14,2)],[],[(6,13),(10,9)],[(6,14)]],
    [[(7,0),(9,2)],[(7,1)],[(7,2),(9,0)],[(7,3),(8,6)],[],[(7,5)],[(7,6),(8,3)],[(7,7)],[(7,8)],[(7,9)],[],[(7,11),(5,12)],[(7,12),(5,11)],[(7,13),(1,14)],[(7,14),(1,13)]],
    [[],[(8,1),(5,9)],[(8,2),(12,10)],[(8,3),(7,6)],[(8,4),(11,13)],[(8,5)],[(8,6),(7,3)],[(8,7)],[(8,8)],[(8,9),(5,1)],[(8,10),(12,2)],[(8,11)],[(8,12)],[(8,13),(11,4)],[]],
    [[(9,0),(7,2)],[(9,1)],[(9,2),(7,0)],[],[(9,4),(14,12)],[(9,5),(1,8)],[(9,6),(13,10)],[(9,7)],[(9,8),(1,5)],[(9,9)],[(9,10),(13,6)],[],[(9,12),(14,4)],[(9,13)],[(9,14)]],
    [[(10,0),(11,1)],[(10,1),(11,0)],[(10,2)],[(10,3),(14,5)],[],[(10,5),(14,3)],[(10,6)],[],[(10,8),(2,12)],[(10,9),(6,13)],[(10,10)],[(10,11)],[(10,12),(2,8)],[(10,13),(6,9)],[(10,14)]],
    [[(11,0),(10,1)],[(11,1),(10,0)],[(11,2)],[],[(11,4),(8,13)],[(11,5),(12,7)],[(11,6),(2,14)],[(11,7),(12,5)],[(11,8)],[],[(11,10)],[(11,11)],[(11,12)],[(11,13),(8,4)],[(11,14),(2,6)]],
    [[(12,0),(13,3)],[],[(12,2),(8,10)],[(12,3),(13,0)],[(12,4)],[(12,5),(11,7)],[],[(12,7),(11,5)],[(12,8)],[(12,9),(4,14)],[(12,10),(8,2)],[(12,11)],[(12,12)],[(12,13)],[(12,14),(4,9)]],
    [[(13,0),(12,3)],[(13,1),(14,7)],[],[(13,3),(12,0)],[(13,4)],[],[(13,6),(9,10)],[(13,7),(14,1)],[(13,8),(4,11)],[(13,9)],[(13,10),(9,6)],[(13,11),(4,8)],[(13,12)],[(13,13)],[(13,14)]],
    [[],[(14,1),(13,7)],[(14,2),(6,11)],[(14,3),(10,5)],[(14,4),(9,12)],[(14,5),(10,3)],[(14,6)],[(14,7),(13,1)],[],[(14,9)],[(14,10)],[(14,11),(6,2)],[(14,12),(9,4)],[(14,13)],[(14,14)]]] : List (List (List (Fin 15 × Fin 15)))).getD a.val [] |>.getD b.val (by exact [])

def pWRel (a b c d : Fin 15) : Prop := (c,d) ∈ pWOut a b

instance (a b c d : Fin 15) : Decidable (pWRel a b c d) := by unfold pWRel; infer_instance

def WPStar (x : Fin 14 → Fin 15) : Prop :=
  pStar (x 0) (x 1) (x 10) ∧
  pStar (x 0) (x 2) (x 3) ∧
  pStar (x 2) (x 4) (x 5) ∧
  pStar (x 4) (x 6) (x 12) ∧
  pStar (x 1) (x 7) (x 8) ∧
  pStar (x 3) (x 9) (x 11) ∧
  pStar (x 5) (x 7) (x 13) ∧
  pStar (x 6) (x 8) (x 9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem wPStar_finiteCore (a : Fin 15) : ∀ b : Fin 15, pAdjacent a b = true →
    ∀ c : Fin 15, pAdjacent a c = true → ∀ d : Fin 15, pAdjacent c d = true →
    ∀ e : Fin 15, pAdjacent d e = true → ∀ f : Fin 15, pAdjacent b f = true →
    let i := pThird a b
    let t := pThird a c
    let u := pThird c d
    let o := pThird d e
    let v := pThird b f
    let q := pThird u f
    let z := pThird e v
    let j := pThird t z
    pAdjacent u f = true → pAdjacent e v = true → pAdjacent t z = true →
      pWRel i j o q := by
  fin_cases a <;> decide

theorem wPStar_portRelation (x : Fin 14 → Fin 15) (h : WPStar x) :
    pWRel (x 10) (x 11) (x 12) (x 13) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  have eq10 := pStar_third _ _ _ h0
  have eq3 := pStar_third _ _ _ h1
  have eq5 := pStar_third _ _ _ h2
  have eq12 := pStar_third _ _ _ h3
  have eq8 := pStar_third _ _ _ h4
  have eq13 := pStar_third _ _ _ h6
  have eq9 := pStar_third _ _ _ h7
  have eq11 := pStar_third _ _ _ h5
  rw [eq10,eq12,eq11,eq13,eq3,eq5,eq9,eq8]
  have h6' := pStar_adjacent _ _ _ h6
  have h7' := pStar_adjacent _ _ _ h7
  have h5' := pStar_adjacent _ _ _ h5
  rw [eq5] at h6'
  rw [eq8] at h7'
  rw [eq3,eq9,eq8] at h5'
  exact wPStar_finiteCore _ _ (pStar_adjacent _ _ _ h0) _ (pStar_adjacent _ _ _ h1)
    _ (pStar_adjacent _ _ _ h2) _ (pStar_adjacent _ _ _ h3) _ (pStar_adjacent _ _ _ h4)
    h6' h7' h5'


set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pW_trans_check : ∀ a b : Fin 15,
    (pWOut a b).all (fun xy => (pWOut xy.1 xy.2).all
      (fun uv => decide (uv ∈ pWOut a b))) = true := by decide

theorem pWRel_trans (a b c d e f : Fin 15)
    (h1 : pWRel a b c d) (h2 : pWRel c d e f) : pWRel a b e f := by
  have h := List.all_eq_true.mp (pW_trans_check a b) (c,d) h1
  have h' := List.all_eq_true.mp h (e,f) h2
  exact of_decide_eq_true h'

/-- F patch combines two W patches and the extra trivalent green vertex. -/
def pFCalc (r1 r2 : Fin 15) : List (Fin 15 × Fin 15) :=
  (List.finRange 15).flatMap fun b1 =>
    (pWOut r1 b1).flatMap fun xy =>
      (List.finRange 15).flatMap fun z =>
        if pAdjacent xy.1 z then
          (pWOut xy.2 z).filterMap fun yz =>
            if yz.2 = r2 then some (b1,yz.1) else none
        else []

theorem pFCalc_sound (r1 r2 b1 b2 x y z g : Fin 15)
    (h1 : pWRel r1 b1 x y) (h2 : pWRel y z b2 r2)
    (hg : pStar x z g) : (b1,b2) ∈ pFCalc r1 r2 := by
  unfold pFCalc
  apply List.mem_flatMap_of_mem (a := b1) (by simp)
  apply List.mem_flatMap_of_mem (a := (x,y)) h1
  apply List.mem_flatMap_of_mem (a := z) (by simp)
  rw [ite_eq_left (pStar_adjacent _ _ _ hg)]
  apply List.mem_filterMap.mpr
  exact ⟨(b2,r2),h2,by simp⟩

/-- Memoized finite transition table, checked below against the local formula. -/
def pFTable (a b : Fin 15) : List (Fin 15 × Fin 15) :=
  ([[[(5,6),(5,6),(6,5),(6,5),(7,9),(7,9),(9,7),(9,7),(10,11),(10,11),(11,10),(11,10),(12,13),(12,13),(13,12),(13,12)],[(0,0),(1,1),(2,2),(3,3),(3,4),(4,4),(4,3),(5,5),(7,7),(7,9),(9,9),(9,7),(10,10),(10,10),(11,11),(11,11),(13,13)],[(0,0),(1,1),(2,2),(3,4),(3,3),(4,3),(4,4),(6,6),(7,7),(7,7),(9,9),(9,9),(10,10),(10,11),(11,11),(11,10),(12,12)],[(0,0),(1,1),(1,2),(2,2),(2,1),(3,3),(4,4),(5,5),(5,6),(6,6),(6,5),(7,7),(10,10),(12,12),(12,12),(13,13),(13,13)],[(0,0),(1,2),(1,1),(2,1),(2,2),(3,3),(4,4),(5,5),(5,5),(6,6),(6,6),(9,9),(11,11),(12,12),(12,13),(13,13),(13,12)],[(10,14),(10,12),(13,12)],[(7,8),(7,13),(12,13)],[(10,11),(13,14),(13,11)],[],[(5,8),(5,10),(11,10)],[(7,9),(12,8),(12,9)],[(6,14),(6,7),(9,7)],[(6,5),(9,14),(9,5)],[(5,6),(11,8),(11,6)],[]],
    [[(0,0),(1,1),(2,2),(3,3),(3,4),(4,4),(4,3),(5,5),(7,7),(7,9),(9,9),(9,7),(10,10),(10,10),(11,11),(11,11),(13,13)],[(3,4),(3,4),(4,3),(4,3),(5,8),(5,8),(8,5),(8,5),(10,11),(10,11),(11,10),(11,10),(13,14),(13,14),(14,13),(14,13)],[(0,0),(1,1),(2,2),(3,3),(3,3),(4,4),(4,4),(7,9),(7,7),(8,8),(9,7),(9,9),(10,10),(10,11),(11,11),(11,10),(14,14)],[(11,10),(13,12),(13,10)],[(5,6),(5,11),(10,11)],[(11,12),(11,14),(13,14)],[],[(0,0),(0,2),(1,1),(2,2),(2,0),(3,3),(5,5),(5,8),(7,7),(8,8),(8,5),(9,9),(11,11),(13,13),(13,13),(14,14),(14,14)],[(3,6),(3,13),(14,13)],[(0,2),(0,0),(1,1),(2,0),(2,2),(4,4),(5,5),(5,5),(7,7),(8,8),(8,8),(9,9),(10,10),(13,13),(13,14),(14,14),(14,13)],[(4,3),(8,12),(8,3)],[(3,4),(14,6),(14,4)],[],[(5,8),(10,6),(10,8)],[(4,12),(4,5),(8,5)]],
    [[(0,0),(1,1),(2,2),(3,3),(3,4),(4,4),(4,3),(6,6),(7,7),(7,7),(9,9),(9,9),(10,10),(10,11),(11,11),(11,10),(12,12)],[(0,0),(1,1),(2,2),(3,3),(3,3),(4,4),(4,4),(7,7),(7,9),(8,8),(9,9),(9,7),(10,11),(10,10),(11,10),(11,11),(14,14)],[(3,4),(3,4),(4,3),(4,3),(6,14),(6,14),(7,9),(7,9),(8,12),(8,12),(9,7),(9,7),(12,8),(12,8),(14,6),(14,6)],[(9,7),(12,13),(12,7)],[(6,5),(6,9),(7,9)],[],[(9,13),(9,8),(12,8)],[(4,3),(14,13),(14,3)],[(4,13),(4,6),(14,6)],[(3,4),(8,5),(8,4)],[(0,0),(0,1),(1,1),(1,0),(2,2),(3,3),(6,6),(6,14),(8,8),(8,8),(9,9),(10,10),(11,11),(12,12),(12,12),(14,14),(14,6)],[(0,1),(0,0),(1,0),(1,1),(2,2),(4,4),(6,6),(6,6),(7,7),(8,8),(8,12),(10,10),(11,11),(12,12),(12,8),(14,14),(14,14)],[(6,14),(7,5),(7,14)],[],[(3,5),(3,12),(8,12)]],
    [[(0,0),(1,1),(1,2),(2,2),(2,1),(3,3),(4,4),(5,5),(5,6),(6,6),(6,5),(7,7),(10,10),(12,12),(12,12),(13,13),(13,13)],[(10,11),(10,13),(12,13)],[(7,9),(7,12),(13,12)],[(1,2),(1,2),(2,1),(2,1),(7,8),(7,8),(8,7),(8,7),(10,14),(10,14),(12,13),(12,13),(13,12),(13,12),(14,10),(14,10)],[(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(4,4),(5,6),(5,5),(6,5),(6,6),(8,8),(12,12),(12,13),(13,13),(13,12),(14,14)],[(0,0),(0,4),(1,1),(3,3),(4,4),(4,0),(5,5),(6,6),(7,7),(7,8),(8,8),(8,7),(10,10),(10,10),(12,12),(14,14),(14,14)],[(0,4),(0,0),(2,2),(3,3),(4,0),(4,4),(5,5),(6,6),(7,7),(7,7),(8,8),(8,8),(10,10),(10,14),(13,13),(14,14),(14,10)],[(10,14),(12,11),(12,14)],[(1,9),(1,10),(14,10)],[],[(7,8),(13,9),(13,8)],[],[(1,2),(14,9),(14,2)],[(2,1),(8,11),(8,1)],[(2,11),(2,7),(8,7)]],
    [[(0,0),(1,1),(1,2),(2,2),(2,1),(3,3),(4,4),(5,5),(5,5),(6,6),(6,6),(9,9),(11,11),(12,12),(12,13),(13,13),(13,12)],[(6,5),(11,10),(11,5)],[(5,6),(9,7),(9,6)],[(0,0),(1,1),(1,1),(2,2),(2,2),(3,3),(4,4),(5,5),(5,6),(6,6),(6,5),(8,8),(12,13),(12,12),(13,12),(13,13),(14,14)],[(1,2),(1,2),(2,1),(2,1),(5,6),(5,6),(6,5),(6,5),(8,11),(8,11),(9,14),(9,14),(11,8),(11,8),(14,9),(14,9)],[(2,1),(14,10),(14,1)],[(1,2),(8,7),(8,2)],[],[(2,10),(2,9),(14,9)],[(6,10),(6,8),(11,8)],[],[(5,7),(5,14),(9,14)],[(0,0),(0,3),(2,2),(3,3),(3,0),(4,4),(5,5),(8,8),(8,11),(9,9),(9,9),(11,11),(11,8),(12,12),(13,13),(14,14),(14,14)],[(0,3),(0,0),(1,1),(3,0),(3,3),(4,4),(6,6),(8,8),(8,8),(9,9),(9,14),(11,11),(11,11),(12,12),(13,13),(14,14),(14,9)],[(1,7),(1,11),(8,11)]],
    [[(12,13),(12,10),(14,10)],[(12,11),(14,13),(14,11)],[],[(0,0),(0,4),(1,1),(3,3),(4,4),(4,0),(5,5),(6,6),(7,7),(7,8),(8,8),(8,7),(10,10),(10,10),(12,12),(14,14),(14,14)],[(1,2),(1,14),(10,14)],[(0,4),(0,4),(1,9),(1,9),(4,0),(4,0),(9,1),(9,1),(10,14),(10,14),(11,12),(11,12),(12,11),(12,11),(14,10),(14,10)],[(0,0),(0,0),(3,3),(4,4),(4,4),(5,5),(6,6),(7,8),(7,7),(8,7),(8,8),(9,9),(10,10),(10,14),(11,11),(14,14),(14,10)],[(0,0),(1,1),(1,9),(3,3),(3,6),(5,5),(6,6),(6,3),(7,7),(8,8),(9,9),(9,1),(11,11),(11,11),(12,12),(12,12),(14,14)],[(1,1),(1,1),(3,6),(3,3),(4,4),(5,5),(6,3),(6,6),(7,7),(8,8),(9,9),(9,9),(10,10),(11,11),(11,12),(12,12),(12,11)],[(0,2),(0,12),(11,12)],[(4,0),(9,13),(9,0)],[(4,13),(4,1),(9,1)],[(1,9),(10,2),(10,9)],[],[(0,4),(11,2),(11,4)]],
    [[(8,7),(13,12),(13,7)],[],[(8,12),(8,9),(13,9)],[(0,0),(0,4),(2,2),(3,3),(4,4),(4,0),(5,5),(6,6),(7,7),(7,7),(8,8),(8,8),(10,10),(10,14),(13,13),(14,14),(14,10)],[(2,1),(2,8),(7,8)],[(0,0),(0,0),(3,3),(4,4),(4,4),(5,5),(6,6),(7,7),(7,8),(8,8),(8,7),(9,9),(10,14),(10,10),(11,11),(14,10),(14,14)],[(0,4),(0,4),(2,11),(2,11),(4,0),(4,0),(7,8),(7,8),(8,7),(8,7),(9,13),(9,13),(11,2),(11,2),(13,9),(13,9)],[(4,0),(11,12),(11,0)],[(0,4),(9,1),(9,4)],[(4,12),(4,2),(11,2)],[(0,0),(2,2),(2,11),(3,3),(3,5),(5,5),(5,3),(6,6),(8,8),(9,9),(9,9),(10,10),(11,11),(11,2),(13,13),(13,13),(14,14)],[(0,1),(0,13),(9,13)],[],[(2,11),(7,1),(7,11)],[(2,2),(2,2),(3,5),(3,3),(4,4),(5,3),(5,5),(6,6),(7,7),(9,9),(9,13),(10,10),(11,11),(11,11),(13,13),(13,9),(14,14)]],
    [[(11,10),(11,13),(14,13)],[(0,0),(0,2),(1,1),(2,2),(2,0),(3,3),(5,5),(5,8),(7,7),(8,8),(8,5),(9,9),(11,11),(13,13),(13,13),(14,14),(14,14)],[(3,4),(3,14),(13,14)],[(11,12),(14,10),(14,12)],[],[(0,0),(1,1),(1,9),(3,3),(3,6),(5,5),(6,6),(6,3),(7,7),(8,8),(9,9),(9,1),(11,11),(11,11),(12,12),(12,12),(14,14)],[(0,4),(0,11),(12,11)],[(0,2),(0,2),(2,0),(2,0),(3,6),(3,6),(6,3),(6,3),(11,12),(11,12),(12,11),(12,11),(13,14),(13,14),(14,13),(14,13)],[(1,9),(1,1),(2,2),(3,3),(3,3),(5,5),(6,6),(6,6),(7,7),(8,8),(9,1),(9,9),(11,11),(11,12),(12,12),(12,11),(13,13)],[(0,0),(0,0),(1,1),(2,2),(2,2),(5,8),(5,5),(6,6),(7,7),(8,5),(8,8),(9,9),(12,12),(13,13),(13,14),(14,14),(14,13)],[],[(3,6),(13,4),(13,6)],[(2,10),(2,3),(6,3)],[(2,0),(6,10),(6,0)],[(0,2),(12,4),(12,2)]],
    [[],[(6,3),(13,14),(13,3)],[(6,14),(6,4),(13,4)],[(9,1),(10,14),(10,1)],[(9,14),(9,2),(10,2)],[(1,1),(1,1),(3,3),(3,6),(4,4),(5,5),(6,6),(6,3),(7,7),(8,8),(9,9),(9,9),(10,10),(11,11),(11,12),(12,12),(12,11)],[(1,9),(4,0),(4,9)],[(1,1),(1,9),(2,2),(3,3),(3,3),(5,5),(6,6),(6,6),(7,7),(8,8),(9,9),(9,1),(11,12),(11,11),(12,11),(12,12),(13,13)],[(1,9),(1,9),(2,10),(2,10),(3,6),(3,6),(4,13),(4,13),(6,3),(6,3),(9,1),(9,1),(10,2),(10,2),(13,4),(13,4)],[(2,0),(2,6),(3,6)],[(1,0),(1,13),(4,13)],[(1,1),(2,2),(2,10),(4,4),(4,4),(5,5),(5,7),(6,6),(7,7),(7,5),(8,8),(10,10),(10,2),(11,11),(12,12),(13,13),(13,13)],[(2,2),(2,2),(3,3),(4,4),(4,13),(5,7),(5,5),(7,5),(7,7),(8,8),(9,9),(10,10),(10,10),(11,11),(12,12),(13,13),(13,4)],[(2,10),(3,0),(3,10)],[]],
    [[(8,5),(10,11),(10,5)],[(0,0),(0,2),(1,1),(2,2),(2,0),(4,4),(5,5),(5,5),(7,7),(8,8),(8,8),(9,9),(10,10),(13,13),(13,14),(14,14),(14,13)],[(4,3),(4,8),(5,8)],[],[(8,11),(8,6),(10,6)],[(2,0),(12,11),(12,0)],[(2,11),(2,4),(12,4)],[(0,0),(0,0),(1,1),(2,2),(2,2),(5,5),(5,8),(6,6),(7,7),(8,8),(8,5),(9,9),(12,12),(13,14),(13,13),(14,13),(14,14)],[(0,2),(6,3),(6,2)],[(0,2),(0,2),(2,0),(2,0),(4,12),(4,12),(5,8),(5,8),(6,10),(6,10),(8,5),(8,5),(10,6),(10,6),(12,4),(12,4)],[(4,12),(5,3),(5,12)],[],[(0,3),(0,10),(6,10)],[(0,0),(1,1),(1,7),(4,4),(4,12),(6,6),(6,6),(7,7),(7,1),(8,8),(9,9),(10,10),(10,10),(12,12),(12,4),(13,13),(14,14)],[(1,7),(1,1),(2,2),(4,4),(4,4),(5,5),(6,6),(6,10),(7,1),(7,7),(9,9),(10,10),(10,6),(12,12),(12,12),(13,13),(14,14)]],
    [[(8,12),(9,7),(9,12)],[(3,4),(3,8),(12,8)],[(0,0),(0,1),(1,1),(1,0),(2,2),(3,3),(6,6),(6,14),(8,8),(8,8),(9,9),(10,10),(11,11),(12,12),(12,12),(14,14),(14,6)],[(8,7),(8,13),(9,13)],[],[(0,4),(0,9),(13,9)],[(0,0),(2,2),(2,11),(3,3),(3,5),(5,5),(5,3),(6,6),(8,8),(9,9),(9,9),(10,10),(11,11),(11,2),(13,13),(13,13),(14,14)],[],[(0,1),(13,4),(13,1)],[(3,5),(12,4),(12,5)],[(0,1),(0,1),(1,0),(1,0),(3,5),(3,5),(5,3),(5,3),(8,12),(8,12),(9,13),(9,13),(12,8),(12,8),(13,9),(13,9)],[(0,0),(0,0),(1,1),(1,1),(2,2),(5,5),(6,14),(6,6),(8,8),(8,12),(10,10),(11,11),(12,12),(12,8),(13,13),(14,6),(14,14)],[(1,0),(5,7),(5,0)],[(1,7),(1,3),(5,3)],[(1,1),(2,11),(2,2),(3,3),(3,3),(5,5),(5,5),(6,6),(9,9),(9,13),(10,10),(11,2),(11,11),(12,12),(13,13),(13,9),(14,14)]],
    [[(7,9),(7,6),(14,6)],[(4,3),(4,14),(6,14)],[(0,0),(0,1),(1,1),(1,0),(2,2),(4,4),(6,6),(6,6),(7,7),(8,8),(8,12),(10,10),(11,11),(12,12),(12,8),(14,14),(14,14)],[],[(7,5),(14,9),(14,5)],[(1,9),(1,4),(13,4)],[(1,0),(13,9),(13,0)],[(4,13),(6,3),(6,13)],[(1,1),(2,2),(2,10),(4,4),(4,4),(5,5),(5,7),(6,6),(7,7),(7,5),(8,8),(10,10),(10,2),(11,11),(12,12),(13,13),(13,13)],[],[(0,0),(0,0),(1,1),(1,1),(2,2),(5,5),(6,6),(6,14),(8,12),(8,8),(10,10),(11,11),(12,8),(12,12),(13,13),(14,14),(14,6)],[(0,1),(0,1),(1,0),(1,0),(4,13),(4,13),(5,7),(5,7),(6,14),(6,14),(7,5),(7,5),(13,4),(13,4),(14,6),(14,6)],[(0,0),(2,10),(2,2),(4,4),(4,13),(5,5),(5,5),(7,7),(7,7),(8,8),(10,2),(10,10),(11,11),(12,12),(13,13),(13,4),(14,14)],[(0,3),(0,7),(5,7)],[(0,1),(5,3),(5,1)]],
    [[(5,6),(5,9),(14,9)],[],[(5,7),(14,6),(14,7)],[(2,1),(2,14),(9,14)],[(0,0),(0,3),(2,2),(3,3),(3,0),(4,4),(5,5),(8,8),(8,11),(9,9),(9,9),(11,11),(11,8),(12,12),(13,13),(14,14),(14,14)],[(2,10),(9,1),(9,10)],[],[(3,6),(3,2),(10,2)],[(2,2),(2,2),(3,3),(4,4),(4,13),(5,5),(5,7),(7,7),(7,5),(8,8),(9,9),(10,10),(10,10),(11,11),(12,12),(13,13),(13,4)],[(3,0),(10,6),(10,0)],[(0,1),(0,5),(7,5)],[(0,0),(2,2),(2,10),(4,13),(4,4),(5,5),(5,5),(7,7),(7,7),(8,8),(10,10),(10,2),(11,11),(12,12),(13,4),(13,13),(14,14)],[(0,3),(0,3),(2,10),(2,10),(3,0),(3,0),(5,7),(5,7),(7,5),(7,5),(9,14),(9,14),(10,2),(10,2),(14,9),(14,9)],[(0,0),(0,0),(3,3),(3,3),(4,4),(7,7),(8,11),(8,8),(9,9),(9,14),(10,10),(11,8),(11,11),(12,12),(13,13),(14,14),(14,9)],[(0,3),(7,1),(7,3)]],
    [[(6,5),(6,11),(8,11)],[(6,10),(8,5),(8,10)],[],[(1,2),(1,8),(11,8)],[(0,0),(0,3),(1,1),(3,3),(3,0),(4,4),(6,6),(8,8),(8,8),(9,9),(9,14),(11,11),(11,11),(12,12),(13,13),(14,14),(14,9)],[],[(1,7),(11,2),(11,7)],[(0,2),(0,6),(10,6)],[(0,3),(10,2),(10,3)],[(0,0),(1,1),(1,7),(4,4),(4,12),(6,6),(6,6),(7,7),(7,1),(8,8),(9,9),(10,10),(10,10),(12,12),(12,4),(13,13),(14,14)],[(3,5),(3,1),(7,1)],[(3,0),(7,5),(7,0)],[(0,0),(0,0),(3,3),(3,3),(4,4),(7,7),(8,8),(8,11),(9,14),(9,9),(10,10),(11,11),(11,8),(12,12),(13,13),(14,9),(14,14)],[(0,3),(0,3),(1,7),(1,7),(3,0),(3,0),(6,10),(6,10),(7,1),(7,1),(8,11),(8,11),(10,6),(10,6),(11,8),(11,8)],[(1,1),(1,1),(3,3),(4,12),(4,4),(6,6),(6,10),(7,7),(7,7),(9,9),(10,10),(10,6),(11,11),(12,4),(12,12),(13,13),(14,14)]],
    [[],[(5,8),(5,4),(12,4)],[(5,3),(12,8),(12,3)],[(7,8),(7,2),(11,2)],[(7,1),(11,8),(11,1)],[(2,11),(4,0),(4,11)],[(2,2),(2,2),(3,3),(3,5),(4,4),(5,5),(5,3),(6,6),(7,7),(9,9),(9,13),(10,10),(11,11),(11,11),(13,13),(13,9),(14,14)],[(2,0),(2,12),(4,12)],[],[(1,1),(1,7),(2,2),(4,4),(4,4),(5,5),(6,6),(6,10),(7,7),(7,1),(9,9),(10,10),(10,6),(12,12),(12,12),(13,13),(14,14)],[(1,1),(2,2),(2,11),(3,3),(3,3),(5,5),(5,5),(6,6),(9,13),(9,9),(10,10),(11,11),(11,2),(12,12),(13,9),(13,13),(14,14)],[(1,0),(1,5),(3,5)],[(1,7),(3,0),(3,7)],[(1,1),(1,1),(3,3),(4,4),(4,12),(6,10),(6,6),(7,7),(7,7),(9,9),(10,6),(10,10),(11,11),(12,12),(12,4),(13,13),(14,14)],[(1,7),(1,7),(2,11),(2,11),(3,5),(3,5),(4,12),(4,12),(5,3),(5,3),(7,1),(7,1),(11,2),(11,2),(12,4),(12,4)]]] : List (List (List (Fin 15 × Fin 15)))).getD a.val [] |>.getD b.val (by exact [])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem pFTable_eq (a : Fin 15) : ∀ b : Fin 15, pFCalc a b = pFTable a b := by
  fin_cases a <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
theorem pF_no3_check (a : Fin 15) : ∀ b : Fin 15,
    (pFTable a b).all (fun xy => (pFTable xy.1 xy.2).all
      (fun uv => decide ((a,b) ∉ pFTable uv.1 uv.2))) = true := by
  fin_cases a <;> decide

theorem pF_no3 (a b c d e f : Fin 15)
    (h1 : (c,d) ∈ pFCalc a b) (h2 : (e,f) ∈ pFCalc c d)
    (h3 : (a,b) ∈ pFCalc e f) : False := by
  rw [pFTable_eq] at h1 h2 h3
  have hh := List.all_eq_true.mp (pF_no3_check a b) (c,d) h1
  have hn := List.all_eq_true.mp hh (e,f) h2
  exact (of_decide_eq_true hn) h3


/-- Input and output edge IDs of a W patch in the transported straight chain. -/
def pChainIn {k : ℕ} (j : Fin (k+1)) (i : Fin 2) : WChainE k :=
  if h : j.val = 0 then .inl (.inr (Fin.castLE (by decide : 2 ≤ 4) i))
  else .inr (.inr (⟨j.val-1,by omega⟩,i))

def pChainOut {k : ℕ} (j : Fin (k+1)) (i : Fin 2) : WChainE k :=
  if h : j.val < k then .inr (.inr (⟨j.val,h⟩,i))
  else .inl (.inr ⟨i.val+2,by omega⟩)

theorem pChainIn_incident {k : ℕ} (j : Fin (k+1)) (i : Fin 2)
    (G : CubicMultiGraph (WChainV k) (WChainE k))
    (hs : G.src = wChainSrc) (ht : G.tgt = wChainTgt) :
    Incident G (pChainIn j i) (.inr (j,wChainLinkTgt i)) := by
  unfold Incident pChainIn
  rw [hs,ht]
  split
  · rename_i h
    have hj : j = 0 := Fin.ext h
    subst j
    left
    fin_cases i <;> rfl
  · rename_i h
    right
    change Sum.inr (Fin.succ ⟨j.val-1,_⟩,wChainLinkTgt i) = _
    congr 2
    apply Fin.ext
    simp
    omega

theorem pChainOut_incident {k : ℕ} (j : Fin (k+1)) (i : Fin 2)
    (G : CubicMultiGraph (WChainV k) (WChainE k))
    (hs : G.src = wChainSrc) (ht : G.tgt = wChainTgt) :
    Incident G (pChainOut j i) (.inr (j,wChainLinkSrc i)) := by
  unfold Incident pChainOut
  rw [hs,ht]
  split
  · left
    rfl
  · rename_i h
    have hj : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    subst j
    left
    fin_cases i <;> rfl

theorem pChainInner_ne_in {k : ℕ} (j : Fin (k+1)) (e : Fin 10) (i : Fin 2) :
    (Sum.inr (.inl (j,e)) : WChainE k) ≠ pChainIn j i := by
  unfold pChainIn
  split <;> simp

theorem pChainInner_ne_out {k : ℕ} (j : Fin (k+1)) (e : Fin 10) (i : Fin 2) :
    (Sum.inr (.inl (j,e)) : WChainE k) ≠ pChainOut j i := by
  unfold pChainOut
  split <;> simp

theorem pChainW_rel {k : ℕ} (j : Fin (k+1))
    (G : CubicMultiGraph (WChainV k) (WChainE k))
    (hs : G.src = wChainSrc) (ht : G.tgt = wChainTgt)
    (c : WChainE k → Fin 15)
    (hc : ∀ v, ∃ u : Fin 10, (Finset.univ.filter (fun e => Incident G e v)).image c =
      Finset.univ.filter (fun e => Incident petersenGraph e u)) :
    pWRel (c (pChainIn j 0)) (c (pChainIn j 1))
      (c (pChainOut j 0)) (c (pChainOut j 1)) := by
  let inn : Fin 10 → WChainE k := fun e => .inr (.inl (j,e))
  let x : Fin 14 → Fin 15 := ![c (inn 0),c (inn 1),c (inn 2),c (inn 3),c (inn 4),c (inn 5),c (inn 6),c (inn 7),c (inn 8),c (inn 9),
    c (pChainIn j 0),c (pChainIn j 1),c (pChainOut j 0),c (pChainOut j 1)]
  have hW : WPStar x := by
    unfold WPStar
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact pColoring_localStar G c hc (.inr (j,0)) (inn 0) (inn 1) (pChainIn j 0)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (pChainIn_incident j 0 G hs ht)
        (by simp [inn])
        (pChainInner_ne_in j 0 0)
        (pChainInner_ne_in j 1 0)
    · exact pColoring_localStar G c hc (.inr (j,1)) (inn 0) (inn 2) (inn 3)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [inn])
        (by simp [inn])
        (by simp [inn])
    · exact pColoring_localStar G c hc (.inr (j,2)) (inn 2) (inn 4) (inn 5)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [inn])
        (by simp [inn])
        (by simp [inn])
    · exact pColoring_localStar G c hc (.inr (j,3)) (inn 4) (inn 6) (pChainOut j 0)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (pChainOut_incident j 0 G hs ht)
        (by simp [inn])
        (pChainInner_ne_out j 4 0)
        (pChainInner_ne_out j 6 0)
    · exact pColoring_localStar G c hc (.inr (j,4)) (inn 1) (inn 7) (inn 8)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [inn])
        (by simp [inn])
        (by simp [inn])
    · exact pColoring_localStar G c hc (.inr (j,5)) (inn 3) (inn 9) (pChainIn j 1)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (pChainIn_incident j 1 G hs ht)
        (by simp [inn])
        (pChainInner_ne_in j 3 1)
        (pChainInner_ne_in j 9 1)
    · exact pColoring_localStar G c hc (.inr (j,6)) (inn 5) (inn 7) (pChainOut j 1)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (pChainOut_incident j 1 G hs ht)
        (by simp [inn])
        (pChainInner_ne_out j 5 1)
        (pChainInner_ne_out j 7 1)
    · exact pColoring_localStar G c hc (.inr (j,7)) (inn 6) (inn 8) (inn 9)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [inn])
        (by simp [inn])
        (by simp [inn])

  exact wPStar_portRelation x hW

theorem pChainW_all {k : ℕ} (G : CubicMultiGraph (WChainV k) (WChainE k))
    (hs : G.src = wChainSrc) (ht : G.tgt = wChainTgt)
    (c : WChainE k → Fin 15)
    (hc : ∀ v, ∃ u : Fin 10, (Finset.univ.filter (fun e => Incident G e v)).image c =
      Finset.univ.filter (fun e => Incident petersenGraph e u)) :
    pWRel (c (.inl (.inr 0))) (c (.inl (.inr 1)))
      (c (.inl (.inr 2))) (c (.inl (.inr 3))) := by
  have h (n : ℕ) (hn : n ≤ k) :
      pWRel (c (.inl (.inr 0))) (c (.inl (.inr 1)))
        (c (pChainOut ⟨n,by omega⟩ 0)) (c (pChainOut ⟨n,by omega⟩ 1)) := by
    induction n with
    | zero =>
      have h0 := pChainW_rel (0 : Fin (k+1)) G hs ht c hc
      simpa [pChainIn] using h0
    | succ n ih =>
      have hp := ih (by omega)
      have hnext := pChainW_rel (⟨n+1,by omega⟩ : Fin (k+1)) G hs ht c hc
      have he (i : Fin 2) :
          pChainIn (⟨n+1,by omega⟩ : Fin (k+1)) i =
            pChainOut (⟨n,by omega⟩ : Fin (k+1)) i := by
        simp [pChainIn,pChainOut,show n < k by omega]
      rw [he 0,he 1] at hnext
      exact pWRel_trans _ _ _ _ _ _ hp hnext
  have hlast := h k (by omega)
  simpa [pChainOut] using hlast

/-- Uniform native Petersen-coloring obstruction. Valid for every length of the
    straight transported W chain, because its boundary relation composes
    transitively. The fixed exterior's F patches then have a forbidden
    length-three pair transition. -/
theorem wChain_not_petersenColorable (k : ℕ)
    (G : CubicMultiGraph (WChainV k) (WChainE k))
    (hs : G.src = wChainSrc) (ht : G.tgt = wChainTgt) :
    ¬ PetersenColorable G := by
  rintro ⟨c,hc⟩
  have Wchain := pChainW_all G hs ht c hc
  let ex : Fin 64 → WChainE k := fun e => .inl (.inl e)
  let pt : Fin 4 → WChainE k := fun e => .inl (.inr e)
  let x0 : Fin 14 → Fin 15 := ![c (ex 0), c (ex 1), c (ex 2), c (ex 3), c (ex 4), c (ex 5), c (ex 6), c (ex 8), c (ex 9), c (ex 10), c (pt 3), c (ex 11), c (ex 7), c (ex 12)]
  have W0 : WPStar x0 := by
    unfold WPStar
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact pColoring_localStar G c hc (.inl 0) (ex 0) (ex 1) (pt 3)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex,pt]) (by simp [ex,pt])
    · exact pColoring_localStar G c hc (.inl 1) (ex 0) (ex 2) (ex 3)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 2) (ex 2) (ex 4) (ex 5)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 3) (ex 4) (ex 6) (ex 7)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 4) (ex 1) (ex 8) (ex 9)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 5) (ex 3) (ex 10) (ex 11)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 6) (ex 5) (ex 8) (ex 12)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 7) (ex 6) (ex 9) (ex 10)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H0 := wPStar_portRelation x0 W0
  let x1 : Fin 14 → Fin 15 := ![c (ex 14), c (ex 15), c (ex 16), c (ex 17), c (ex 18), c (ex 19), c (ex 20), c (ex 22), c (ex 23), c (ex 24), c (pt 1), c (ex 25), c (ex 21), c (ex 26)]
  have W1 : WPStar x1 := by
    unfold WPStar
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact pColoring_localStar G c hc (.inl 9) (ex 14) (ex 15) (pt 1)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex,pt]) (by simp [ex,pt])
    · exact pColoring_localStar G c hc (.inl 10) (ex 14) (ex 16) (ex 17)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 11) (ex 16) (ex 18) (ex 19)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 12) (ex 18) (ex 20) (ex 21)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 13) (ex 15) (ex 22) (ex 23)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 14) (ex 17) (ex 24) (ex 25)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 15) (ex 19) (ex 22) (ex 26)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 16) (ex 20) (ex 23) (ex 24)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H1 := wPStar_portRelation x1 W1
  let x2 : Fin 14 → Fin 15 := ![c (ex 27), c (ex 28), c (ex 29), c (ex 30), c (ex 31), c (ex 32), c (ex 33), c (ex 35), c (ex 36), c (ex 37), c (ex 26), c (ex 38), c (ex 34), c (ex 7)]
  have W2 : WPStar x2 := by
    unfold WPStar
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact pColoring_localStar G c hc (.inl 17) (ex 27) (ex 28) (ex 26)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 18) (ex 27) (ex 29) (ex 30)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 19) (ex 29) (ex 31) (ex 32)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 20) (ex 31) (ex 33) (ex 34)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 21) (ex 28) (ex 35) (ex 36)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 22) (ex 30) (ex 37) (ex 38)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 23) (ex 32) (ex 35) (ex 7)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 24) (ex 33) (ex 36) (ex 37)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H2 := wPStar_portRelation x2 W2
  let x3 : Fin 14 → Fin 15 := ![c (ex 40), c (ex 41), c (ex 42), c (ex 43), c (ex 44), c (ex 45), c (ex 46), c (ex 48), c (ex 49), c (ex 50), c (ex 25), c (pt 0), c (ex 47), c (ex 51)]
  have W3 : WPStar x3 := by
    unfold WPStar
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact pColoring_localStar G c hc (.inl 26) (ex 40) (ex 41) (ex 25)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 27) (ex 40) (ex 42) (ex 43)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 28) (ex 42) (ex 44) (ex 45)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 29) (ex 44) (ex 46) (ex 47)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 30) (ex 41) (ex 48) (ex 49)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 31) (ex 43) (ex 50) (pt 0)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex,pt]) (by simp [ex,pt])
    · exact pColoring_localStar G c hc (.inl 32) (ex 45) (ex 48) (ex 51)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 33) (ex 46) (ex 49) (ex 50)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H3 := wPStar_portRelation x3 W3
  let x4 : Fin 14 → Fin 15 := ![c (ex 52), c (ex 53), c (ex 54), c (ex 55), c (ex 56), c (ex 57), c (ex 58), c (ex 59), c (ex 60), c (ex 61), c (ex 51), c (ex 62), c (ex 12), c (ex 34)]
  have W4 : WPStar x4 := by
    unfold WPStar
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · exact pColoring_localStar G c hc (.inl 34) (ex 52) (ex 53) (ex 51)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 35) (ex 52) (ex 54) (ex 55)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 36) (ex 54) (ex 56) (ex 57)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 37) (ex 56) (ex 58) (ex 12)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 38) (ex 53) (ex 59) (ex 60)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 39) (ex 55) (ex 61) (ex 62)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 40) (ex 57) (ex 59) (ex 34)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
    · exact pColoring_localStar G c hc (.inl 41) (ex 58) (ex 60) (ex 61)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
        (by simp [ex]) (by simp [ex]) (by simp [ex])
  have H4 := wPStar_portRelation x4 W4
  have hg0 := pColoring_localStar G c hc (.inl 8) (pt 2) (ex 11) (ex 13)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
    (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
    (by simp [ex,pt]) (by simp [ex,pt]) (by simp [ex])
  have hg1 := pColoring_localStar G c hc (.inl 25) (ex 21) (ex 38) (ex 39)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
    (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
    (by simp [ex]) (by simp [ex]) (by simp [ex])
  have hg2 := pColoring_localStar G c hc (.inl 42) (ex 47) (ex 62) (ex 63)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
    (by unfold Incident; rw [hs,ht]; exact Or.inr rfl)
    (by unfold Incident; rw [hs,ht]; exact Or.inl rfl)
    (by simp [ex]) (by simp [ex]) (by simp [ex])

  have hf0 : (c (pt 1),c (ex 7)) ∈ pFCalc (c (pt 0)) (c (ex 12)) :=
    pFCalc_sound _ _ _ _ _ _ _ _ Wchain H0 hg0
  have hf1 : (c (ex 25),c (ex 34)) ∈ pFCalc (c (pt 1)) (c (ex 7)) :=
    pFCalc_sound _ _ _ _ _ _ _ _ H1 H2 hg1
  have hf2 : (c (pt 0),c (ex 12)) ∈ pFCalc (c (ex 25)) (c (ex 34)) :=
    pFCalc_sound _ _ _ _ _ _ _ _ H3 H4 hg2
  exact pF_no3 _ _ _ _ _ _ hf0 hf1 hf2

end NextRiemannChallenge.CampaignXXVIIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIIPhaseThree
open CampaignXXVIII CampaignXXVIIIPhaseTwo
open scoped BigOperators

/-- The crossed-port replacement of the first W pole in the frozen G52a. -/
def g52Chain (k : ℕ) : CubicMultiGraph (WChainV k) (WChainE k) :=
  wChainCrossGraph k

theorem g52ChainBridgeless (k : ℕ) : Bridgeless (g52Chain k) :=
  wChainCrossBridgeless k

theorem g52ChainActiveThree (k : ℕ) : ActiveComplementWitness (g52Chain k) 3 :=
  wChainCrossActiveThree k

theorem g52Chain_notClassOne (k : ℕ) : ¬ ClassOne (g52Chain k) := by
  rintro ⟨A,B,hA,hB,hAB⟩
  apply wChainOuter_not_classOne k (wChainGraph k) rfl rfl
  refine ⟨A,B,?_,?_,hAB⟩
  · intro v
    simpa only [g52Chain,wChainCrossIncident] using hA (wChainCrossMap k v)
  · intro v
    simpa only [g52Chain,wChainCrossIncident] using hB (wChainCrossMap k v)

theorem g52ChainExactThree (k : ℕ) :
    Bridgeless (g52Chain k) ∧ ¬ ClassOne (g52Chain k) ∧
    ActiveComplementWitness (g52Chain k) 3 ∧ ¬ ActiveComplementWitness (g52Chain k) 2 := by
  refine ⟨g52ChainBridgeless k,g52Chain_notClassOne k,g52ChainActiveThree k,?_⟩
  intro h
  exact g52Chain_notClassOne k ((activeComplementWitness_two_iff_classOne (g52Chain k)).mp h)


theorem g52Chain_notPetersenColorable (k : ℕ) : ¬ PetersenColorable (g52Chain k) := by
  rintro ⟨c,hc⟩
  apply wChain_not_petersenColorable k (wChainGraph k) rfl rfl
  refine ⟨c,fun v=>?_⟩
  simpa only [g52Chain,wChainCrossIncident] using hc (wChainCrossMap k v)

theorem g52Chain_native_full (k : ℕ) :
    Fintype.card (WChainV k) = 52+8*k ∧ Fintype.card (WChainE k) = 78+12*k ∧
    Bridgeless (g52Chain k) ∧ ¬ PetersenColorable (g52Chain k) ∧
    ¬ ClassOne (g52Chain k) ∧ ActiveComplementWitness (g52Chain k) 3 ∧
    ¬ ActiveComplementWitness (g52Chain k) 2 := by
  exact ⟨wChainCardV k,wChainCardE k,g52ChainBridgeless k,g52Chain_notPetersenColorable k,
    g52Chain_notClassOne k,g52ChainActiveThree k,(g52ChainExactThree k).2.2.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem pW_table_size : (∑ a : Fin 15, ∑ b : Fin 15, (pWOut a b).length) = 315 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem pF_table_size : (∑ a : Fin 15, ∑ b : Fin 15, (pFTable a b).length) = 1620 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem pF_distinct_arc_count :
    (∑ a : Fin 15, ∑ b : Fin 15, (pFTable a b).toFinset.card) = 1380 := by decide

end NextRiemannChallenge.CampaignXXVIIIPhaseThree
