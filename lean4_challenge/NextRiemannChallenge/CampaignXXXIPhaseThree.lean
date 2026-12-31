module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXXIPhaseOne
public import NextRiemannChallenge.CampaignXXXIPhaseTwo
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIPhaseThree
open NextRiemannChallenge.CampaignXXXI
open NextRiemannChallenge.CampaignXXXIPhaseTwo
universe u v w z

section GraphSymmetry
variable {V : Type u} {E : Type v} {V' : Type w} {E' : Type z}

/-- A graph isomorphism preserves individual edge occurrences, allowing any
    edge orientation to be reversed. Parallel edges and loops remain distinct. -/
structure MultiGraphIso (G : MultiGraph V E) (H : MultiGraph V' E') where
  vertex : V ≃ V'
  edge : E ≃ E'
  reverse : E → Bool
  src_eq : ∀ e, H.src (edge e) =
    if reverse e then vertex (G.dst e) else vertex (G.src e)
  dst_eq : ∀ e, H.dst (edge e) =
    if reverse e then vertex (G.src e) else vertex (G.dst e)

def MultiGraphIso.refl (G : MultiGraph V E) : MultiGraphIso G G where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  reverse := fun _ => false
  src_eq _ := rfl
  dst_eq _ := rfl

def MultiGraphIso.trans {V'' E'' : Type*}
    {G : MultiGraph V E} {H : MultiGraph V' E'} {K : MultiGraph V'' E''}
    (I : MultiGraphIso G H) (J : MultiGraphIso H K) : MultiGraphIso G K where
  vertex := I.vertex.trans J.vertex
  edge := I.edge.trans J.edge
  reverse := fun e => I.reverse e != J.reverse (I.edge e)
  src_eq := by
    intro e
    simp only [Equiv.trans_apply, J.src_eq, I.src_eq, I.dst_eq]
    cases I.reverse e <;> cases J.reverse (I.edge e) <;> simp
  dst_eq := by
    intro e
    simp only [Equiv.trans_apply, J.dst_eq, I.src_eq, I.dst_eq]
    cases I.reverse e <;> cases J.reverse (I.edge e) <;> simp

def MultiGraphIso.symm {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) : MultiGraphIso H G where
  vertex := I.vertex.symm
  edge := I.edge.symm
  reverse := fun e => I.reverse (I.edge.symm e)
  src_eq := by
    intro e
    obtain ⟨e,rfl⟩ := I.edge.surjective e
    simp only [Equiv.symm_apply_apply]
    cases h : I.reverse e
    · simp [h, I.src_eq]
    · simp [h, I.dst_eq]
  dst_eq := by
    intro e
    obtain ⟨e,rfl⟩ := I.edge.surjective e
    simp only [Equiv.symm_apply_apply]
    cases h : I.reverse e
    · simp [h, I.dst_eq]
    · simp [h, I.src_eq]

/-- Orientation-correct current transport works for any additive commutative group. -/
def MultiGraphIso.pushCurrent {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E → R) : E' → R :=
  fun e => if I.reverse (I.edge.symm e) then -(f (I.edge.symm e)) else f (I.edge.symm e)

def MultiGraphIso.pullCurrent {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E' → R) : E → R :=
  I.symm.pushCurrent f

theorem iso_push_apply {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E → R) (e : E) :
    I.pushCurrent f (I.edge e) = if I.reverse e then -f e else f e := by
  simp [MultiGraphIso.pushCurrent]

theorem iso_pull_apply {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E' → R) (e : E) :
    I.pullCurrent f e = if I.reverse e then -f (I.edge e) else f (I.edge e) := by
  simp [MultiGraphIso.pullCurrent, MultiGraphIso.pushCurrent, MultiGraphIso.symm]

theorem iso_pull_push {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E → R) :
    I.pullCurrent (I.pushCurrent f) = f := by
  funext e
  rw [iso_pull_apply, iso_push_apply]
  cases I.reverse e <;> simp

theorem iso_push_pull {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E' → R) :
    I.pushCurrent (I.pullCurrent f) = f := by
  funext e'
  obtain ⟨e,rfl⟩ := I.edge.surjective e'
  rw [iso_push_apply, iso_pull_apply]
  cases I.reverse e <;> simp

theorem iso_push_refl (G : MultiGraph V E) {R : Type*}
    [AddCommGroup R] (f : E → R) : (MultiGraphIso.refl G).pushCurrent f = f := by
  funext e
  rfl

theorem iso_push_trans {V'' E'' : Type*}
    {G : MultiGraph V E} {H : MultiGraph V' E'} {K : MultiGraph V'' E''}
    (I : MultiGraphIso G H) (J : MultiGraphIso H K) {R : Type*}
    [AddCommGroup R] (f : E → R) :
    (I.trans J).pushCurrent f = J.pushCurrent (I.pushCurrent f) := by
  funext e''
  obtain ⟨e,rfl⟩ := (I.edge.trans J.edge).surjective e''
  change (I.trans J).pushCurrent f ((I.trans J).edge e) =
    J.pushCurrent (I.pushCurrent f) (J.edge (I.edge e))
  rw [iso_push_apply, iso_push_apply, iso_push_apply]
  change (if I.reverse e != J.reverse (I.edge e) then -f e else f e) =
    (if J.reverse (I.edge e) then -(if I.reverse e then -f e else f e)
      else if I.reverse e then -f e else f e)
  cases I.reverse e <;> cases J.reverse (I.edge e) <;> simp

variable [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
variable {G : MultiGraph V E} {H : MultiGraph V' E'} (I : MultiGraphIso G H)
include I

theorem iso_cutEdges (S : Finset V) :
    cutEdges H (S.map I.vertex.toEmbedding) = (cutEdges G S).map I.edge.toEmbedding := by
  classical
  ext e'
  obtain ⟨e,rfl⟩ := I.edge.surjective e'
  have hem : I.edge e ∈ (cutEdges G S).map I.edge.toEmbedding ↔ e ∈ cutEdges G S := by simp
  rw [hem]
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, I.src_eq, I.dst_eq]
  cases I.reverse e
  · simp
  · simp [iff_comm]

theorem iso_cut_card (S : Finset V) :
    (cutEdges H (S.map I.vertex.toEmbedding)).card = (cutEdges G S).card := by
  rw [iso_cutEdges I, Finset.card_map]

theorem iso_cutBound_from_target (k : ℕ) (h : CutBound H k) : CutBound G k := by
  intro S hn
  have h1 : (cutEdges H (S.map I.vertex.toEmbedding)).Nonempty := by
    rw [iso_cutEdges I]
    exact hn.map
  simpa only [iso_cut_card I] using h _ h1

theorem iso_cutBound_iff (k : ℕ) : CutBound G k ↔ CutBound H k :=
  ⟨iso_cutBound_from_target I.symm k, iso_cutBound_from_target I k⟩

theorem iso_bridgeless_iff : Bridgeless G ↔ Bridgeless H := iso_cutBound_iff I 2

theorem iso_fourEdgeConnected_iff : FourEdgeConnected G ↔ FourEdgeConnected H :=
  iso_cutBound_iff I 4

theorem iso_inCutAtMost_forward (t : ℕ) (e : E) (h : InCutAtMost G t e) :
    InCutAtMost H t (I.edge e) := by
  obtain ⟨S,he,hc⟩ := h
  refine ⟨S.map I.vertex.toEmbedding,?_,?_⟩
  · rw [iso_cutEdges I]
    exact Finset.mem_map.mpr ⟨e,he,rfl⟩
  · simpa only [iso_cut_card I] using hc

theorem iso_inCutAtMost_iff (t : ℕ) (e : E) :
    InCutAtMost G t e ↔ InCutAtMost H t (I.edge e) := by
  constructor
  · exact iso_inCutAtMost_forward I t e
  · intro h
    have hh := iso_inCutAtMost_forward I.symm t (I.edge e) h
    simpa only [MultiGraphIso.symm, Equiv.symm_apply_apply] using hh

theorem iso_inSmallCut_iff (e : E) : InSmallCut G e ↔ InSmallCut H (I.edge e) :=
  iso_inCutAtMost_iff I 3 e

theorem iso_divAt {R : Type*} [AddCommGroup R] (f : E → R) (x : V) :
    divAt H (I.pushCurrent f) (I.vertex x) = divAt G f x := by
  unfold divAt
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Equiv.sum_comp I.edge]
  apply Finset.sum_congr rfl
  intro e _
  rw [iso_push_apply, I.src_eq, I.dst_eq]
  cases I.reverse e
  · simp
  · simp
    split_ifs <;> abel

omit [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V'] in
theorem iso_abs_current (f : E → ℤ) (e : E) :
    |I.pushCurrent f (I.edge e)| = |f e| := by
  rw [iso_push_apply]
  cases I.reverse e <;> simp

theorem iso_kirchhoff_iff (f : E → ℤ) :
    IsKirchhoffFlow G f ↔ IsKirchhoffFlow H (I.pushCurrent f) := by
  constructor
  · intro hf x'
    obtain ⟨x,rfl⟩ := I.vertex.surjective x'
    rw [iso_divAt I]
    exact hf x
  · intro hf x
    rw [← iso_divAt I f x]
    exact hf (I.vertex x)

theorem iso_nzFlow_iff (k : ℕ) (f : E → ℤ) :
    IsNZFlow G k f ↔ IsNZFlow H k (I.pushCurrent f) := by
  constructor
  · intro hf
    refine ⟨(iso_kirchhoff_iff I f).mp hf.1,?_⟩
    intro e'
    obtain ⟨e,rfl⟩ := I.edge.surjective e'
    simpa only [iso_abs_current I f] using hf.2 e
  · intro hf
    refine ⟨(iso_kirchhoff_iff I f).mpr hf.1,?_⟩
    intro e
    simpa only [iso_abs_current I f] using hf.2 (I.edge e)

theorem iso_localized_iff (f : E → ℤ) :
    Localized G f ↔ Localized H (I.pushCurrent f) := by
  constructor
  · intro hf
    refine ⟨(iso_nzFlow_iff I 5 f).mp hf.1,?_⟩
    intro e' he'
    obtain ⟨e,rfl⟩ := I.edge.surjective e'
    rw [iso_abs_current I]
    exact hf.2 e (fun h => he' ((iso_inSmallCut_iff I e).mp h))
  · intro hf
    refine ⟨(iso_nzFlow_iff I 5 f).mpr hf.1,?_⟩
    intro e he
    have hb := hf.2 (I.edge e) (fun h => he ((iso_inSmallCut_iff I e).mpr h))
    simpa only [iso_abs_current I f] using hb

theorem iso_thresholdLocalized_iff (t c p : ℕ) (f : E → ℤ) :
    ThresholdLocalized G t c p f ↔ ThresholdLocalized H t c p (I.pushCurrent f) := by
  constructor
  · intro hf
    refine ⟨(iso_kirchhoff_iff I f).mp hf.1,?_⟩
    intro e'
    obtain ⟨e,rfl⟩ := I.edge.surjective e'
    rw [iso_abs_current I, ← iso_inCutAtMost_iff I t]
    exact hf.2 e
  · intro hf
    refine ⟨(iso_kirchhoff_iff I f).mpr hf.1,?_⟩
    intro e
    have hb := hf.2 (I.edge e)
    rw [iso_abs_current I, ← iso_inCutAtMost_iff I t] at hb
    exact hb

theorem iso_exists_nzFlow_iff (k : ℕ) :
    (∃ f, IsNZFlow G k f) ↔ ∃ f, IsNZFlow H k f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_, (iso_nzFlow_iff I k f).mp hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨_, (iso_nzFlow_iff I.symm k f).mp hf⟩

theorem iso_exists_localized_iff :
    (∃ f, Localized G f) ↔ ∃ f, Localized H f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_, (iso_localized_iff I f).mp hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨_, (iso_localized_iff I.symm f).mp hf⟩

theorem iso_exists_thresholdLocalized_iff (t c p : ℕ) :
    (∃ f, ThresholdLocalized G t c p f) ↔ ∃ f, ThresholdLocalized H t c p f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_, (iso_thresholdLocalized_iff I t c p f).mp hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨_, (iso_thresholdLocalized_iff I.symm t c p f).mp hf⟩

theorem iso_modularNZ_iff (k : ℕ) (f : E → ZMod k) :
    ModularNZ G k f ↔ ModularNZ H k (I.pushCurrent f) := by
  constructor
  · rintro ⟨hd,hn⟩
    refine ⟨?_,?_⟩
    · intro x'
      obtain ⟨x,rfl⟩ := I.vertex.surjective x'
      rw [iso_divAt I]
      exact hd x
    · intro e'
      obtain ⟨e,rfl⟩ := I.edge.surjective e'
      rw [iso_push_apply]
      cases I.reverse e <;> simp [hn e]
  · rintro ⟨hd,hn⟩
    refine ⟨fun x => ?_,fun e => ?_⟩
    · rw [← iso_divAt I f x]
      exact hd (I.vertex x)
    · have hh := hn (I.edge e)
      rw [iso_push_apply] at hh
      cases h : I.reverse e <;> simpa [h] using hh

theorem iso_exists_modularNZ_iff (k : ℕ) :
    (∃ f, ModularNZ G k f) ↔ ∃ f, ModularNZ H k f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,(iso_modularNZ_iff I k f).mp hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨_,(iso_modularNZ_iff I.symm k f).mp hf⟩

theorem iso_eulerian_iff [Fintype V] [Fintype V'] :
    Eulerian90 G ↔ Eulerian90 H := by
  rw [eulerian_iff_nz2 G, eulerian_iff_nz2 H, iso_exists_nzFlow_iff I]

end GraphSymmetry

section EdgeFlips
variable {V : Type u} {E : Type v}

/-- Arbitrary pointwise orientation changes on the literal same edge carrier. -/
def flipEdges (G : MultiGraph V E) (mask : E → Bool) : MultiGraph V E where
  src e := if mask e then G.dst e else G.src e
  dst e := if mask e then G.src e else G.dst e

def flipEdgeIso (G : MultiGraph V E) (mask : E → Bool) :
    MultiGraphIso G (flipEdges G mask) where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  reverse := mask
  src_eq _ := rfl
  dst_eq _ := rfl

def flipEdgeSet [DecidableEq E] (G : MultiGraph V E) (S : Finset E) : MultiGraph V E :=
  flipEdges G (fun e => decide (e ∈ S))

variable [Fintype E] [DecidableEq V]

theorem flipEdges_cutBound_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ) :
    CutBound (flipEdges G mask) k ↔ CutBound G k :=
  (iso_cutBound_iff (flipEdgeIso G mask) k).symm

theorem flipEdges_inSmallCut_iff (G : MultiGraph V E) (mask : E → Bool) (e : E) :
    InSmallCut (flipEdges G mask) e ↔ InSmallCut G e :=
  (iso_inSmallCut_iff (flipEdgeIso G mask) e).symm

theorem flipEdges_nzFlow_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ) (f : E → ℤ) :
    IsNZFlow (flipEdges G mask) k (fun e => if mask e then -f e else f e) ↔
      IsNZFlow G k f :=
  (iso_nzFlow_iff (flipEdgeIso G mask) k f).symm

theorem flipEdges_localized_iff (G : MultiGraph V E) (mask : E → Bool) (f : E → ℤ) :
    Localized (flipEdges G mask) (fun e => if mask e then -f e else f e) ↔ Localized G f :=
  (iso_localized_iff (flipEdgeIso G mask) f).symm

theorem flipEdges_thresholdLocalized_iff (G : MultiGraph V E) (mask : E → Bool)
    (t c p : ℕ) (f : E → ℤ) :
    ThresholdLocalized (flipEdges G mask) t c p (fun e => if mask e then -f e else f e) ↔
      ThresholdLocalized G t c p f :=
  (iso_thresholdLocalized_iff (flipEdgeIso G mask) t c p f).symm

theorem flipEdges_exists_localized_iff (G : MultiGraph V E) (mask : E → Bool) :
    (∃ f, Localized (flipEdges G mask) f) ↔ ∃ f, Localized G f :=
  (iso_exists_localized_iff (flipEdgeIso G mask)).symm

theorem flipEdgeSet_exists_localized_iff [DecidableEq E] (G : MultiGraph V E) (S : Finset E) :
    (∃ f, Localized (flipEdgeSet G S) f) ↔ ∃ f, Localized G f :=
  flipEdges_exists_localized_iff G _

theorem flipEdges_divAt (G : MultiGraph V E) (mask : E → Bool)
    {R : Type*} [AddCommGroup R] (f : E → R) (x : V) :
    divAt (flipEdges G mask) (fun e => if mask e then -f e else f e) x =
      divAt G f x :=
  iso_divAt (flipEdgeIso G mask) f x

theorem flipEdges_modularNZ_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ)
    (f : E → ZMod k) :
    ModularNZ (flipEdges G mask) k (fun e => if mask e then -f e else f e) ↔
      ModularNZ G k f :=
  (iso_modularNZ_iff (flipEdgeIso G mask) k f).symm

theorem flipEdges_exists_modularNZ_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ) :
    (∃ f, ModularNZ (flipEdges G mask) k f) ↔ ∃ f, ModularNZ G k f :=
  (iso_exists_modularNZ_iff (flipEdgeIso G mask) k).symm

theorem flipEdges_cutEdges_eq (G : MultiGraph V E) (mask : E → Bool) (S : Finset V) :
    cutEdges (flipEdges G mask) S = cutEdges G S := by
  classical
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, flipEdges]
  cases h : mask e <;> simp [h,iff_comm]

theorem flipEdges_bridgeless_iff (G : MultiGraph V E) (mask : E → Bool) :
    Bridgeless (flipEdges G mask) ↔ Bridgeless G :=
  flipEdges_cutBound_iff G mask 2

theorem flipEdges_fourEdgeConnected_iff (G : MultiGraph V E) (mask : E → Bool) :
    FourEdgeConnected (flipEdges G mask) ↔ FourEdgeConnected G :=
  flipEdges_cutBound_iff G mask 4

theorem flipEdges_exists_nzFlow_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ) :
    (∃ f, IsNZFlow (flipEdges G mask) k f) ↔ ∃ f, IsNZFlow G k f :=
  (iso_exists_nzFlow_iff (flipEdgeIso G mask) k).symm

theorem flipEdges_exists_thresholdLocalized_iff (G : MultiGraph V E) (mask : E → Bool)
    (t c p : ℕ) :
    (∃ f, ThresholdLocalized (flipEdges G mask) t c p f) ↔
      ∃ f, ThresholdLocalized G t c p f :=
  (iso_exists_thresholdLocalized_iff (flipEdgeIso G mask) t c p).symm

end EdgeFlips

section Shores
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E) (T : Finset V)

/-- Contract the other shore to none. Retain its internal indices as loops;
    the redundant some-vertices outside T are isolated. -/
def portVertex (T : Finset V) (x : V) : Option V := if x ∈ T then some x else none

def shoreCap : MultiGraph (Option V) E where
  src := portVertex T ∘ G.src
  dst := portVertex T ∘ G.dst

def touches91 (i : E) := G.src i ∈ T ∨ G.dst i ∈ T

omit [Fintype V] in
theorem cap_inside_cut (S : Finset V) (hs : S ⊆ T) :
    cutEdges (shoreCap G T) (S.image some) = cutEdges G S := by
  have key (x : V) : portVertex T x ∈ S.image some ↔ x ∈ S := by
    by_cases hx : x ∈ T
    · simp [portVertex,hx]
    simp [portVertex,hx, show x ∉ S from fun h => hx (hs h)]
  ext e
  simp only [cut_mem90,shoreCap,Function.comp_apply,key]

theorem cap_pull (A : Finset (Option V)) :
    cutEdges (shoreCap G T) A = cutEdges G (Finset.univ.filter fun x => portVertex T x ∈ A) := by
  ext e
  simp only [cut_mem90,shoreCap,Function.comp_apply,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cap_cutBound {k : ℕ} (h : CutBound G k) : CutBound (shoreCap G T) k := by
  intro A hn
  rw [cap_pull] at hn ⊢
  exact h _ hn

theorem cap_small_down (i : E) : InSmallCut (shoreCap G T) i → InSmallCut G i := by
  rintro ⟨A,ha,hc⟩
  rw [cap_pull] at ha hc
  exact ⟨_,ha,hc⟩

omit [Fintype V] in
theorem cut_submod91 (S : Finset V) :
    (cutEdges G (S ∩ T)).card + (cutEdges G (S ∪ T)).card ≤
      (cutEdges G S).card + (cutEdges G T).card := by
  simp only [cutEdges,mixed_card_filter_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : G.src i ∈ S <;> by_cases b : G.dst i ∈ S <;>
    by_cases c : G.src i ∈ T <;> by_cases d : G.dst i ∈ T <;> simp [a,b,c,d]

/- Uncrossing needs the lower bound on nonempty cuts, not connectedness.
    When the union has empty boundary, use the opposite side of S. -/
omit [Fintype V] in
theorem internal_uncross (h : CutBound G 3) (hc : (cutEdges G T).card ≤ 3)
    (i : E) (ha : G.src i ∈ T) (hb : G.dst i ∈ T) (hi : InSmallCut G i) :
    ∃ S ⊆ T, i ∈ cutEdges G S ∧ (cutEdges G S).card ≤ 3 := by
  obtain ⟨S,hs,hk⟩ := hi
  by_cases hu : (cutEdges G (S ∪ T)).Nonempty
  · refine ⟨S ∩ T,Finset.inter_subset_right,?_,?_⟩
    · simpa [cut_mem90,ha,hb] using (show ¬ (G.src i ∈ S ↔ G.dst i ∈ S) from
        (cut_mem90 G S i).mp hs)
    have := h _ hu
    have := cut_submod91 G T S
    omega
  have hcut : cutEdges G (T \ S) = cutEdges G S := by
    ext j
    have hn : j ∉ cutEdges G (S ∪ T) := fun hj => hu ⟨j,hj⟩
    simp only [cut_mem90,Finset.mem_sdiff,Finset.mem_union] at hn ⊢
    tauto
  exact ⟨T \ S,Finset.sdiff_subset,by rwa [hcut],by rwa [hcut]⟩

theorem cap_small_iff (h : CutBound G 3) (hc : (cutEdges G T).card ≤ 3)
    (i : E) (hi : touches91 G T i) :
    InSmallCut (shoreCap G T) i ↔ InSmallCut G i := by
  refine ⟨cap_small_down G T i,fun hs => ?_⟩
  by_cases hh : i ∈ cutEdges G T
  · exact ⟨T.image some,by rwa [cap_inside_cut G T T (Finset.Subset.refl T)],
      by rwa [cap_inside_cut G T T (Finset.Subset.refl T)]⟩
  rw [cut_mem90] at hh
  unfold touches91 at hi
  obtain ⟨S,ht,he,hk⟩ := internal_uncross G T h hc i (by tauto) (by tauto) hs
  exact ⟨S.image some,by rwa [cap_inside_cut G T S ht],by rwa [cap_inside_cut G T S ht]⟩

omit [Fintype V] in
theorem cap_div (f : E → ℤ) (v : V) :
    divAt (shoreCap G T) f (some v) = if v ∈ T then divAt G f v else 0 := by
  have ht (x : V) : portVertex T x = some v ↔ x = v ∧ v ∈ T := by
    unfold portVertex
    split <;> simp_all
    all_goals grind
  by_cases hv : v ∈ T <;> simp [divAt,shoreCap,ht,hv]

omit [Fintype V] in
theorem div_restrict91 (f g : E → ℤ) (hfg : ∀ i, touches91 G T i → f i = g i)
    (v : V) (hv : v ∈ T) : divAt G f v = divAt G g v := by
  unfold divAt
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    split
    · rename_i hi
      exact hfg i (.inl (hi.symm ▸ hv))
    rfl
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i hi
    exact hfg i (.inr (hi.symm ▸ hv))
  rfl

/-- A projection may reset the deleted side's loops to unit currents.
    No change is permitted to any retained current or port. -/
theorem cap_project (h : CutBound G 3) (hc : (cutEdges G T).card ≤ 3)
    (f : E → ℤ) (hf : Localized G f) :
    ∃ g, Localized (shoreCap G T) g ∧ ∀ i, touches91 G T i → g i = f i := by
  classical
  let g := fun i => if touches91 G T i then f i else 1
  have hg (i : E) (hi : touches91 G T i) : g i = f i := by simp [g,hi]
  have hz (v : V) : divAt (shoreCap G T) g (some v) = 0 := by
    rw [cap_div]
    split
    · rename_i hv
      rw [div_restrict91 G T g f hg v hv,hf.1.1]
    rfl
  refine ⟨g,⟨⟨?_,?_⟩,?_⟩,hg⟩
  · rintro (_|v)
    · have ht := div_zero_total (shoreCap G T) g
      simpa [Fintype.sum_option,hz] using ht
    exact hz v
  · intro i
    by_cases hi : touches91 G T i
    · rw [hg i hi]; exact hf.1.2 i
    simp [g,hi]
  intro i hp
  by_cases hi : touches91 G T i
  · rw [hg i hi]
    exact hf.2 i (mt (cap_small_iff G T h hc i hi).mpr hp)
  simp [g,hi]

/-- The gluing direction needs no minimum-cut promise. -/
theorem cap_join (a b : E → ℤ) (ha : Localized (shoreCap G T) a)
    (hb : Localized (shoreCap G Tᶜ) b) (he : ∀ i ∈ cutEdges G T, a i = b i) :
    ∃ f, Localized G f ∧ (∀ i, touches91 G T i → f i = a i) ∧
      ∀ i, touches91 G Tᶜ i → f i = b i := by
  classical
  let f := fun i => if touches91 G T i then a i else b i
  have hl (i : E) (hi : touches91 G T i) : f i = a i := by simp [f,hi]
  have hr (i : E) (hi : touches91 G Tᶜ i) : f i = b i := by
    unfold f
    split
    · rename_i ht
      apply he
      rw [cut_mem90]
      simp only [touches91,Finset.mem_compl] at hi ht
      tauto
    rfl
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,hl,hr⟩
  · intro v
    by_cases hv : v ∈ T
    · rw [div_restrict91 G T f a hl v hv]
      simpa [cap_div,hv] using ha.1.1 (some v)
    have hv' := Finset.mem_compl.mpr hv
    rw [div_restrict91 G Tᶜ f b hr v hv']
    simpa [cap_div,hv] using hb.1.1 (some v)
  · intro i
    unfold f; split
    · exact ha.1.2 i
    exact hb.1.2 i
  intro i hi
  unfold f; split
  · exact ha.2 i (mt (cap_small_down G T i) hi)
  exact hb.2 i (mt (cap_small_down G Tᶜ i) hi)

theorem three_cut_shore_iff (h : CutBound G 3) (hc : (cutEdges G T).card = 3) :
    (∃ f, Localized G f) ↔
    ∃ a b, Localized (shoreCap G T) a ∧ Localized (shoreCap G Tᶜ) b ∧
      ∀ i ∈ cutEdges G T, a i = b i := by
  have hco : cutEdges G Tᶜ = cutEdges G T := by
    ext i
    simp only [cut_mem90,Finset.mem_compl]
    tauto
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨a,ha,h1⟩ := cap_project G T h hc.le f hf
    obtain ⟨b,hb,h2⟩ := cap_project G Tᶜ h (by rw [hco,hc]) f hf
    refine ⟨a,b,ha,hb,fun i hi => ?_⟩
    rw [cut_mem90] at hi
    rw [h1 i,h2 i] <;> simp only [touches91,Finset.mem_compl] <;> tauto
  rintro ⟨a,b,ha,hb,he⟩
  obtain ⟨f,hf,-⟩ := cap_join G T a b ha hb he
  exact ⟨f,hf⟩

end Shores

section OddCutGeometry
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E) (T S : Finset V)

/-- Members of the S cut internal to shore T. -/
def innerCross91 : Finset E :=
  Finset.univ.filter fun e => G.src e ∈ T ∧ G.dst e ∈ T ∧
    ¬ (G.src e ∈ S ↔ G.dst e ∈ S)

theorem corner_sum91 :
    (cutEdges G (T ∩ S)).card + (cutEdges G (T \ S)).card =
    (cutEdges G T).card + 2 * (innerCross91 G T S).card := by
  simp only [cutEdges,innerCross91,mixed_card_filter_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : G.src i ∈ S <;> by_cases b : G.dst i ∈ S <;>
    by_cases c : G.src i ∈ T <;> by_cases d : G.dst i ∈ T <;> simp [a,b,c,d]

theorem corner_lower91 (h : CutBound G 3) (ht : (cutEdges G T).card = 3)
    (h1 : (cutEdges G (T ∩ S)).Nonempty) (h2 : (cutEdges G (T \ S)).Nonempty) :
    2 ≤ (innerCross91 G T S).card := by
  have := h _ h1
  have := h _ h2
  have := corner_sum91 G T S
  omega

variable [Fintype V]

theorem corner_upper91 :
    (innerCross91 G T S).card + (innerCross91 G Tᶜ S).card ≤ (cutEdges G S).card := by
  simp only [cutEdges,innerCross91,mixed_card_filter_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : G.src i ∈ S <;> by_cases b : G.dst i ∈ S <;>
    by_cases c : G.src i ∈ T <;> by_cases d : G.dst i ∈ T <;> simp [a,b,c,d]

/-- Four corners with nonempty boundary are impossible, even without
    assuming the ambient graph is connected. -/
theorem three_cuts_uncrossed (h : CutBound G 3) (ht : (cutEdges G T).card = 3)
    (hs : (cutEdges G S).card = 3) :
    cutEdges G (T ∩ S) = ∅ ∨ cutEdges G (T \ S) = ∅ ∨
    cutEdges G (Tᶜ ∩ S) = ∅ ∨ cutEdges G (Tᶜ \ S) = ∅ := by
  by_contra! hn
  have hco : cutEdges G Tᶜ = cutEdges G T := by
    ext i
    simp only [cut_mem90,Finset.mem_compl]
    tauto
  have := corner_lower91 G T S h ht (hn.1)
    (hn.2.1)
  have := corner_lower91 G Tᶜ S h (by rw [hco,ht]) (hn.2.2.1)
    (hn.2.2.2)
  have := corner_upper91 G T S
  omega
end OddCutGeometry

section PortAlphabet

def legal91 (x : ℤ) : Prop := 1 ≤ |x| ∧ |x| ≤ 4

def balanced91 (x y z : ℤ) : Prop :=
  legal91 x ∧ legal91 y ∧ legal91 z ∧ x + y + z = 0

def alphabet91 : Finset (ℤ × ℤ × ℤ) :=
  let d := (Finset.Icc (-4 : ℤ) 4).erase 0
  (d ×ˢ d ×ˢ d).filter fun t => t.1 + t.2.1 + t.2.2 = 0

theorem mem_alphabet91 (x y z : ℤ) :
    (x,y,z) ∈ alphabet91 ↔ balanced91 x y z := by
  simp only [alphabet91,Finset.mem_filter,Finset.mem_product,Finset.mem_erase,
    Finset.mem_Icc,balanced91,legal91,abs_eq_max_neg]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem alphabet91_size :
    alphabet91.card = 36 ∧ (alphabet91.filter fun t => 0 < t.1).card = 18 := by
  decide +kernel

/-- Net outward currents on a three-cut are an actual signed codeword. -/
theorem three_port_balance {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) (S : Finset V) (a b c : E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc : cutEdges G S = {a,b,c}) (f : E → ℤ) (hf : IsNZFlow G 5 f) :
    (fluxTerm G S a (f a),fluxTerm G S b (f b),fluxTerm G S c (f c)) ∈ alphabet91 := by
  have ok (i : E) (hi : i ∈ cutEdges G S) : legal91 (fluxTerm G S i (f i)) := by
    rw [cut_mem90] at hi
    have h := hf.2 i
    unfold legal91 fluxTerm
    split_ifs <;> first | tauto | (simp only [sub_zero,zero_sub,abs_neg]; omega)
  apply (mem_alphabet91 _ _ _).mpr
  refine ⟨ok a (by simp [hc]),ok b (by simp [hc]),ok c (by simp [hc]),?_⟩
  have hz : ∑ i ∈ cutEdges G S, fluxTerm G S i (f i) = 0 := by
    have ht : ∑ v ∈ S, divAt G f v = 0 := Finset.sum_eq_zero fun v _ => hf.1 v
    rw [← ht,flux_sum]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [cut_mem90,not_not] at hj
    simp [fluxTerm,hj]
  rw [hc,Finset.sum_insert (by simp [hab,hac]),Finset.sum_pair hbc] at hz
  rwa [add_assoc]

/-- A triangle on the far side of the three ports. With the K4 reference
    directions 01,02,03,12,13,23, t is the free current on 12. -/
def portRow91 (x y z t : ℤ) : Fin 6 → ℤ := ![x,y,z,t,x-t,y+t]

theorem portRow91_iff (f : Fin 6 → ℤ) :
    Localized sharpK4 f ↔ balanced91 (f 0) (f 1) (f 2) ∧
      f = portRow91 (f 0) (f 1) (f 2) (f 3) ∧
      legal91 (f 3) ∧ legal91 (f 0 - f 3) ∧ legal91 (f 1 + f 3) := by
  rw [← threshold_342_localized_iff,
    threshold_all_small_iff_nz5 sharpK4 _ sharpK4_all_small_three]
  have k : IsKirchhoffFlow sharpK4 f ↔
      f 0 + f 1 + f 2 = 0 ∧ f 4 = f 0 - f 3 ∧ f 5 = f 1 + f 3 := by
    unfold IsKirchhoffFlow
    simp [Fin.forall_fin_succ,divAt,sharpK4,Fin.sum_univ_succ]
    omega
  have he : f = portRow91 (f 0) (f 1) (f 2) (f 3) ↔
      f 4 = f 0 - f 3 ∧ f 5 = f 1 + f 3 := by
    simp [funext_iff,Fin.forall_fin_succ,portRow91]
  rw [IsNZFlow,k,he]
  simp only [balanced91,legal91,Fin.forall_fin_succ,Fin.forall_fin_zero,
    and_true,Nat.cast_ofNat]
  norm_num
  grind

def triangleChoices (x y : ℤ) : Finset ℤ :=
  let l := max 0 (max x (-y))
  let r := min 0 (min x (-y))
  (((Finset.Icc (l-4) (r+4)).erase 0).erase x).erase (-y)

theorem triangleChoices_mem (x y t : ℤ) :
    t ∈ triangleChoices x y ↔ legal91 t ∧ legal91 (x-t) ∧ legal91 (y+t) := by
  simp only [triangleChoices,Finset.mem_erase,Finset.mem_Icc,legal91,abs_eq_max_neg]
  omega

theorem triangleChoices_card (x y z : ℤ) (h : balanced91 x y z) :
    ((triangleChoices x y).card : ℤ) = 6 - max |x| (max |y| |z|) := by
  simp only [balanced91,legal91,abs_eq_max_neg] at h
  unfold triangleChoices
  dsimp only
  rw [Finset.card_erase_of_mem (by simp only [Finset.mem_erase,Finset.mem_Icc]; omega),
    Finset.card_erase_of_mem (by simp only [Finset.mem_erase,Finset.mem_Icc]; omega),
    Finset.card_erase_of_mem (by simp only [Finset.mem_Icc]; omega),Int.card_Icc]
  simp only [abs_eq_max_neg]
  omega

theorem triangle_extension_exact (x y z : ℤ) (h : balanced91 x y z) (t : ℤ) :
    Localized sharpK4 (portRow91 x y z t) ↔ t ∈ triangleChoices x y := by
  rw [portRow91_iff,triangleChoices_mem]
  change balanced91 x y z ∧ portRow91 x y z t = portRow91 x y z t ∧ _ ↔ _
  simp only [h,true_and]
  rfl

theorem triangle_universal (x y z : ℤ) :
    (∃ f, Localized sharpK4 f ∧ f 0 = x ∧ f 1 = y ∧ f 2 = z) ↔
    (x,y,z) ∈ alphabet91 := by
  rw [mem_alphabet91]
  constructor
  · rintro ⟨f,hf,rfl,rfl,rfl⟩
    exact ((portRow91_iff f).mp hf).1
  intro hb
  have hc := triangleChoices_card x y z hb
  have hn : 2 ≤ (triangleChoices x y).card := by
    unfold balanced91 legal91 at hb
    omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (triangleChoices x y).card by omega)
  exact ⟨_,(triangle_extension_exact x y z hb t).mpr ht,rfl,rfl,rfl⟩
end PortAlphabet

section BundleAnatomy

open Finset
open scoped BigOperators

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]

/-- Actual edge occurrences with a specified unordered endpoint pair. -/
def bundleEdges (G : MultiGraph V E) (a b : V) : Finset E :=
  univ.filter fun e => (G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a)

theorem bundle_mem_iff (G : MultiGraph V E) (a b : V) (e : E) :
    e ∈ bundleEdges G a b ↔ (G.src e = a ∧ G.dst e = b) ∨
      (G.src e = b ∧ G.dst e = a) := by
  simp [bundleEdges]

theorem bundle_cross_iff (G : MultiGraph V E) (a b : V) (S : Finset V)
    (e : E) (he : e ∈ bundleEdges G a b) :
    e ∈ cutEdges G S ↔ ¬ (a ∈ S ↔ b ∈ S) := by
  rw [cut_mem90]
  rcases (bundle_mem_iff G a b e).mp he with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · rw [hs,ht]
  · rw [hs,ht]
    tauto

variable [DecidableEq E]

/-- Keep all edge occurrences outside the bundle, without identifying vertices. -/
def residualBundleGraph (G : MultiGraph V E) (a b : V) :
    MultiGraph V {e : E // e ∉ bundleEdges G a b} :=
  ⟨fun e => G.src e.val,fun e => G.dst e.val⟩

theorem residual_bundle_cut_card (G : MultiGraph V E) (a b : V) (S : Finset V) :
    (cutEdges (residualBundleGraph G a b) S).card =
      ((cutEdges G S) \ bundleEdges G a b).card := by
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    exact Finset.mem_sdiff.mpr ⟨by
      simpa only [cut_mem90,residualBundleGraph] using he,e.property⟩
  · intro e _ f _ h
    exact Subtype.ext h
  · intro e he
    have h := Finset.mem_sdiff.mp he
    refine ⟨⟨e,h.2⟩,?_,rfl⟩
    simpa only [cut_mem90,residualBundleGraph] using h.1

theorem bundle_cut_card (G : MultiGraph V E) (a b : V) (S : Finset V)
    (hs : ¬ (a ∈ S ↔ b ∈ S)) :
    (cutEdges G S).card = (bundleEdges G a b).card +
      (cutEdges (residualBundleGraph G a b) S).card := by
  have hsub : bundleEdges G a b ⊆ cutEdges G S :=
    fun e he => (bundle_cross_iff G a b S e he).mpr hs
  rw [residual_bundle_cut_card]
  exact (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (Nat.add_comm _ _)

/-- The small-cut predicate is exactly the residual separation cost plus
the entire bundle multiplicity. -/
theorem bundle_small_iff_residual (G : MultiGraph V E) (a b : V) (e : E)
    (he : e ∈ bundleEdges G a b) :
    InSmallCut G e ↔ ∃ S : Finset V, ¬ (a ∈ S ↔ b ∈ S) ∧
      (bundleEdges G a b).card + (cutEdges (residualBundleGraph G a b) S).card ≤ 3 := by
  constructor
  · rintro ⟨S,hem,hc⟩
    have hs := (bundle_cross_iff G a b S e he).mp hem
    exact ⟨S,hs,by simpa only [bundle_cut_card G a b S hs] using hc⟩
  · rintro ⟨S,hs,hc⟩
    exact ⟨S,(bundle_cross_iff G a b S e he).mpr hs,
      by simpa only [bundle_cut_card G a b S hs] using hc⟩

theorem bundle_small_same (G : MultiGraph V E) (a b : V) (e q : E)
    (he : e ∈ bundleEdges G a b) (hq : q ∈ bundleEdges G a b) :
    InSmallCut G e ↔ InSmallCut G q := by
  rw [bundle_small_iff_residual G a b e he,bundle_small_iff_residual G a b q hq]

theorem bundle_ge_four_protected (G : MultiGraph V E) (a b : V) (e : E)
    (he : e ∈ bundleEdges G a b) (hm : 4 ≤ (bundleEdges G a b).card) :
    ¬ InSmallCut G e := by
  rw [bundle_small_iff_residual G a b e he]
  rintro ⟨S,hs,hc⟩
  omega

theorem bundle_two_small_iff (G : MultiGraph V E) (a b : V) (e : E)
    (he : e ∈ bundleEdges G a b) (hm : (bundleEdges G a b).card = 2) :
    InSmallCut G e ↔ ∃ S : Finset V, ¬ (a ∈ S ↔ b ∈ S) ∧
      (cutEdges (residualBundleGraph G a b) S).card ≤ 1 := by
  rw [bundle_small_iff_residual G a b e he,hm]
  constructor
  · rintro ⟨S,hs,hc⟩
    exact ⟨S,hs,by omega⟩
  · rintro ⟨S,hs,hc⟩
    exact ⟨S,hs,by omega⟩

theorem bundle_three_small_iff (G : MultiGraph V E) (a b : V) (e : E)
    (he : e ∈ bundleEdges G a b) (hm : (bundleEdges G a b).card = 3) :
    InSmallCut G e ↔ ∃ S : Finset V, ¬ (a ∈ S ↔ b ∈ S) ∧
      (cutEdges (residualBundleGraph G a b) S).card = 0 := by
  rw [bundle_small_iff_residual G a b e he,hm]
  constructor
  · rintro ⟨S,hs,hc⟩
    exact ⟨S,hs,by omega⟩
  · rintro ⟨S,hs,hc⟩
    exact ⟨S,hs,by omega⟩

end BundleAnatomy

section BundleIntervals

open Finset
open scoped BigOperators

theorem bundle_two_integer_values (u z : ℤ) (hu : 2 ≤ u) (hz : |z| ≤ 2*u) :
    ∃ x y : ℤ, (1 ≤ |x| ∧ |x| ≤ u) ∧ (1 ≤ |y| ∧ |y| ≤ u) ∧ x+y=z := by
  have hpos (t : ℤ) (ht : 0 ≤ t) (ht' : t ≤ 2*u) :
      ∃ x y : ℤ, (1 ≤ |x| ∧ |x| ≤ u) ∧ (1 ≤ |y| ∧ |y| ≤ u) ∧ x+y=t := by
    by_cases h0 : t=0
    · refine ⟨1,-1,?_,?_,by omega⟩ <;> norm_num <;> omega
    by_cases h1 : t=1
    · refine ⟨2,-1,?_,?_,by omega⟩ <;> norm_num <;> omega
    by_cases h2 : t ≤ u+1
    · refine ⟨t-1,1,?_,?_,by omega⟩
      · rw [abs_of_nonneg (by omega : 0 ≤ t-1)]
        omega
      · norm_num
        omega
    · refine ⟨u,t-u,?_,?_,by omega⟩
      · rw [abs_of_nonneg (by omega : 0 ≤ u)]
        omega
      · rw [abs_of_nonneg (by omega : 0 ≤ t-u)]
        omega
  by_cases hp : 0 ≤ z
  · exact hpos z hp (by simpa [abs_of_nonneg hp] using hz)
  · obtain ⟨x,y,hx,hy,hs⟩ := hpos (-z) (by omega)
      (by rw [abs_of_nonpos (by omega : z ≤ 0)] at hz; exact hz)
    exact ⟨-x,-y,by simpa using hx,by simpa using hy,by omega⟩

/-- Every integer in the full capacity interval is attained, provided
there are at least two summands and each has magnitude between one and u,
with u at least two. -/
theorem bundle_integer_values_exists (m : ℕ) (u z : ℤ) (hm : 2 ≤ m) (hu : 2 ≤ u)
    (hz : |z| ≤ (m : ℤ)*u) :
    ∃ f : Fin m → ℤ, (∀ i, 1 ≤ |f i| ∧ |f i| ≤ u) ∧ ∑ i, f i = z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction n generalizing z with
  | zero =>
    have h2 : |z| ≤ 2*u := by simpa using hz
    obtain ⟨x,y,hx,hy,hs⟩ := bundle_two_integer_values u z hu h2
    refine ⟨![x,y],?_,?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · simpa [Fin.sum_univ_two] using hs
  | succ n ih =>
    let a : ℤ := if 0 ≤ z then u else -u
    have ha : 1 ≤ |a| ∧ |a| ≤ u := by
      by_cases h : 0 ≤ z <;> simp [a,h,abs_of_nonneg (by omega : 0≤u)] <;> omega
    have hmul : u ≤ ((2+n : ℕ) : ℤ)*u := by
      have hn : (1:ℤ) ≤ ((2+n : ℕ) : ℤ) := by omega
      nlinarith
    have hzB : |z| ≤ ((2+n : ℕ) : ℤ)*u + u := by
      calc
        |z| ≤ ((2+n.succ : ℕ) : ℤ)*u := hz
        _ = ((2+n : ℕ) : ℤ)*u + u := by push_cast; ring
    have hrem : |z-a| ≤ ((2+n : ℕ) : ℤ)*u := by
      rw [abs_le] at hzB ⊢
      push_cast at hmul hzB ⊢
      by_cases h : 0 ≤ z <;> simp [a,h] <;> omega
    obtain ⟨g,hg,hgs⟩ := ih (z-a) (by omega) hrem
    refine ⟨Fin.cons a g,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact hg i
    · change (∑ i : Fin ((2+n)+1), Fin.cons a g i) = z
      rw [Fin.sum_univ_succ]
      simp [hgs]

theorem bundle_integer_values_iff (m : ℕ) (u z : ℤ) (hm : 2 ≤ m) (hu : 2 ≤ u) :
    |z| ≤ (m : ℤ)*u ↔
      ∃ f : Fin m → ℤ, (∀ i, 1 ≤ |f i| ∧ |f i| ≤ u) ∧ ∑ i, f i = z := by
  constructor
  · exact bundle_integer_values_exists m u z hm hu
  · rintro ⟨f,hf,hs⟩
    rw [←hs]
    calc
      |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, u := Finset.sum_le_sum fun i _ => (hf i).2
      _ = (m : ℤ)*u := by simp

end BundleIntervals

section BundleCurrents

open Finset
open scoped BigOperators

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]

/-- Reference orientation from a to b, with signed values for reversed edges. -/
def bundleSign (G : MultiGraph V E) (a : V) (e : E) : ℤ :=
  if G.src e = a then 1 else -1

def bundleNet (G : MultiGraph V E) (a b : V) (f : E → ℤ) : ℤ :=
  ∑ e ∈ bundleEdges G a b, bundleSign G a e * f e

omit [Fintype E] in
theorem bundle_sign_abs (G : MultiGraph V E) (a : V) (e : E) (x : ℤ) :
    |bundleSign G a e * x| = |x| := by
  unfold bundleSign
  split <;> simp

omit [Fintype E] in
theorem bundle_sign_involutive (G : MultiGraph V E) (a : V) (e : E) (x : ℤ) :
    bundleSign G a e * (bundleSign G a e * x) = x := by
  unfold bundleSign
  split <;> simp

/-- Sharp signed current reallocation, preserving all other edge occurrences. -/
theorem bundle_replacement_interval (G : MultiGraph V E) (a b : V)
    (base : E → ℤ) (u z : ℤ)
    (hm : 2 ≤ (bundleEdges G a b).card) (hu : 2 ≤ u) :
    |z| ≤ ((bundleEdges G a b).card : ℤ)*u ↔
      ∃ g : E → ℤ, (∀ e, e ∉ bundleEdges G a b → g e = base e) ∧
        (∀ e ∈ bundleEdges G a b, 1 ≤ |g e| ∧ |g e| ≤ u) ∧ bundleNet G a b g=z := by
  classical
  let B := bundleEdges G a b
  constructor
  · intro hz
    obtain ⟨f,hf,hs⟩ := bundle_integer_values_exists B.card u z hm hu hz
    let idx := B.equivFin
    let g : E → ℤ := fun e =>
      if he : e ∈ B then bundleSign G a e * f (idx ⟨e,he⟩) else base e
    refine ⟨g,?_,?_,?_⟩
    · intro e he
      simp [g,B,he]
    · intro e he
      have hB : e ∈ B := he
      simpa only [g,dite_eq_left hB,bundle_sign_abs] using hf (idx ⟨e,hB⟩)
    · unfold bundleNet
      rw [←hs]
      change (∑ e ∈ B, bundleSign G a e*g e) = ∑ i, f i
      apply Finset.sum_bij (fun e he => idx ⟨e,he⟩)
      · intro e he
        exact Finset.mem_univ _
      · intro e he q hq hi
        exact congrArg Subtype.val (idx.injective hi)
      · intro i _
        exact ⟨(idx.symm i).val,(idx.symm i).property,idx.apply_symm_apply i⟩
      · intro e he
        simp only [g,dite_eq_left he,bundle_sign_involutive]
  · rintro ⟨g,hout,hg,hs⟩
    rw [←hs]
    unfold bundleNet
    calc
      |∑ e ∈ bundleEdges G a b, bundleSign G a e*g e| ≤
          ∑ e ∈ bundleEdges G a b, |bundleSign G a e*g e| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e ∈ bundleEdges G a b, |g e| := by simp only [bundle_sign_abs]
      _ ≤ ∑ _e ∈ bundleEdges G a b, u := Finset.sum_le_sum fun e he => (hg e he).2
      _ = ((bundleEdges G a b).card : ℤ)*u := by simp

theorem bundle_supported_div (G : MultiGraph V E) (a b : V) (hab : a ≠ b)
    (f : E → ℤ) (hout : ∀ e, e ∉ bundleEdges G a b → f e=0) (x : V) :
    divAt G f x =
      ((if a=x then (1:ℤ) else 0)-(if b=x then 1 else 0)) * bundleNet G a b f := by
  unfold divAt bundleNet
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  calc
    (∑ e : E, ((if G.src e=x then f e else 0)-(if G.dst e=x then f e else 0))) =
        ∑ e ∈ bundleEdges G a b,
          ((if G.src e=x then f e else 0)-(if G.dst e=x then f e else 0)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      simp [hout e he]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      rcases (bundle_mem_iff G a b e).mp he with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · by_cases h1 : a=x <;> by_cases h2 : b=x <;>
          simp [bundleSign,hs,ht,h1,h2]
      · by_cases h1 : a=x <;> by_cases h2 : b=x <;>
          simp [bundleSign,hs,ht,h1,h2,hab.symm]
        aesop

/-- Exact Kirchhoff invariance: no orientation assumption on the original
edge occurrences is needed; only the net is preserved. -/
theorem bundle_same_net_div (G : MultiGraph V E) (a b : V) (hab : a ≠ b)
    (f g : E → ℤ) (hout : ∀ e, e ∉ bundleEdges G a b → g e=f e)
    (hnet : bundleNet G a b g = bundleNet G a b f) :
    divAt G g = divAt G f := by
  let d : E → ℤ := fun e => g e-f e
  have hd : ∀ e, e ∉ bundleEdges G a b → d e=0 := by
    intro e he
    simp [d,hout e he]
  have hdnet : bundleNet G a b d=0 := by
    simp only [bundleNet,d,mul_sub,Finset.sum_sub_distrib] at hnet ⊢
    exact sub_eq_zero.mpr hnet
  have hfd : f+d=g := by
    funext e
    simp [d]
  calc
    divAt G g = divAt G (f+d) := by rw [hfd]
    _ = divAt G f + divAt G d := div_add90 G f d
    _ = divAt G f := by
      funext x
      simp [bundle_supported_div G a b hab d hd x,hdnet]

variable [DecidableEq E]

theorem bundle_limit_same (G : MultiGraph V E) (a b : V) (e q : E)
    (he : e ∈ bundleEdges G a b) (hq : q ∈ bundleEdges G a b) :
    edgeLimit G e = edgeLimit G q := by
  have hs := bundle_small_same G a b e q he hq
  by_cases h : InSmallCut G e
  · have hq' := hs.mp h
    simp [edgeLimit,h,hq']
  · have hq' : ¬ InSmallCut G q := fun hh => h (hs.mpr hh)
    simp [edgeLimit,h,hq']

/-- In the actual cut-localized problem both directions of the net test
use one common edge cap (two or four), as all parallel occurrences have
identical cut status. -/
theorem bundle_local_caps_interval (G : MultiGraph V E) (a b : V) (e : E)
    (he : e ∈ bundleEdges G a b) (hm : 2 ≤ (bundleEdges G a b).card)
    (base : E → ℤ) (z : ℤ) :
    |z| ≤ ((bundleEdges G a b).card : ℤ)*edgeLimit G e ↔
      ∃ g : E → ℤ, (∀ q, q ∉ bundleEdges G a b → g q=base q) ∧
        (∀ q ∈ bundleEdges G a b, 1 ≤ |g q| ∧ |g q| ≤ edgeLimit G q) ∧
        bundleNet G a b g=z := by
  have hu : 2 ≤ edgeLimit G e := (limit_bounds G e).1
  rw [bundle_replacement_interval G a b base (edgeLimit G e) z hm hu]
  constructor
  · rintro ⟨g,hout,hg,hnet⟩
    refine ⟨g,hout,?_ ,hnet⟩
    intro q hq
    simpa only [bundle_limit_same G a b e q he hq] using hg q hq
  · rintro ⟨g,hout,hg,hnet⟩
    refine ⟨g,hout,?_ ,hnet⟩
    intro q hq
    simpa only [bundle_limit_same G a b q e hq he] using hg q hq

theorem bundle_localized_reallocation (G : MultiGraph V E) (a b : V) (hab : a ≠ b)
    (f g : E → ℤ) (hf : Localized G f)
    (hout : ∀ q, q ∉ bundleEdges G a b → g q=f q)
    (hbound : ∀ q ∈ bundleEdges G a b, 1 ≤ |g q| ∧ |g q| ≤ edgeLimit G q)
    (hnet : bundleNet G a b g = bundleNet G a b f) :
    Localized G g := by
  obtain ⟨hflow,hcap⟩ := (edgewise90 G f).mp hf
  apply (edgewise90 G g).mpr
  refine ⟨?_,?_⟩
  · intro x
    rw [bundle_same_net_div G a b hab f g hout hnet]
    exact hflow x
  · intro q
    by_cases hq : q ∈ bundleEdges G a b
    · exact hbound q hq
    · simpa only [hout q hq] using hcap q

end BundleCurrents

section MixedFamily91
open scoped BigOperators
open Finset

abbrev FamV91 (n : ℕ) := Fin 2 ⊕ Fin n
abbrev FamE91 (n : ℕ) := Unit ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))

def famGraph91 (n : ℕ) : MultiGraph (FamV91 n) (FamE91 n) where
  src
    | .inl _ => .inl 1
    | .inr (.inl _) => .inl 0
    | .inr (.inr (.inl _)) => .inl 0
    | .inr (.inr (.inr i)) => .inr i
  dst
    | .inl _ => .inl 0
    | .inr (.inl i) => .inr i
    | .inr (.inr (.inl i)) => .inr i
    | .inr (.inr (.inr _)) => .inl 1

def famChord91 (n : ℕ) : FamE91 n := .inl ()
def famLeft91 {n : ℕ} (i : Fin n) : FamE91 n := .inr (.inl i)
def famLeft'91 {n : ℕ} (i : Fin n) : FamE91 n := .inr (.inr (.inl i))
def famRight91 {n : ℕ} (i : Fin n) : FamE91 n := .inr (.inr (.inr i))

def famCrossLeft91 (n : ℕ) (S : Finset (FamV91 n)) : Finset (Fin n) :=
  univ.filter fun i => ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S)

def famCrossRight91 (n : ℕ) (S : Finset (FamV91 n)) : Finset (Fin n) :=
  univ.filter fun i => ¬(Sum.inr i ∈ S ↔ Sum.inl 1 ∈ S)

theorem fam_cut_card (n : ℕ) (S : Finset (FamV91 n)) :
    (cutEdges (famGraph91 n) S).card =
      (if ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) then 1 else 0) +
        2 * (famCrossLeft91 n S).card + (famCrossRight91 n S).card := by
  unfold cutEdges
  rw [mixed_card_filter_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ _ : Unit, if ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) then 1 else 0) +
    ((∑ i : Fin n, if ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S) then 1 else 0) +
      ((∑ i : Fin n, if ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S) then 1 else 0) +
        (∑ i : Fin n, if ¬(Sum.inr i ∈ S ↔ Sum.inl 1 ∈ S) then 1 else 0))) = _
  rw [←mixed_card_filter_sum (fun i : Fin n => ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S)),
    ←mixed_card_filter_sum (fun i : Fin n => ¬(Sum.inr i ∈ S ↔ Sum.inl 1 ∈ S))]
  unfold famCrossLeft91 famCrossRight91
  by_cases h : ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) <;> simp [h] <;> omega

theorem fam_cut_same (n : ℕ) (S : Finset (FamV91 n))
    (h : Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) :
    (cutEdges (famGraph91 n) S).card = 3 * (famCrossLeft91 n S).card := by
  rw [fam_cut_card]
  have heq : famCrossRight91 n S = famCrossLeft91 n S := by
    ext i
    simp only [famCrossLeft91,famCrossRight91,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [heq]
  simp [h]
  omega

theorem fam_cut_separated_sum (n : ℕ) (S : Finset (FamV91 n))
    (h : ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S)) :
    (famCrossLeft91 n S).card + (famCrossRight91 n S).card = n := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => Sum.inr i ∈ S)
  unfold famCrossLeft91 famCrossRight91
  by_cases h0 : Sum.inl 0 ∈ S <;> by_cases h1 : Sum.inl 1 ∈ S <;>
    simp [h0,h1] at h ⊢
  all_goals simp at hpart
  all_goals omega

theorem fam_cut_separated_bounds (n : ℕ) (S : Finset (FamV91 n))
    (h : ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S)) :
    n+1 ≤ (cutEdges (famGraph91 n) S).card ∧
      (cutEdges (famGraph91 n) S).card ≤ 2*n+1 := by
  rw [fam_cut_card]
  have hs := fam_cut_separated_sum n S h
  rw [ite_eq_left h]
  omega

theorem fam_cutBound_three (n : ℕ) (hn : 2 ≤ n) : CutBound (famGraph91 n) 3 := by
  intro S hS
  have hp := Finset.card_pos.mpr hS
  by_cases h : Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S
  · rw [fam_cut_same n S h] at hp ⊢
    omega
  · have hh := (fam_cut_separated_bounds n S h).1
    omega

theorem fam_bridgeless (n : ℕ) (hn : 2 ≤ n) : Bridgeless (famGraph91 n) := by
  intro S hS
  have h := fam_cutBound_three n hn S hS
  omega

theorem fam_chord_protected (n : ℕ) (hn : 3 ≤ n) :
    ¬ InSmallCut (famGraph91 n) (famChord91 n) := by
  rintro ⟨S,he,hcard⟩
  have h : ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) := (Finset.mem_filter.mp he).2
  have hh := (fam_cut_separated_bounds n S h).1
  omega

theorem fam_mid_cut (n : ℕ) (i : Fin n) :
    cutEdges (famGraph91 n) {Sum.inr i} =
      ({famLeft91 i,famLeft'91 i,famRight91 i} : Finset (FamE91 n)) := by
  ext e
  rcases e with _|e
  · simp [cutEdges,famGraph91,famLeft91,famLeft'91,famRight91]
  · rcases e with e|e
    · simp [cutEdges,famGraph91,famLeft91,famLeft'91,famRight91,eq_comm]
    · rcases e with e|e <;> simp [cutEdges,famGraph91,famLeft91,famLeft'91,famRight91,eq_comm]

theorem fam_mid_cut_card (n : ℕ) (i : Fin n) :
    (cutEdges (famGraph91 n) {Sum.inr i}).card = 3 := by
  rw [fam_mid_cut]
  simp [famLeft91,famLeft'91,famRight91]

theorem fam_outside_small (n : ℕ) (e : Fin n ⊕ (Fin n ⊕ Fin n)) :
    InSmallCut (famGraph91 n) (.inr e) := by
  rcases e with i|e
  · refine ⟨{Sum.inr i},?_,?_⟩
    · rw [fam_mid_cut]; simp [famLeft91]
    · rw [fam_mid_cut_card]
  · rcases e with i|i
    · refine ⟨{Sum.inr i},?_,?_⟩
      · rw [fam_mid_cut]; simp [famLeft'91]
      · rw [fam_mid_cut_card]
    · refine ⟨{Sum.inr i},?_,?_⟩
      · rw [fam_mid_cut]; simp [famRight91]
      · rw [fam_mid_cut_card]

theorem fam_mid_degree (n : ℕ) (i : Fin n) : degree90 (famGraph91 n) (.inr i) = 3 := by
  have hs : (univ.filter (fun e => (famGraph91 n).src e = Sum.inr i)) = {famRight91 i} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rcases e with _|e
    · simp [famGraph91,famRight91]
    · rcases e with _|e
      · simp [famGraph91,famRight91]
      · rcases e with _|_ <;> simp [famGraph91,famRight91]
  have hd : (univ.filter (fun e => (famGraph91 n).dst e = Sum.inr i)) =
      ({famLeft91 i,famLeft'91 i} : Finset (FamE91 n)) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rcases e with _|e
    · simp [famGraph91,famLeft91,famLeft'91]
    · rcases e with _|e
      · simp [famGraph91,famLeft91,famLeft'91]
      · rcases e with _|_ <;> simp [famGraph91,famLeft91,famLeft'91]
  unfold degree90
  rw [hs,hd]
  simp [famLeft91,famLeft'91]

theorem fam_mid_odd (n : ℕ) (i : Fin n) : Odd (degree90 (famGraph91 n) (.inr i)) := by
  rw [fam_mid_degree]
  decide

theorem fam_odd_count_ge (n : ℕ) :
    n ≤ (univ.filter (fun v : FamV91 n => Odd (degree90 (famGraph91 n) v))).card := by
  have hs : (univ : Finset (Fin n)).map (Function.Embedding.inr : Fin n ↪ FamV91 n) ⊆
      univ.filter (fun v : FamV91 n => Odd (degree90 (famGraph91 n) v)) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fam_mid_odd n i⟩
  simpa using Finset.card_le_card hs

/-- A nonzero edge subset is an edge-occurrence subgraph; isolated
    vertices are harmless in the cut-bound convention. -/
def famEdgeSubgraph {V : Type u} {E : Type v} (G : MultiGraph V E) (T : Finset E) :
    MultiGraph V {e // e ∈ T} where
  src e := G.src e.val
  dst e := G.dst e.val

def famEdgeEmbed {E : Type v} (T : Finset E) : {e // e ∈ T} ↪ E :=
  ⟨Subtype.val,Subtype.val_injective⟩

section Subgraph
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq E] [DecidableEq V]

omit [DecidableEq E] in
theorem fam_sub_cut_mem (G : MultiGraph V E) (T : Finset E) (S : Finset V)
    (e : {e // e ∈ T}) :
    e ∈ cutEdges (famEdgeSubgraph G T) S ↔ e.val ∈ cutEdges G S := by
  simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

omit [DecidableEq E] in
theorem fam_sub_cut_card_le (G : MultiGraph V E) (T : Finset E) (S : Finset V) :
    (cutEdges (famEdgeSubgraph G T) S).card ≤ (cutEdges G S).card := by
  have hs : (cutEdges (famEdgeSubgraph G T) S).map (famEdgeEmbed T) ⊆ cutEdges G S := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact (fam_sub_cut_mem G T S a).mp ha
  simpa using Finset.card_le_card hs

omit [DecidableEq E] in
theorem fam_sub_four_protected (G : MultiGraph V E) (T : Finset E)
    (h4 : FourEdgeConnected (famEdgeSubgraph G T)) (e : {e // e ∈ T}) :
    ¬ InSmallCut G e.val := by
  rintro ⟨S,he,hS⟩
  have he' := (fam_sub_cut_mem G T S e).mpr he
  have hh := h4 S ⟨e,he'⟩
  have hc := fam_sub_cut_card_le G T S
  omega
end Subgraph

/-- In fact no nonempty edge subgraph of the family is 4-edge-connected.
    Every route edge inherits its ambient 3-cut; the remaining chord alone
    has a cut of size one. -/
theorem fam_no_nonempty_four_subgraph (n : ℕ) (T : Finset (FamE91 n)) (hT : T.Nonempty) :
    ¬FourEdgeConnected (famEdgeSubgraph (famGraph91 n) T) := by
  intro h4
  have hs : T ⊆ {famChord91 n} := by
    intro e he
    rcases e with u|e
    · cases u
      simp [famChord91]
    · exact False.elim (fam_sub_four_protected (famGraph91 n) T h4 ⟨_,he⟩
        (fam_outside_small n e))
  obtain ⟨e,he⟩ := hT
  have heq : e = famChord91 n := Finset.mem_singleton.mp (hs he)
  subst e
  let c : {e // e ∈ T} := ⟨famChord91 n,he⟩
  have hcc : c ∈ cutEdges (famEdgeSubgraph (famGraph91 n) T) {Sum.inl 0} := by
    apply (fam_sub_cut_mem _ _ _ _).mpr
    simp [c,famChord91,cutEdges,famGraph91]
  have hh := h4 {Sum.inl 0} ⟨c,hcc⟩
  have hle : (cutEdges (famEdgeSubgraph (famGraph91 n) T) {Sum.inl 0}).card ≤ T.card := by
    calc
      _ ≤ Fintype.card {e // e ∈ T} := Finset.card_le_univ _
      _ = _ := Fintype.card_coe T
  have ht : T.card ≤ 1 := by simpa using Finset.card_le_card hs
  omega

theorem fam_chord_outside_four_subgraph (n : ℕ) (T : Finset (FamE91 n))
    (hT : famChord91 n ∈ T) : ¬FourEdgeConnected (famEdgeSubgraph (famGraph91 n) T) :=
  fam_no_nonempty_four_subgraph n T ⟨_,hT⟩

theorem fam_divA (n : ℕ) (f : FamE91 n → ℤ) :
    divAt (famGraph91 n) f (.inl 0) =
      (∑ i : Fin n, f (famLeft91 i)) + (∑ i : Fin n, f (famLeft'91 i)) -
        f (famChord91 n) := by
  simp [divAt,famGraph91,famLeft91,famLeft'91,famChord91,Fintype.sum_sum_type]

theorem fam_divB (n : ℕ) (f : FamE91 n → ℤ) :
    divAt (famGraph91 n) f (.inl 1) =
      f (famChord91 n) - ∑ i : Fin n, f (famRight91 i) := by
  simp [divAt,famGraph91,famRight91,famChord91,Fintype.sum_sum_type]

theorem fam_divMid (n : ℕ) (f : FamE91 n → ℤ) (i : Fin n) :
    divAt (famGraph91 n) f (.inr i) =
      f (famRight91 i) - (f (famLeft91 i) + f (famLeft'91 i)) := by
  simp [divAt,famGraph91,famRight91,famLeft91,famLeft'91,Fintype.sum_sum_type]

/-- A boost is confined to the first route, with unit path signs alternating. -/
def famBoost91 {n : ℕ} (b : ℤ) (i : Fin n) : ℤ := if i.val = 0 then b else 0

def famBoostFlow91 (n : ℕ) (b : ℤ) : FamE91 n → ℤ
  | .inl _ => 2+b
  | .inr (.inl i) => mixedPathValue i + famBoost91 b i
  | .inr (.inr (.inl i)) => mixedPathValue i
  | .inr (.inr (.inr i)) => 2*mixedPathValue i + famBoost91 b i

theorem fam_boost_sum (n : ℕ) (hn : 0 < n) (b : ℤ) :
    (∑ i : Fin n, famBoost91 b i) = b := by
  let i0 : Fin n := ⟨0,hn⟩
  rw [Finset.sum_eq_single i0]
  · simp [famBoost91,i0]
  · intro i _ hne
    have hv : i.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [famBoost91,hv]
  · simp

theorem fam_boost_kirchhoff (n : ℕ) (hn : n%2=1) (b : ℤ) :
    IsKirchhoffFlow (famGraph91 n) (famBoostFlow91 n b) := by
  have hpos : 0 < n := by omega
  have hs : (∑ i : Fin n, mixedPathValue i) = 1 := by
    rw [mixed_path_sum]
    simp [hn]
  have hb := fam_boost_sum n hpos b
  intro v
  rcases v with a|i
  · fin_cases a
    · change divAt (famGraph91 n) (famBoostFlow91 n b) (.inl 0) = 0
      rw [fam_divA]
      simp [famBoostFlow91,famLeft91,famLeft'91,famChord91,Finset.sum_add_distrib,hs,hb]
      ring
    · change divAt (famGraph91 n) (famBoostFlow91 n b) (.inl 1) = 0
      rw [fam_divB]
      simp [famBoostFlow91,famRight91,famChord91,Finset.sum_add_distrib,←Finset.mul_sum,hs,hb]
  · rw [fam_divMid]
    simp [famBoostFlow91,famRight91,famLeft91,famLeft'91]
    ring

theorem fam_boost_bounds (n : ℕ) (b : ℤ) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (e : FamE91 n) :
    1 ≤ |famBoostFlow91 n b e| ∧ |famBoostFlow91 n b e| < 5 := by
  rcases e with _|e
  · change 1 ≤ |2+b| ∧ |2+b| < 5
    rw [abs_of_nonneg (by omega)]
    omega
  · rcases e with i|e
    · change 1 ≤ |mixedPathValue i + famBoost91 b i| ∧
          |mixedPathValue i + famBoost91 b i| < 5
      by_cases hi : i.val = 0
      · simp [mixedPathValue,famBoost91,hi]
        rw [abs_of_nonneg (by omega)]
        omega
      · by_cases h : i.val%2=0 <;> norm_num [mixedPathValue,famBoost91,hi,h]
    · rcases e with i|i
      · change 1 ≤ |mixedPathValue i| ∧ |mixedPathValue i| < 5
        by_cases h : i.val%2=0 <;> norm_num [mixedPathValue,h]
      · change 1 ≤ |2*mixedPathValue i + famBoost91 b i| ∧
          |2*mixedPathValue i + famBoost91 b i| < 5
        by_cases hi : i.val = 0
        · simp [mixedPathValue,famBoost91,hi]
          rw [abs_of_nonneg (by omega)]
          omega
        · by_cases h : i.val%2=0 <;> norm_num [mixedPathValue,famBoost91,hi,h]

theorem fam_zero_boost_le_two (n : ℕ) (e : FamE91 n) : |famBoostFlow91 n 0 e| ≤ 2 := by
  rcases e with _|e
  · norm_num [famBoostFlow91]
  · rcases e with i|e
    · by_cases h : i.val%2=0 <;> norm_num [famBoostFlow91,mixedPathValue,famBoost91,h]
    · rcases e with i|i <;> by_cases h : i.val%2=0 <;>
        norm_num [famBoostFlow91,mixedPathValue,famBoost91,h]

theorem fam_boost_NZ5 (k : ℕ) (b : ℤ) (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    IsNZFlow (famGraph91 (2*k+5)) 5 (famBoostFlow91 (2*k+5) b) := by
  exact ⟨fam_boost_kirchhoff _ (by omega) b,fam_boost_bounds _ b hb0 hb2⟩

theorem fam_localized_zero (k : ℕ) :
    Localized (famGraph91 (2*k+5)) (famBoostFlow91 (2*k+5) 0) :=
  ⟨fam_boost_NZ5 k 0 (by omega) (by omega),fun e _ => fam_zero_boost_le_two _ e⟩

/-- The same graph has a legal NZ5 flow at boost 1 or 2, but its protected
    chord then carries 3 or 4, respectively. Localization selects zero. -/
theorem fam_boost_localized_iff (k : ℕ) (b : ℤ) (hb0 : 0 ≤ b) :
    Localized (famGraph91 (2*k+5)) (famBoostFlow91 (2*k+5) b) ↔ b = 0 := by
  constructor
  · intro h
    have hh := h.2 (famChord91 _) (fam_chord_protected _ (by omega))
    change |2+b| ≤ 2 at hh
    rw [abs_of_nonneg (by omega)] at hh
    omega
  · rintro rfl
    exact fam_localized_zero k

theorem fam_mixed_family (k : ℕ) :
    CutBound (famGraph91 (2*k+5)) 3 ∧
    4 ≤ (univ.filter (fun v : FamV91 (2*k+5) => Odd (degree90 (famGraph91 (2*k+5)) v))).card ∧
    ¬InSmallCut (famGraph91 (2*k+5)) (famChord91 (2*k+5)) ∧
    Localized (famGraph91 (2*k+5)) (famBoostFlow91 (2*k+5) 0) ∧
    IsNZFlow (famGraph91 (2*k+5)) 5 (famBoostFlow91 (2*k+5) 1) ∧
    ¬Localized (famGraph91 (2*k+5)) (famBoostFlow91 (2*k+5) 1) := by
  refine ⟨fam_cutBound_three _ (by omega),?_,fam_chord_protected _ (by omega),
    fam_localized_zero k,fam_boost_NZ5 k 1 (by omega) (by omega),?_⟩
  · have h := fam_odd_count_ge (2*k+5)
    omega
  · intro h
    have hh := (fam_boost_localized_iff k 1 (by omega)).mp h
    omega


theorem fam_card_vertices (n : ℕ) : Fintype.card (FamV91 n) = 2+n := by simp [FamV91]

theorem fam_card_edges (n : ℕ) : Fintype.card (FamE91 n) = 1+3*n := by
  simp [FamE91]
  omega

theorem fam_card_strict_growth (k l : ℕ) (hkl : k < l) :
    Fintype.card (FamV91 (2*k+5)) < Fintype.card (FamV91 (2*l+5)) := by
  rw [fam_card_vertices,fam_card_vertices]
  omega

theorem fam_protected_iff_chord (n : ℕ) (hn : 3 ≤ n) (e : FamE91 n) :
    ¬ InSmallCut (famGraph91 n) e ↔ e = famChord91 n := by
  rcases e with u|e
  · cases u
    exact ⟨fun _ => rfl,fun _ => fam_chord_protected n hn⟩
  · constructor
    · intro h
      exact False.elim (h (fam_outside_small n e))
    · intro h
      cases h

theorem fam_not_four (n : ℕ) (hn : 0<n) : ¬FourEdgeConnected (famGraph91 n) := by
  intro h4
  let i : Fin n := ⟨0,hn⟩
  have hnon : (cutEdges (famGraph91 n) {Sum.inr i}).Nonempty :=
    Finset.card_pos.mp (by rw [fam_mid_cut_card]; decide)
  have h := h4 {Sum.inr i} hnon
  rw [fam_mid_cut_card] at h
  omega

theorem fam_ordinary_wrong_four (k : ℕ) :
    IsNZFlow (famGraph91 (2*k+5)) 5 (famBoostFlow91 (2*k+5) 2) ∧
    famBoostFlow91 (2*k+5) 2 (famChord91 (2*k+5)) = 4 ∧
    ¬Localized (famGraph91 (2*k+5)) (famBoostFlow91 (2*k+5) 2) := by
  refine ⟨fam_boost_NZ5 k 2 (by omega) (by omega),rfl,?_⟩
  intro h
  have hh := (fam_boost_localized_iff k 2 (by omega)).mp h
  omega

end MixedFamily91

/- A second, triangular realization. Every cell now needs a value above
    two somewhere, even though the chord is protected. -/
section Petals
abbrev PetV (n : ℕ) := Bool ⊕ (Fin n × Fin 3)
abbrev PetE (n : ℕ) := Unit ⊕ (Fin n × Fin 6)

def petSrc {n : ℕ} (i : Fin n) : Fin 6 → PetV n :=
  ![.inl false,.inl false,.inl true,.inr (i,0),.inr (i,0),.inr (i,1)]
def petDst {n : ℕ} (i : Fin n) : Fin 6 → PetV n :=
  ![.inr (i,0),.inr (i,1),.inr (i,2),.inr (i,1),.inr (i,2),.inr (i,2)]
def petals (n : ℕ) : MultiGraph (PetV n) (PetE n) where
  src := Sum.elim (fun _ => .inl true) fun ij => petSrc ij.1 ij.2
  dst := Sum.elim (fun _ => .inl false) fun ij => petDst ij.1 ij.2

variable {n : ℕ}
def toll91 (a b : Bool) : ℕ := if a = b then 0 else 1
def cost91 (a b x y z : Bool) : ℕ :=
  toll91 a x + toll91 a y + toll91 b z + toll91 x y + toll91 x z + toll91 y z

theorem cost_bounds91 : ∀ a b x y z,
    (a ≠ b → 1 ≤ cost91 a b x y z) ∧
    (a = b → cost91 a b x y z = 0 ∨ 3 ≤ cost91 a b x y z) := by decide

def cellCost (S : Finset (PetV n)) (i : Fin n) :=
  cost91 (decide (.inl false ∈ S)) (decide (.inl true ∈ S))
    (decide (.inr (i,0) ∈ S)) (decide (.inr (i,1) ∈ S)) (decide (.inr (i,2) ∈ S))

theorem petals_cut (S : Finset (PetV n)) :
    (cutEdges (petals n) S).card =
    (if ¬ (Sum.inl true ∈ S ↔ Sum.inl false ∈ S) then 1 else 0) + ∑ i, cellCost S i := by
  unfold cutEdges
  rw [mixed_card_filter_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh (x y : PetV n) : (if ¬ (x ∈ S ↔ y ∈ S) then 1 else 0 : ℕ) =
      toll91 (decide (x ∈ S)) (decide (y ∈ S)) := by
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> simp [toll91,a,b]
  simp only [hh]
  norm_num [Fin.sum_univ_succ,cellCost,cost91,petals,petSrc,petDst,add_assoc]
  rfl

theorem petals_chord_bound (S : Finset (PetV n)) (h : Sum.inl () ∈ cutEdges (petals n) S) :
    n+1 ≤ (cutEdges (petals n) S).card := by
  rw [cut_mem90] at h
  change ¬ (Sum.inl true ∈ S ↔ Sum.inl false ∈ S) at h
  have hn : decide (Sum.inl false ∈ S) ≠ decide (Sum.inl true ∈ S) := by
    simp; tauto
  have hc : ∑ _ : Fin n, (1 : ℕ) ≤ ∑ i, cellCost S i :=
    Finset.sum_le_sum fun i _ => (cost_bounds91 _ _ _ _ _).1 hn
  rw [petals_cut,ite_eq_left h]
  simpa [add_comm] using Nat.add_le_add_left hc 1

theorem petals_three (hn : 3 ≤ n) : CutBound (petals n) 3 := by
  intro S hs
  by_cases h : Sum.inl () ∈ cutEdges (petals n) S
  · have := petals_chord_bound S h; omega
  rw [cut_mem90,not_not] at h
  change Sum.inl true ∈ S ↔ Sum.inl false ∈ S at h
  have he : decide (Sum.inl false ∈ S) = decide (Sum.inl true ∈ S) := by simp [h]
  have hp := Finset.card_pos.mpr hs
  rw [petals_cut] at hp ⊢
  simp only [h,iff_self,not_true_eq_false,ite_false,zero_add] at hp ⊢
  by_contra! ht
  have hz (i : Fin n) : cellCost S i = 0 := by
    have hu : cellCost S i ≤ ∑ j, cellCost S j :=
      Finset.single_le_sum (f := cellCost S) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hh : cellCost S i = 0 ∨ 3 ≤ cellCost S i := (cost_bounds91 _ _ _ _ _).2 he
    omega
  simp [hz] at hp

theorem petals_mid (i : Fin n) (j : Fin 3) :
    (cutEdges (petals n) {Sum.inr (i,j)}).card = 3 := by
  rw [petals_cut, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · fin_cases j <;> norm_num [cellCost,cost91,toll91]
  intro l _ hl
  simp [cellCost,hl,cost91,toll91]

theorem petals_small (i : Fin n) (j : Fin 6) : InSmallCut (petals n) (.inr (i,j)) := by
  have hx : ∃ k : Fin 3, Sum.inr (i,j) ∈ cutEdges (petals n) {Sum.inr (i,k)} := by
    fin_cases j
    · exact ⟨0,by simp [cut_mem90,petals,petSrc,petDst]⟩
    · exact ⟨1,by simp [cut_mem90,petals,petSrc,petDst]⟩
    · exact ⟨2,by simp [cut_mem90,petals,petSrc,petDst]⟩
    · exact ⟨1,by simp [cut_mem90,petals,petSrc,petDst]⟩
    · exact ⟨2,by simp [cut_mem90,petals,petSrc,petDst]⟩
    · exact ⟨2,by simp [cut_mem90,petals,petSrc,petDst]⟩
  obtain ⟨k,hk⟩ := hx
  exact ⟨_,hk,(petals_mid i k).le⟩

def petRow (f : PetE n → ℤ) (i : Fin n) (j : Fin 6) := f (.inr (i,j))

theorem pet_div_cell (f : PetE n → ℤ) (i : Fin n) (k : Fin 3) :
    divAt (petals n) f (.inr (i,k)) = divAt sharpK4 (petRow f i) k.succ := by
  unfold divAt
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hs (j : Fin n) (hj : j ≠ i) (a : Fin 6) :
      petSrc j a ≠ .inr (i,k) ∧ petDst j a ≠ .inr (i,k) := by
    fin_cases a <;> simp [petSrc,petDst,hj]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · fin_cases k <;> norm_num [petals,petSrc,petDst,sharpK4,petRow,Fin.sum_univ_succ]
  · intro j _ hj; simp [petals,fun a => (hs j hj a).2]
  · intro j _ hj; simp [petals,fun a => (hs j hj a).1]

theorem pet_row_kirchhoff (f : PetE n → ℤ) (hf : IsKirchhoffFlow (petals n) f) (i : Fin n) :
    IsKirchhoffFlow sharpK4 (petRow f i) := by
  have hz (k : Fin 3) : divAt sharpK4 (petRow f i) k.succ = 0 :=
    (pet_div_cell f i k).symm.trans (hf _)
  intro v
  refine Fin.cases ?_ hz v
  have ht := div_zero_total sharpK4 (petRow f i)
  rw [Fin.sum_univ_succ] at ht
  simpa [hz] using ht

theorem petals_forced_three (f : PetE n → ℤ) (hf : IsNZFlow (petals n) 5 f) (i : Fin n) :
    ∃ j, 3 ≤ |f (.inr (i,j))| := by
  by_contra! hn
  apply sharpK4_no_nz3
  exact ⟨_,pet_row_kirchhoff f hf.1 i,fun j => ⟨(hf.2 _).1,by simpa [petRow] using hn j⟩⟩

def petFlow (n : ℕ) : PetE n → ℤ :=
  Sum.elim (fun _ => 2) fun ij => mixedPathValue ij.1 * (![1,1,-2,-2,3,-1] : Fin 6 → ℤ) ij.2

theorem pet_flow_kirchhoff (hn : n % 2 = 1) : IsKirchhoffFlow (petals n) (petFlow n) := by
  have hs : (∑ i : Fin n, mixedPathValue i) = 1 := by
    rw [mixed_path_sum]; simp [hn]
  rintro (a|⟨i,j⟩)
  · cases a <;> simp [divAt,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fin.sum_univ_succ,petals,petSrc,petDst,petFlow,Finset.sum_add_distrib,
      ← Finset.sum_mul,hs]
  rw [pet_div_cell]
  fin_cases j <;> norm_num [divAt,sharpK4,petRow,petFlow,Fin.sum_univ_succ] <;> ring

theorem petals_localized (hn : n % 2 = 1) : Localized (petals n) (petFlow n) := by
  refine ⟨⟨pet_flow_kirchhoff hn,?_⟩,?_⟩
  · rintro (a|⟨i,j⟩)
    · simp [petFlow]
    fin_cases j <;> norm_num [petFlow,mixedPathValue] <;> split_ifs <;> norm_num
  rintro (a|⟨i,j⟩) h
  · simp [petFlow]
  exact (h (petals_small i j)).elim

theorem petals_chord_protected (hn : 3 ≤ n) : ¬ InSmallCut (petals n) (.inl ()) := by
  rintro ⟨S,h,hs⟩
  have := petals_chord_bound S h
  omega

theorem petals_separation (k : ℕ) :
    let r := 2*k+5
    CutBound (petals r) 3 ∧ Localized (petals r) (petFlow r) ∧
    ¬ InSmallCut (petals r) (.inl ()) ∧
    ∀ f, Localized (petals r) f → ∀ i : Fin r, ∃ j, InSmallCut (petals r) (.inr (i,j)) ∧
      3 ≤ |f (.inr (i,j))| := by
  dsimp only
  refine ⟨petals_three (by omega),petals_localized (by omega),
    petals_chord_protected (by omega),?_⟩
  intro f hf i
  obtain ⟨j,hj⟩ := petals_forced_three f hf.1 i
  exact ⟨j,petals_small i j,hj⟩

theorem petals_no_four (T : Finset (PetE n)) (ht : T.Nonempty) :
    ¬ FourEdgeConnected (famEdgeSubgraph (petals n) T) := by
  intro h4
  have hs : T ⊆ {Sum.inl ()} := by
    rintro (u|⟨i,j⟩) he
    · cases u; simp
    exact (fam_sub_four_protected (petals n) T h4 ⟨_,he⟩ (petals_small i j)).elim
  obtain ⟨e,he⟩ := ht
  have heq := Finset.mem_singleton.mp (hs he)
  subst e
  let c : {e // e ∈ T} := ⟨.inl (),he⟩
  have hx : c ∈ cutEdges (famEdgeSubgraph (petals n) T) {Sum.inl true} := by
    apply (fam_sub_cut_mem _ _ _ _).mpr
    simp [c,cut_mem90,petals]
  have hh := h4 _ ⟨c,hx⟩
  have hu := hh.trans (Finset.card_le_univ _)
  rw [Fintype.card_coe] at hu
  have ht' : T.card ≤ 1 := by simpa using Finset.card_le_card hs
  omega

theorem petals_loopless (e : PetE n) : (petals n).src e ≠ (petals n).dst e := by
  rcases e with u|⟨i,j⟩
  · simp [petals]
  fin_cases j <;> simp [petals,petSrc,petDst]

theorem petals_degree (i : Fin n) (j : Fin 3) :
    degree90 (petals n) (.inr (i,j)) = 3 := by
  refine Eq.trans ?_ (petals_mid i j)
  unfold degree90 cutEdges
  simp only [mixed_card_filter_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have := petals_loopless e
  simp only [Finset.mem_singleton]
  split_ifs <;> first | rfl | grind

theorem petals_many_odd (n : ℕ) :
    3*n ≤ (Finset.univ.filter fun v => Odd (degree90 (petals n) v)).card := by
  have hs : (Finset.univ : Finset (Fin n × Fin 3)).map
      (Function.Embedding.inr : (Fin n × Fin 3) ↪ PetV n) ⊆
      Finset.univ.filter (fun v => Odd (degree90 (petals n) v)) := by
    intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Function.Embedding.inr_apply,petals_degree]; decide⟩
  simpa [mul_comm] using Finset.card_le_card hs
end Petals

end NextRiemannChallenge.CampaignXXXIPhaseThree
