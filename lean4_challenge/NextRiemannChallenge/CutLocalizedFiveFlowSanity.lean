module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CutLocalizedFiveFlow
public import NextRiemannChallenge.CampaignXXXIPhaseOne
public import NextRiemannChallenge.CampaignXXXIPhaseTwo
public import NextRiemannChallenge.CampaignXXXIPhaseThree
public import Mathlib.Algebra.BigOperators.Ring.Nat
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CutLocalizedFiveFlow
universe u v w z
def toFrozenGraph {V : Type u} {E : Type v} (G : MultiGraph V E) :
    CampaignXXXI.MultiGraph V E := ⟨G.src, G.dst⟩
def ofFrozenGraph {V : Type u} {E : Type v} (G : CampaignXXXI.MultiGraph V E) :
    MultiGraph V E := ⟨G.src, G.dst⟩

section Identity
variable {V : Type u} {E : Type v}

theorem spec_to_of (G : CampaignXXXI.MultiGraph V E) : toFrozenGraph (ofFrozenGraph G) = G := rfl
theorem spec_of_to (G : MultiGraph V E) : ofFrozenGraph (toFrozenGraph G) = G := rfl

variable [Fintype E] [DecidableEq V] (G : MultiGraph V E)

theorem standalone_cutEdges_frozen (S : Finset V) :
    cutEdges G S = CampaignXXXI.cutEdges (toFrozenGraph G) S := rfl
theorem standalone_cutBound_iff_frozen (k : ℕ) :
    CutBound G k ↔ CampaignXXXI.CutBound (toFrozenGraph G) k := Iff.rfl
theorem standalone_bridgeless_iff_frozen :
    Bridgeless G ↔ CampaignXXXI.Bridgeless (toFrozenGraph G) := Iff.rfl
theorem standalone_four_iff_frozen :
    FourEdgeConnected G ↔ CampaignXXXI.FourEdgeConnected (toFrozenGraph G) := Iff.rfl
theorem standalone_inSmallCut_iff_frozen (e : E) :
    InSmallCut G e ↔ CampaignXXXI.InSmallCut (toFrozenGraph G) e := Iff.rfl
theorem standalone_divAt_frozen {R : Type*} [AddCommGroup R] (f : E → R) (x : V) :
    divAt G f x = CampaignXXXI.divAt (toFrozenGraph G) f x := rfl
theorem standalone_kirchhoff_iff_frozen (f : E → ℤ) :
    IsKirchhoffFlow G f ↔ CampaignXXXI.IsKirchhoffFlow (toFrozenGraph G) f := Iff.rfl
theorem standalone_nz_iff_frozen (k : ℕ) (f : E → ℤ) :
    IsNZFlow G k f ↔ CampaignXXXI.IsNZFlow (toFrozenGraph G) k f := Iff.rfl
theorem standalone_localized_iff_frozen (f : E → ℤ) :
    Localized G f ↔ CampaignXXXI.Localized (toFrozenGraph G) f := Iff.rfl
theorem standalone_modular_iff_frozen (k : ℕ) (f : E → ZMod k) :
    ModularNZ G k f ↔ CampaignXXXI.ModularNZ (toFrozenGraph G) k f := Iff.rfl
end Identity

theorem standalone_cutLocalizedFiveFlow_iff_frozen :
    CutLocalizedFiveFlow.{u,v} ↔ CampaignXXXI.CutLocalizedFiveFlow.{u,v} := by
  constructor
  · intro h A B _ _ _ H
    exact h A B (ofFrozenGraph H)
  intro h A B _ _ _ H
  exact h A B (toFrozenGraph H)

theorem standalone_tutteFlow_iff_frozen (r k : ℕ) :
    TutteFlow.{u,v} r k ↔ CampaignXXXI.TutteFlow.{u,v} r k := by
  constructor
  · intro h A B _ _ _ H
    exact h A B (ofFrozenGraph H)
  intro h A B _ _ _ H
  exact h A B (toFrozenGraph H)

theorem standalone_tutteFiveFlow_iff_frozen :
    TutteFiveFlow.{u,v} ↔ CampaignXXXI.TutteFiveFlow.{u,v} :=
  standalone_tutteFlow_iff_frozen 2 5

theorem standalone_tutteThreeFlow_iff_frozen :
    TutteThreeFlow.{u,v} ↔ CampaignXXXI.TutteThreeFlow.{u,v} :=
  standalone_tutteFlow_iff_frozen 4 3

theorem standalone_modularTutteFlow_iff_frozen (r k : ℕ) :
    ModularTutteFlow.{u,v} r k ↔ CampaignXXXI.ModularTutteFlow.{u,v} r k := by
  constructor
  · intro h A B _ _ _ H
    exact h A B (ofFrozenGraph H)
  intro h A B _ _ _ H
  exact h A B (toFrozenGraph H)

theorem spec_implies_tutteFiveFlow (h : CutLocalizedFiveFlow.{u,v}) : TutteFiveFlow.{u,v} := by
  intro V E _ _ _ G hb
  obtain ⟨f,hf⟩ := h V E G hb
  exact ⟨f,hf.1⟩

theorem spec_implies_tutteThreeFlow (h : CutLocalizedFiveFlow.{u,v}) : TutteThreeFlow.{u,v} := by
  intro V E _ _ _ G ht
  obtain ⟨f,hf⟩ := h V E G (fun S hs => le_trans (by decide : 2 ≤ 4) (ht S hs))
  refine ⟨f,hf.1.1,fun i => ⟨(hf.1.2 i).1,?_⟩⟩
  have hn : ¬ InSmallCut G i := by
    rintro ⟨S,hi,hc⟩
    have := ht S ⟨i,hi⟩
    omega
  have := hf.2 i hn
  omega

theorem spec_tutte_iff_modular (r k : ℕ) [NeZero k] :
    TutteFlow.{u,v} r k ↔ ModularTutteFlow.{u,v} r k :=
  (standalone_tutteFlow_iff_frozen r k).trans ((CampaignXXXI.tutte_iff_modular r k).trans
    (standalone_modularTutteFlow_iff_frozen r k).symm)

theorem spec_implies_zmodFive (h : CutLocalizedFiveFlow.{u,v}) :
    ModularTutteFlow.{u,v} 2 5 := (spec_tutte_iff_modular 2 5).mp (spec_implies_tutteFiveFlow h)

theorem spec_implies_zmodThree (h : CutLocalizedFiveFlow.{u,v}) :
    ModularTutteFlow.{u,v} 4 3 := (spec_tutte_iff_modular 4 3).mp (spec_implies_tutteThreeFlow h)

section Components
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E)

/-- A union of undirected components, characterized without picking paths. -/
def ClosedShore (S : Finset V) := ∀ e, G.src e ∈ S ↔ G.dst e ∈ S

def Connected := Nonempty V ∧ ∀ S : Finset V, ClosedShore G S → S.Nonempty → ∀ v : V, v ∈ S
def Loopless := ∀ e, G.src e ≠ G.dst e

open scoped Classical in
noncomputable def component (x : V) : Finset V :=
  Finset.univ.filter fun y => ∀ A, ClosedShore G A → (x ∈ A ↔ y ∈ A)

omit [Fintype E] in
theorem mem_component (x y : V) :
    y ∈ component G x ↔ ∀ A, ClosedShore G A → (x ∈ A ↔ y ∈ A) := by
  classical
  simp [component]

omit [Fintype E] in
theorem self_component (x : V) : x ∈ component G x :=
  (mem_component G x x).mpr (by simp)

omit [Fintype E] in
theorem component_closed (x : V) : ClosedShore G (component G x) := by
  intro e
  rw [mem_component,mem_component]
  exact ⟨fun h A hc => (h A hc).trans (hc e),fun h A hc => (h A hc).trans (hc e).symm⟩

omit [Fintype E] in
theorem component_eq {x y : V} (hy : y ∈ component G x) : component G y = component G x := by
  ext z
  rw [mem_component,mem_component]
  have he := (mem_component G x y).mp hy
  exact ⟨fun h A hc => (he A hc).trans (h A hc),fun h A hc => (he A hc).symm.trans (h A hc)⟩

omit [Fintype E] in
theorem component_endpoints (e : E) : component G (G.src e) = component G (G.dst e) :=
  component_eq G ((component_closed G (G.dst e) e).mpr (self_component G _))

variable {S : Finset V}
abbrev PieceEdge (S : Finset V) := {i : E // G.src i ∈ S ∧ G.src i ≠ G.dst i}

/-- Trim the loops and retain exactly the edge occurrences on the shore.
    No change of edge universes, bundling, or dummy vertices. -/
def piece (hS : ClosedShore G S) : MultiGraph S (PieceEdge G S) where
  src i := ⟨G.src i.val,i.property.1⟩
  dst i := ⟨G.dst i.val,(hS i.val).mp i.property.1⟩

variable (hS : ClosedShore G S)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem piece_loopless : Loopless (piece G hS) := by
  intro i he
  exact i.property.2 (congrArg Subtype.val he)

def pushSet92 (A : Finset S) : Finset V := A.map (Function.Embedding.subtype _)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem pushSet_mem92 (A : Finset S) (x : S) :
    x.val ∈ pushSet92 A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp h
    exact (show y = x from Subtype.ext he) ▸ hy
  exact fun h => Finset.mem_map.mpr ⟨x,h,rfl⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem pushSet_sub92 (A : Finset S) : pushSet92 A ⊆ S := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
  exact x.property

omit [Fintype V] in
theorem piece_edge_mem (A : Finset S) (i : PieceEdge G S) :
    i ∈ cutEdges (piece G hS) A ↔ i.val ∈ cutEdges G (pushSet92 A) := by
  have h1 := pushSet_mem92 A ((piece G hS).src i)
  have h2 := pushSet_mem92 A ((piece G hS).dst i)
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← h1,← h2]; rfl

omit [Fintype V] in
theorem piece_cut_exact (A : Finset S) :
    (cutEdges (piece G hS) A).map (Function.Embedding.subtype _) =
    cutEdges G (pushSet92 A) := by
  ext i
  constructor
  · intro hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hi
    exact (piece_edge_mem G hS A e).mp he
  intro hi
  have hc := (Finset.mem_filter.mp hi).2
  have hs : G.src i ∈ S := by
    by_contra hn
    exact hc ⟨fun h => (hn (pushSet_sub92 A h)).elim,
      fun h => (hn ((hS i).mpr (pushSet_sub92 A h))).elim⟩
  have hn : G.src i ≠ G.dst i := fun he => hc (by rw [he])
  let j : PieceEdge G S := ⟨i,hs,hn⟩
  exact Finset.mem_map.mpr ⟨j,(piece_edge_mem G hS A j).mpr hi,rfl⟩

omit [Fintype V] in
theorem piece_cutBound {k : ℕ} (h : CutBound G k) : CutBound (piece G hS) k := by
  intro A hn
  have he := congrArg Finset.card (piece_cut_exact G hS A)
  rw [Finset.card_map] at he
  rw [he]
  apply h
  exact Finset.card_pos.mp (he ▸ Finset.card_pos.mpr hn)

omit [Fintype V] in
theorem piece_small_iff (i : PieceEdge G S) :
    InSmallCut (piece G hS) i ↔ InSmallCut G i.val := by
  constructor
  · rintro ⟨A,hi,hc⟩
    exact ⟨pushSet92 A,(piece_edge_mem G hS A i).mp hi,by
      rw [←piece_cut_exact G hS,Finset.card_map]; exact hc⟩
  rintro ⟨A,hi,hc⟩
  let B : Finset S := Finset.univ.filter fun x : S => x.val ∈ A
  have hm (j : PieceEdge G S) :
      j ∈ cutEdges (piece G hS) B ↔ j.val ∈ cutEdges G A := by
    simp only [cutEdges,B,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  refine ⟨B,(hm i).mpr hi,?_⟩
  have hsub : (cutEdges (piece G hS) B).map (Function.Embedding.subtype _) ⊆ cutEdges G A := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
    exact (hm a).mp ha
  simpa only [Finset.card_map] using (Finset.card_le_card hsub).trans hc

omit [Fintype V] in
theorem spec_closed_iff (A : Finset V) : ClosedShore G A ↔ cutEdges G A = ∅ := by
  constructor
  · intro h; ext i; simp [cutEdges,h i]
  intro h i
  by_contra hn
  have hi : i ∈ cutEdges G A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  simp [h] at hi

omit [Fintype E] in
theorem connected_iff_component :
    Connected G ↔ Nonempty V ∧ ∀ x y : V, y ∈ component G x := by
  constructor
  · intro h
    exact ⟨h.1,fun x y => h.2 _ (component_closed G x) ⟨x,self_component G x⟩ y⟩
  rintro ⟨h,hc⟩
  exact ⟨h,fun A ha ⟨x,hx⟩ y => ((mem_component G x y).mp (hc x y) A ha).mp hx⟩

theorem piece_connected (x : V) : Connected (piece G (component_closed G x)) := by
  refine ⟨⟨⟨x,self_component G x⟩⟩,?_⟩
  rintro A ha ⟨y,hy⟩ z
  have h1 := (spec_closed_iff _ A).mp ha
  have h2 := piece_cut_exact G (component_closed G x) A
  rw [h1,Finset.map_empty] at h2
  have hp := (spec_closed_iff _ _).mpr h2.symm
  have h3 := (mem_component G x y.val).mp y.property (pushSet92 A) hp
  have h4 := (mem_component G x z.val).mp z.property (pushSet92 A) hp
  exact (pushSet_mem92 A z).mp (h4.mp (h3.mpr ((pushSet_mem92 A y).mpr hy)))

/-- A current on the ambient edge type with obligations on just this region.
    Loops outside or inside the region can always be normalized to one. -/
def SolvesOn (S : Finset V) (f : E → ℤ) : Prop :=
  (∀ v ∈ S, divAt G f v = 0) ∧
  ∀ e, G.src e ∈ S → G.src e ≠ G.dst e →
    (1 ≤ |f e| ∧ |f e| < 5) ∧ (¬ InSmallCut G e → |f e| ≤ 2)

omit [Fintype V] in
theorem piece_div (v : S) (f : E → ℤ) :
    divAt (piece G hS) (fun i => f i.val) v = divAt G f v.val := by
  classical
  let p := fun i => G.src i ∈ S ∧ G.src i ≠ G.dst i
  let g := fun i => (if G.src i = v.val then f i else 0) -
    (if G.dst i = v.val then f i else 0)
  have hr : (∑ i ∈ Finset.univ.filter p, g i) = ∑ i, g i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : ¬ p i := fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    by_cases hloop : G.src i = G.dst i
    · simp [g,hloop]
    have hs : G.src i ∉ S := fun h => hn ⟨h,hloop⟩
    have ha : G.src i ≠ v.val := fun h => hs (h.symm ▸ v.property)
    have hb : G.dst i ≠ v.val := fun h => hs ((hS i).mpr (h.symm ▸ v.property))
    simp [g,ha,hb]
  rw [Finset.sum_subtype (p := p) _ (by simp) g] at hr
  unfold divAt
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ hr
  apply Finset.sum_congr rfl
  intro i _
  simp only [piece,Subtype.ext_iff,g]

omit [Fintype V] in
theorem piece_localized_iff (f : E → ℤ) :
    Localized (piece G hS) (fun i => f i.val) ↔ SolvesOn G S f := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_,fun e he hn => ?_⟩
    · exact (piece_div G hS ⟨v,hv⟩ f).symm.trans (h.1.1 _)
    let i : PieceEdge G S := ⟨e,he,hn⟩
    exact ⟨h.1.2 i,fun ha => h.2 i (mt (piece_small_iff G hS i).mp ha)⟩
  intro h
  refine ⟨⟨fun v => (piece_div G hS v f).trans (h.1 _ v.property),fun i => ?_⟩,
    fun i hi => ?_⟩
  · exact (h.2 _ i.property.1 i.property.2).1
  exact (h.2 _ i.property.1 i.property.2).2 (mt (piece_small_iff G hS i).mpr hi)

omit [Fintype V] in
theorem piece_exists_iff :
    (∃ g, Localized (piece G hS) g) ↔ ∃ f, SolvesOn G S f := by
  constructor
  · rintro ⟨g,hg⟩
    let f := fun i => if hi : G.src i ∈ S ∧ G.src i ≠ G.dst i then g ⟨i,hi⟩ else 1
    have he : (fun i : PieceEdge G S => f i.val) = g := by
      funext i
      simp [f,i.property.1,i.property.2]
    exact ⟨f,(piece_localized_iff G hS f).mp (he.symm ▸ hg)⟩
  rintro ⟨f,hf⟩
  exact ⟨_,(piece_localized_iff G hS f).mpr hf⟩

theorem spec_drop_loops :
    (∃ f, Localized G f) ↔
      ∃ f, Localized (piece G (S := Finset.univ) (by intro i; simp)) f := by
  rw [piece_exists_iff]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,fun v _ => hf.1.1 v,fun i _ _ => ⟨hf.1.2 i,hf.2 i⟩⟩
  rintro ⟨f,hf⟩
  let g := fun i => if G.src i = G.dst i then (1 : ℤ) else f i
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro v
    refine Eq.trans ?_ (hf.1 v (Finset.mem_univ _))
    unfold divAt
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : G.src i = G.dst i <;> simp [g,hi]
  · intro i
    by_cases hi : G.src i = G.dst i
    · simp [g,hi]
    simpa [g,hi] using (hf.2 i (Finset.mem_univ _) hi).1
  intro i hp
  by_cases hi : G.src i = G.dst i
  · simp [g,hi]
  simpa [g,hi] using (hf.2 i (Finset.mem_univ _) hi).2 hp

theorem spec_component_factorization :
    (∃ f, Localized G f) ↔
      ∀ x : V, ∃ f, Localized (piece G (component_closed G x)) f := by
  classical
  constructor
  · rintro ⟨f,hf⟩ x
    exact (piece_exists_iff G _).mpr ⟨f,fun v _ => hf.1.1 v,
      fun i _ _ => ⟨hf.1.2 i,hf.2 i⟩⟩
  intro h
  have hex (A : Finset V) : ∃ f, (∃ x, component G x = A) → SolvesOn G A f := by
    by_cases hA : ∃ x, component G x = A
    · obtain ⟨x,rfl⟩ := hA
      obtain ⟨f,hf⟩ := (piece_exists_iff G _).mp (h x)
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => 0,fun ha => (hA ha).elim⟩
  choose r hr using hex
  let f := fun i => r (component G (G.src i)) i
  rw [spec_drop_loops,piece_exists_iff]
  refine ⟨f,?_,?_⟩
  · intro v _
    refine Eq.trans ?_ ((hr (component G v) ⟨v,rfl⟩).1 v (self_component G v))
    unfold divAt
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : G.src i = v <;> simp [f,hi]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : G.dst i = v
    · have he : component G (G.src i) = component G v := (component_endpoints G i).trans
        (congrArg (component G) hi)
      simp [f,he]
    simp [hi]
  intro i _ hn
  exact (hr (component G (G.src i)) ⟨_,rfl⟩).2 i (self_component G _) hn
end Components

section OddDegree
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E)

def degree (x : V) : ℕ :=
  (Finset.univ.filter (fun i => G.src i = x)).card +
  (Finset.univ.filter (fun i => G.dst i = x)).card

def oddVertices := Finset.univ.filter fun x => Odd (degree G x)

theorem degree_sum :
    ∑ v, degree G v = Fintype.card E + Fintype.card E := by
  have count (a : E → V) : ∑ v : V, (Finset.univ.filter fun e => a e = v).card =
      Fintype.card E := by
    simp only [CampaignXXXI.mixed_card_filter_sum]
    rw [Finset.sum_comm]
    simp
  unfold degree
  rw [Finset.sum_add_distrib,count,count]

theorem oddVertices_even : Even (oddVertices G).card := by
  unfold oddVertices
  rw [← Finset.even_sum_iff_even_card_odd,degree_sum]
  exact ⟨_,rfl⟩

theorem spec_eulerian_localized (h : ∀ v, Even (degree G v)) :
    ∃ f, Localized G f ∧ ∀ i, |f i| = 1 :=
  CampaignXXXIPhaseTwo.eulerian_localized (toFrozenGraph G) h

theorem spec_two_odd_localized (s t : V) (hne : s ≠ t) (hb : Bridgeless G)
    (ho : ∀ v, ¬ Even (degree G v) ↔ v = s ∨ v = t) :
    ∃ f, Localized G f ∧ IsNZFlow G 3 f :=
  CampaignXXXIPhaseTwo.two_odd_localized (toFrozenGraph G) s t hne hb ho

theorem spec_few_odd (hb : Bridgeless G) (hs : (oddVertices G).card < 4) :
    ∃ f, Localized G f := by
  have he := oddVertices_even G
  rw [Nat.even_iff] at he
  have hm (v : V) : v ∈ oddVertices G ↔ ¬ Even (degree G v) := by
    simp [oddVertices,Nat.not_even_iff_odd]
  by_cases hz : (oddVertices G).card = 0
  · have ha (v : V) : Even (degree G v) := by
      by_contra h
      have hv := (hm v).mpr h
      rw [Finset.card_eq_zero.mp hz] at hv
      exact Finset.notMem_empty _ hv
    obtain ⟨f,hf,-⟩ := spec_eulerian_localized G ha
    exact ⟨f,hf⟩
  obtain ⟨s,t,hst,ht⟩ := Finset.card_eq_two.mp (show (oddVertices G).card = 2 by omega)
  have hh (v : V) : ¬ Even (degree G v) ↔ v = s ∨ v = t := by rw [← hm v,ht]; simp
  obtain ⟨f,hf,-⟩ := spec_two_odd_localized G s t hst hb hh
  exact ⟨f,hf⟩
end OddDegree

def ThreeCutDomain : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), CutBound G 3 → ∃ f, Localized G f

def ReducedDomain : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), Connected G → Loopless G → CutBound G 3 →
      4 ≤ (oddVertices G).card → ∃ f, Localized G f

theorem spec_reduction_to_three_cuts : CutLocalizedFiveFlow.{u,v} ↔ ThreeCutDomain.{u,v} := by
  rw [standalone_cutLocalizedFiveFlow_iff_frozen,CampaignXXXIPhaseTwo.reduction_to_three_cuts]
  constructor
  · intro h V E _ _ _ G
    exact h V E (toFrozenGraph G)
  intro h V E _ _ _ G
  exact h V E (ofFrozenGraph G)

theorem spec_connected_reduction :
    CutLocalizedFiveFlow.{u,v} ↔ ReducedDomain.{u,v} := by
  rw [spec_reduction_to_three_cuts]
  constructor
  · intro h V E _ _ _ G _ _ hc _
    exact h V E G hc
  intro h V E _ _ _ G hc
  apply (spec_component_factorization G).mpr
  intro x
  let H := piece G (component_closed G x)
  have h3 : CutBound H 3 := piece_cutBound G (component_closed G x) hc
  by_cases ho : 4 ≤ (oddVertices H).card
  · exact h _ _ H (piece_connected G x) (piece_loopless G _) h3 ho
  exact spec_few_odd H (fun A ha => le_trans (by decide : 2 ≤ 3) (h3 A ha)) (by omega)

theorem spec_minimal_counterexample_iff :
    ¬ CutLocalizedFiveFlow.{u,v} ↔
    ∃ (V : Type u) (E : Type v) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V)
      (G : MultiGraph V E), Connected G ∧ Loopless G ∧ CutBound G 3 ∧
        4 ≤ (oddVertices G).card ∧ ¬ ∃ f, Localized G f := by
  rw [spec_connected_reduction]
  unfold ReducedDomain
  push Not
  tauto

section StandaloneSymmetry
variable {V : Type u} {E : Type v} {V' : Type w} {E' : Type z}

/-- Relabel both sets of occurrences, with an independent orientation bit for
    each edge. This uses the standalone graph on both sides. -/
structure MultiGraphIso (G : MultiGraph V E) (H : MultiGraph V' E') where
  vertex : V ≃ V'
  edge : E ≃ E'
  reverse : E → Bool
  src_eq : ∀ e, H.src (edge e) =
    if reverse e then vertex (G.dst e) else vertex (G.src e)
  dst_eq : ∀ e, H.dst (edge e) =
    if reverse e then vertex (G.src e) else vertex (G.dst e)

def MultiGraphIso.toFrozenIso {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) :
    CampaignXXXIPhaseThree.MultiGraphIso (toFrozenGraph G) (toFrozenGraph H) :=
  ⟨I.vertex, I.edge, I.reverse, I.src_eq, I.dst_eq⟩

def MultiGraphIso.ofFrozenIso {G : CampaignXXXI.MultiGraph V E}
    {H : CampaignXXXI.MultiGraph V' E'}
    (I : CampaignXXXIPhaseThree.MultiGraphIso G H) :
    MultiGraphIso (ofFrozenGraph G) (ofFrozenGraph H) :=
  ⟨I.vertex, I.edge, I.reverse, I.src_eq, I.dst_eq⟩

def MultiGraphIso.refl (G : MultiGraph V E) : MultiGraphIso G G :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => false, fun _ => rfl, fun _ => rfl⟩

def MultiGraphIso.symm {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) : MultiGraphIso H G :=
  let J := I.toFrozenIso.symm
  ⟨J.vertex, J.edge, J.reverse, J.src_eq, J.dst_eq⟩

def MultiGraphIso.trans {V'' E'' : Type*}
    {G : MultiGraph V E} {H : MultiGraph V' E'} {K : MultiGraph V'' E''}
    (I : MultiGraphIso G H) (J : MultiGraphIso H K) : MultiGraphIso G K :=
  let T := I.toFrozenIso.trans J.toFrozenIso
  ⟨T.vertex, T.edge, T.reverse, T.src_eq, T.dst_eq⟩

def MultiGraphIso.pushCurrent {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E → R) : E' → R :=
  fun e => if I.reverse (I.edge.symm e) then -(f (I.edge.symm e)) else f (I.edge.symm e)

def MultiGraphIso.pullCurrent {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E' → R) : E → R :=
  fun e => if I.reverse e then -f (I.edge e) else f (I.edge e)

theorem spec_iso_push_apply {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E → R) (e : E) :
    I.pushCurrent f (I.edge e) = if I.reverse e then -f e else f e :=
  CampaignXXXIPhaseThree.iso_push_apply I.toFrozenIso f e

theorem spec_iso_pull_push {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E → R) :
    I.pullCurrent (I.pushCurrent f) = f := by
  funext e
  unfold MultiGraphIso.pullCurrent
  rw [spec_iso_push_apply]
  cases I.reverse e <;> simp

theorem spec_iso_push_pull {G : MultiGraph V E} {H : MultiGraph V' E'}
    (I : MultiGraphIso G H) {R : Type*} [AddCommGroup R] (f : E' → R) :
    I.pushCurrent (I.pullCurrent f) = f := by
  funext e
  obtain ⟨e,rfl⟩ := I.edge.surjective e
  rw [spec_iso_push_apply]
  unfold MultiGraphIso.pullCurrent
  cases I.reverse e <;> simp

theorem spec_iso_push_refl (G : MultiGraph V E) {R : Type*} [AddCommGroup R] (f : E → R) :
    (MultiGraphIso.refl G).pushCurrent f = f :=
  CampaignXXXIPhaseThree.iso_push_refl (toFrozenGraph G) f

theorem spec_iso_push_trans {V'' E'' : Type*}
    {G : MultiGraph V E} {H : MultiGraph V' E'} {K : MultiGraph V'' E''}
    (I : MultiGraphIso G H) (J : MultiGraphIso H K) {R : Type*}
    [AddCommGroup R] (f : E → R) :
    (I.trans J).pushCurrent f = J.pushCurrent (I.pushCurrent f) :=
  CampaignXXXIPhaseThree.iso_push_trans I.toFrozenIso J.toFrozenIso f

variable [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
variable {G : MultiGraph V E} {H : MultiGraph V' E'} (I : MultiGraphIso G H)
include I

theorem spec_iso_cutEdges (S : Finset V) :
    cutEdges H (S.map I.vertex.toEmbedding) = (cutEdges G S).map I.edge.toEmbedding :=
  CampaignXXXIPhaseThree.iso_cutEdges I.toFrozenIso S

theorem spec_iso_cutBound_iff (k : ℕ) : CutBound G k ↔ CutBound H k :=
  CampaignXXXIPhaseThree.iso_cutBound_iff I.toFrozenIso k

theorem spec_iso_bridgeless_iff : Bridgeless G ↔ Bridgeless H :=
  spec_iso_cutBound_iff I 2

theorem spec_iso_fourEdgeConnected_iff : FourEdgeConnected G ↔ FourEdgeConnected H :=
  spec_iso_cutBound_iff I 4

theorem spec_iso_inSmallCut_iff (e : E) : InSmallCut G e ↔ InSmallCut H (I.edge e) :=
  CampaignXXXIPhaseThree.iso_inSmallCut_iff I.toFrozenIso e

theorem spec_iso_divAt {R : Type*} [AddCommGroup R] (f : E → R) (x : V) :
    divAt H (I.pushCurrent f) (I.vertex x) = divAt G f x :=
  CampaignXXXIPhaseThree.iso_divAt I.toFrozenIso f x

omit [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V'] in
theorem spec_iso_abs_current (f : E → ℤ) (e : E) :
    |I.pushCurrent f (I.edge e)| = |f e| :=
  CampaignXXXIPhaseThree.iso_abs_current I.toFrozenIso f e

theorem spec_iso_kirchhoff_iff (f : E → ℤ) :
    IsKirchhoffFlow G f ↔ IsKirchhoffFlow H (I.pushCurrent f) :=
  CampaignXXXIPhaseThree.iso_kirchhoff_iff I.toFrozenIso f

theorem spec_iso_nzFlow_iff (k : ℕ) (f : E → ℤ) :
    IsNZFlow G k f ↔ IsNZFlow H k (I.pushCurrent f) :=
  CampaignXXXIPhaseThree.iso_nzFlow_iff I.toFrozenIso k f

theorem spec_iso_localized_iff (f : E → ℤ) :
    Localized G f ↔ Localized H (I.pushCurrent f) :=
  CampaignXXXIPhaseThree.iso_localized_iff I.toFrozenIso f

theorem spec_iso_modularNZ_iff (k : ℕ) (f : E → ZMod k) :
    ModularNZ G k f ↔ ModularNZ H k (I.pushCurrent f) :=
  CampaignXXXIPhaseThree.iso_modularNZ_iff I.toFrozenIso k f

theorem spec_iso_exists_nzFlow_iff (k : ℕ) :
    (∃ f, IsNZFlow G k f) ↔ ∃ f, IsNZFlow H k f :=
  CampaignXXXIPhaseThree.iso_exists_nzFlow_iff I.toFrozenIso k

theorem spec_iso_exists_modularNZ_iff (k : ℕ) :
    (∃ f, ModularNZ G k f) ↔ ∃ f, ModularNZ H k f :=
  CampaignXXXIPhaseThree.iso_exists_modularNZ_iff I.toFrozenIso k

theorem spec_iso_exists_localized_iff :
    (∃ f, Localized G f) ↔ ∃ f, Localized H f :=
  CampaignXXXIPhaseThree.iso_exists_localized_iff I.toFrozenIso

end StandaloneSymmetry

section StandaloneFlips
variable {V : Type u} {E : Type v}

/-- Flip precisely the orientation bits selected by an arbitrary mask. -/
def flipEdges (G : MultiGraph V E) (mask : E → Bool) : MultiGraph V E where
  src e := if mask e then G.dst e else G.src e
  dst e := if mask e then G.src e else G.dst e

def flipEdgeSet [DecidableEq E] (G : MultiGraph V E) (S : Finset E) : MultiGraph V E :=
  flipEdges G (fun e => decide (e ∈ S))

def flipEdgeIso (G : MultiGraph V E) (mask : E → Bool) :
    MultiGraphIso G (flipEdges G mask) :=
  ⟨Equiv.refl _, Equiv.refl _, mask, fun _ => rfl, fun _ => rfl⟩

theorem spec_flipEdges_toFrozen (G : MultiGraph V E) (mask : E → Bool) :
    toFrozenGraph (flipEdges G mask) =
      CampaignXXXIPhaseThree.flipEdges (toFrozenGraph G) mask := rfl

variable [Fintype E] [DecidableEq V]

theorem spec_flipEdges_cutEdges_eq (G : MultiGraph V E) (mask : E → Bool) (S : Finset V) :
    cutEdges (flipEdges G mask) S = cutEdges G S :=
  CampaignXXXIPhaseThree.flipEdges_cutEdges_eq (toFrozenGraph G) mask S

theorem spec_flipEdges_cutBound_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ) :
    CutBound (flipEdges G mask) k ↔ CutBound G k :=
  CampaignXXXIPhaseThree.flipEdges_cutBound_iff (toFrozenGraph G) mask k

theorem spec_flipEdges_bridgeless_iff (G : MultiGraph V E) (mask : E → Bool) :
    Bridgeless (flipEdges G mask) ↔ Bridgeless G :=
  CampaignXXXIPhaseThree.flipEdges_bridgeless_iff (toFrozenGraph G) mask

theorem spec_flipEdges_fourEdgeConnected_iff (G : MultiGraph V E) (mask : E → Bool) :
    FourEdgeConnected (flipEdges G mask) ↔ FourEdgeConnected G :=
  CampaignXXXIPhaseThree.flipEdges_fourEdgeConnected_iff (toFrozenGraph G) mask

theorem spec_flipEdges_inSmallCut_iff (G : MultiGraph V E) (mask : E → Bool) (e : E) :
    InSmallCut (flipEdges G mask) e ↔ InSmallCut G e :=
  CampaignXXXIPhaseThree.flipEdges_inSmallCut_iff (toFrozenGraph G) mask e

theorem spec_flipEdges_divAt (G : MultiGraph V E) (mask : E → Bool)
    {R : Type*} [AddCommGroup R] (f : E → R) (x : V) :
    divAt (flipEdges G mask) (fun e => if mask e then -f e else f e) x = divAt G f x :=
  CampaignXXXIPhaseThree.flipEdges_divAt (toFrozenGraph G) mask f x

theorem spec_flipEdges_nzFlow_iff (G : MultiGraph V E) (mask : E → Bool)
    (k : ℕ) (f : E → ℤ) :
    IsNZFlow (flipEdges G mask) k (fun e => if mask e then -f e else f e) ↔
      IsNZFlow G k f :=
  CampaignXXXIPhaseThree.flipEdges_nzFlow_iff (toFrozenGraph G) mask k f

theorem spec_flipEdges_modularNZ_iff (G : MultiGraph V E) (mask : E → Bool)
    (k : ℕ) (f : E → ZMod k) :
    ModularNZ (flipEdges G mask) k (fun e => if mask e then -f e else f e) ↔
      ModularNZ G k f :=
  CampaignXXXIPhaseThree.flipEdges_modularNZ_iff (toFrozenGraph G) mask k f

theorem spec_flipEdges_localized_iff (G : MultiGraph V E) (mask : E → Bool) (f : E → ℤ) :
    Localized (flipEdges G mask) (fun e => if mask e then -f e else f e) ↔ Localized G f :=
  CampaignXXXIPhaseThree.flipEdges_localized_iff (toFrozenGraph G) mask f

theorem spec_flipEdges_exists_nzFlow_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ) :
    (∃ f, IsNZFlow (flipEdges G mask) k f) ↔ ∃ f, IsNZFlow G k f :=
  CampaignXXXIPhaseThree.flipEdges_exists_nzFlow_iff (toFrozenGraph G) mask k

theorem spec_flipEdges_exists_modularNZ_iff (G : MultiGraph V E) (mask : E → Bool) (k : ℕ) :
    (∃ f, ModularNZ (flipEdges G mask) k f) ↔ ∃ f, ModularNZ G k f :=
  CampaignXXXIPhaseThree.flipEdges_exists_modularNZ_iff (toFrozenGraph G) mask k

theorem spec_flipEdges_exists_localized_iff (G : MultiGraph V E) (mask : E → Bool) :
    (∃ f, Localized (flipEdges G mask) f) ↔ ∃ f, Localized G f :=
  CampaignXXXIPhaseThree.flipEdges_exists_localized_iff (toFrozenGraph G) mask

theorem spec_flipEdgeSet_exists_localized_iff [DecidableEq E]
    (G : MultiGraph V E) (S : Finset E) :
    (∃ f, Localized (flipEdgeSet G S) f) ↔ ∃ f, Localized G f :=
  spec_flipEdges_exists_localized_iff G _

end StandaloneFlips

section StandaloneDisjointUnion
variable {A : Type u} {B : Type w} {D : Type v} {F : Type z}

def disjointUnion (G : MultiGraph A D) (H : MultiGraph B F) :
    MultiGraph (A ⊕ B) (D ⊕ F) where
  src := Sum.elim (fun e => Sum.inl (G.src e)) (fun e => Sum.inr (H.src e))
  dst := Sum.elim (fun e => Sum.inl (G.dst e)) (fun e => Sum.inr (H.dst e))

theorem spec_disjointUnion_toFrozen (G : MultiGraph A D) (H : MultiGraph B F) :
    toFrozenGraph (disjointUnion G H) =
      CampaignXXXIPhaseTwo.blockDisjointUnion (toFrozenGraph G) (toFrozenGraph H) := rfl

variable [Fintype A] [Fintype B] [Fintype D] [Fintype F] [DecidableEq A] [DecidableEq B]

theorem spec_disjointUnion_cutBound_iff (G : MultiGraph A D) (H : MultiGraph B F) (k : ℕ) :
    CutBound (disjointUnion G H) k ↔ CutBound G k ∧ CutBound H k :=
  CampaignXXXIPhaseTwo.block_disjoint_cutBound_iff (toFrozenGraph G) (toFrozenGraph H) k

theorem spec_disjointUnion_bridgeless_iff (G : MultiGraph A D) (H : MultiGraph B F) :
    Bridgeless (disjointUnion G H) ↔ Bridgeless G ∧ Bridgeless H :=
  CampaignXXXIPhaseTwo.block_disjoint_bridgeless_iff (toFrozenGraph G) (toFrozenGraph H)

theorem spec_disjointUnion_localized_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (f : D ⊕ F → ℤ) :
    Localized (disjointUnion G H) f ↔
      Localized G (fun e => f (.inl e)) ∧ Localized H (fun e => f (.inr e)) :=
  CampaignXXXIPhaseTwo.block_disjoint_localized_iff (toFrozenGraph G) (toFrozenGraph H) f

theorem spec_disjointUnion_exists_localized_iff (G : MultiGraph A D) (H : MultiGraph B F) :
    (∃ f, Localized (disjointUnion G H) f) ↔
      (∃ f, Localized G f) ∧ (∃ f, Localized H f) :=
  CampaignXXXIPhaseTwo.block_disjoint_exists_localized_iff (toFrozenGraph G) (toFrozenGraph H)

theorem spec_disjointUnion_smallCut_left_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (e : D) : InSmallCut (disjointUnion G H) (.inl e) ↔ InSmallCut G e :=
  CampaignXXXIPhaseTwo.block_smallCut_left_iff (toFrozenGraph G) (toFrozenGraph H)
    Function.Embedding.inl Function.Embedding.inr (CampaignXXXIPhaseTwo.block_disjoint_meet A B) e

theorem spec_disjointUnion_smallCut_right_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (e : F) : InSmallCut (disjointUnion G H) (.inr e) ↔ InSmallCut H e :=
  CampaignXXXIPhaseTwo.block_smallCut_right_iff (toFrozenGraph G) (toFrozenGraph H)
    Function.Embedding.inl Function.Embedding.inr (CampaignXXXIPhaseTwo.block_disjoint_meet A B) e

theorem spec_disjointUnion_kirchhoff_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (f : D ⊕ F → ℤ) :
    IsKirchhoffFlow (disjointUnion G H) f ↔
      IsKirchhoffFlow G (fun e => f (.inl e)) ∧ IsKirchhoffFlow H (fun e => f (.inr e)) :=
  CampaignXXXIPhaseTwo.block_kirchhoff_iff (toFrozenGraph G) (toFrozenGraph H)
    Function.Embedding.inl Function.Embedding.inr (CampaignXXXIPhaseTwo.block_disjoint_meet A B) f

theorem spec_disjointUnion_nzFlow_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (k : ℕ) (f : D ⊕ F → ℤ) :
    IsNZFlow (disjointUnion G H) k f ↔
      IsNZFlow G k (fun e => f (.inl e)) ∧ IsNZFlow H k (fun e => f (.inr e)) := by
  unfold IsNZFlow
  rw [spec_disjointUnion_kirchhoff_iff]
  constructor
  · rintro ⟨⟨hG,hH⟩,hf⟩
    exact ⟨⟨hG,fun e => hf (.inl e)⟩,⟨hH,fun e => hf (.inr e)⟩⟩
  · rintro ⟨⟨hG,hfG⟩,⟨hH,hfH⟩⟩
    refine ⟨⟨hG,hH⟩,fun e => ?_⟩
    cases e with
    | inl a => exact hfG a
    | inr b => exact hfH b

theorem spec_disjointUnion_exists_nzFlow_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (k : ℕ) :
    (∃ f, IsNZFlow (disjointUnion G H) k f) ↔
      (∃ f, IsNZFlow G k f) ∧ (∃ f, IsNZFlow H k f) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨hG,hH⟩ := (spec_disjointUnion_nzFlow_iff G H k f).mp hf
    exact ⟨⟨_,hG⟩,⟨_,hH⟩⟩
  · rintro ⟨⟨fG,hG⟩,⟨fH,hH⟩⟩
    exact ⟨Sum.elim fG fH, (spec_disjointUnion_nzFlow_iff G H k _).mpr ⟨hG,hH⟩⟩

end StandaloneDisjointUnion

section ThresholdExports

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]

/-- The parameterized cut predicate on the new standalone graph carrier. -/
def InCutAtMost (G : MultiGraph V E) (t : ℕ) (e : E) : Prop :=
  ∃ S : Finset V, e ∈ cutEdges G S ∧ (cutEdges G S).card ≤ t

def ThresholdLocalized (G : MultiGraph V E) (t c p : ℕ) (f : E → ℤ) : Prop :=
  IsKirchhoffFlow G f ∧ ∀ e, 1 ≤ |f e| ∧
    (InCutAtMost G t e → |f e| ≤ (c : ℤ)) ∧
    (¬ InCutAtMost G t e → |f e| ≤ (p : ℤ))

def ThresholdLocalLaw (t c p : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), Bridgeless G → ∃ f, ThresholdLocalized G t c p f

theorem spec_threshold_iff_frozen (G : MultiGraph V E) (t c p : ℕ) (f : E → ℤ) :
    ThresholdLocalized G t c p f ↔
      CampaignXXXIPhaseTwo.ThresholdLocalized (toFrozenGraph G) t c p f := Iff.rfl

theorem spec_thresholdLaw_iff_frozen (t c p : ℕ) :
    ThresholdLocalLaw.{u,v} t c p ↔ CampaignXXXIPhaseTwo.ThresholdLocalLaw.{u,v} t c p := by
  constructor
  · intro h A B _ _ _ G hg
    exact h A B (ofFrozenGraph G) hg
  · intro h A B _ _ _ G hg
    exact h A B (toFrozenGraph G) hg

theorem threshold_342_localized_iff (G : MultiGraph V E) (f : E → ℤ) :
    ThresholdLocalized G 3 4 2 f ↔ Localized G f :=
  CampaignXXXIPhaseTwo.threshold_342_localized_iff (toFrozenGraph G) f

theorem threshold_342_iff :
    ThresholdLocalLaw.{u,v} 3 4 2 ↔ CutLocalizedFiveFlow.{u,v} := by
  constructor <;> intro h A B _ _ _ G hg <;> obtain ⟨f,hf⟩ := h A B G hg
  · exact ⟨f,(threshold_342_localized_iff G f).mp hf⟩
  · exact ⟨f,(threshold_342_localized_iff G f).mpr hf⟩

end ThresholdExports

/-- Explicit K4 with the six edges as distinct occurrence indices. -/
def specK4 : MultiGraph (Fin 4) (Fin 6) where
  src := ![0,0,0,1,1,2]
  dst := ![1,2,3,2,3,3]

/-- Explicit Petersen graph (outer pentagon, inner pentagram, five spokes). -/
def specPetersen : MultiGraph (Fin 10) (Fin 15) where
  src := ![0,1,2,3,4,5,6,7,8,9,0,1,2,3,4]
  dst := ![1,2,3,4,0,7,8,9,5,6,5,6,7,8,9]

def specDipole : MultiGraph Bool (Fin 5) := ⟨fun _ => false,fun _ => true⟩

theorem specK4_frozen_graph : toFrozenGraph specK4 = CampaignXXXIPhaseTwo.sharpK4 := rfl

theorem specPetersen_frozen_graph :
    toFrozenGraph specPetersen = CampaignXXXIPhaseTwo.sharpP10 := rfl

theorem specDipole_frozen_graph : toFrozenGraph specDipole = CampaignXXXI.dipole := rfl

def specK4Flow : Fin 6 → ℤ := ![-3,1,2,-2,-1,-1]
def specPetersenFlow : Fin 15 → ℤ := ![-4,-3,-4,-3,-2,-2,-3,-1,-4,-2,2,-1,1,-1,-1]
def specDipoleFlow : Fin 5 → ℤ := ![1,1,1,-1,-2]

theorem specK4_cutBound : CutBound specK4 3 :=
  CampaignXXXIPhaseTwo.sharpK4_cutBound

theorem specPetersen_cutBound : CutBound specPetersen 3 :=
  CampaignXXXIPhaseTwo.sharpP10_cutBound

theorem specDipole_four : FourEdgeConnected specDipole :=
  CampaignXXXI.dipole_four

theorem specK4_bridgeless : Bridgeless specK4 :=
  CampaignXXXIPhaseTwo.sharpK4_bridgeless

theorem specPetersen_bridgeless : Bridgeless specPetersen :=
  CampaignXXXIPhaseTwo.sharpP10_bridgeless

theorem specDipole_bridgeless : Bridgeless specDipole :=
  CampaignXXXI.four_bridgeless CampaignXXXI.dipole_four

theorem specK4_no_small_two (e : Fin 6) : ¬ InCutAtMost specK4 2 e :=
  CampaignXXXIPhaseTwo.sharpK4_no_small_two e

theorem specPetersen_all_small_three (e : Fin 15) : InCutAtMost specPetersen 3 e :=
  CampaignXXXIPhaseTwo.sharpP10_all_small_three e

theorem specDipole_protected (e : Fin 5) : ¬ InSmallCut specDipole e :=
  CampaignXXXI.four_iff_no_small.mp CampaignXXXI.dipole_four e

theorem specK4_no_nz3 : ¬ ∃ f : Fin 6 → ℤ, IsNZFlow specK4 3 f :=
  CampaignXXXIPhaseTwo.sharpK4_no_nz3

theorem specPetersen_no_nz4 : ¬ ∃ f : Fin 15 → ℤ, IsNZFlow specPetersen 4 f :=
  CampaignXXXIPhaseTwo.sharpP10_no_nz4

theorem specDipole_no_nz2 : ¬ ∃ f : Fin 5 → ℤ, IsNZFlow specDipole 2 f :=
  CampaignXXXIPhaseTwo.sharpDipole_no_nz2

theorem specK4_positive : ThresholdLocalized specK4 3 4 2 specK4Flow :=
  CampaignXXXIPhaseTwo.sharpK4_positive

theorem specPetersen_positive : ThresholdLocalized specPetersen 3 4 2 specPetersenFlow :=
  CampaignXXXIPhaseTwo.sharpP10_positive

theorem specDipole_positive : ThresholdLocalized specDipole 3 4 2 specDipoleFlow :=
  CampaignXXXIPhaseTwo.sharpDipole_positive

theorem specK4_localized : Localized specK4 specK4Flow :=
  (threshold_342_localized_iff _ _).mp specK4_positive

theorem specPetersen_localized : Localized specPetersen specPetersenFlow :=
  (threshold_342_localized_iff _ _).mp specPetersen_positive

theorem specDipole_localized : Localized specDipole specDipoleFlow :=
  (threshold_342_localized_iff _ _).mp specDipole_positive

theorem specDipole_modular_obstruction :
    ModularNZ specDipole 5 (fun _ => 1) ∧
    ¬ ∃ f, Localized specDipole f ∧ ∀ e, (f e : ZMod 5)=1 :=
  CampaignXXXI.dipole_modular_obstruction

theorem specK4_threshold242_impossible :
    ¬ ∃ f, ThresholdLocalized specK4 2 4 2 f := by
  rintro ⟨f,hf⟩
  apply specK4_no_nz3
  refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
  have h := (hf.2 e).2.2 (specK4_no_small_two e)
  omega

theorem specPetersen_threshold332_impossible :
    ¬ ∃ f, ThresholdLocalized specPetersen 3 3 2 f := by
  rintro ⟨f,hf⟩
  apply specPetersen_no_nz4
  refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
  have h := (hf.2 e).2.1 (specPetersen_all_small_three e)
  omega

theorem specDipole_threshold341_impossible :
    ¬ ∃ f, ThresholdLocalized specDipole 3 4 1 f := by
  rintro ⟨f,hf⟩
  apply specDipole_no_nz2
  refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
  have h := (hf.2 e).2.2 (specDipole_protected e)
  omega

/-- Every strict coordinatewise tightening of (3,4,2) in the lower
orthant is refuted by one of the explicit fresh graph carriers. -/
theorem threshold_strict_lower_refuted (t c p : ℕ)
    (ht : t ≤ 3) (hc : c ≤ 4) (hp : p ≤ 2)
    (hstrict : t < 3 ∨ c < 4 ∨ p < 2) :
    ¬ ThresholdLocalLaw.{0,0} t c p := by
  intro h
  rcases hstrict with hT | hC | hP
  · obtain ⟨f,hf⟩ := h _ _ specK4 specK4_bridgeless
    apply specK4_no_nz3
    refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
    have hno : ¬ InCutAtMost specK4 t e := by
      rintro ⟨S,he,hs⟩
      exact specK4_no_small_two e ⟨S,he,by omega⟩
    have := (hf.2 e).2.2 hno
    omega
  · obtain ⟨f,hf⟩ := h _ _ specPetersen specPetersen_bridgeless
    apply specPetersen_no_nz4
    refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
    by_cases he : InCutAtMost specPetersen t e
    · have := (hf.2 e).2.1 he
      omega
    · have := (hf.2 e).2.2 he
      omega
  · obtain ⟨f,hf⟩ := h _ _ specDipole specDipole_bridgeless
    apply specDipole_no_nz2
    refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
    have hno : ¬ InCutAtMost specDipole t e := by
      rintro ⟨S,he,hs⟩
      exact specDipole_protected e ⟨S,he,by omega⟩
    have := (hf.2 e).2.2 hno
    omega

theorem threshold_242_refuted : ¬ ThresholdLocalLaw.{0,0} 2 4 2 :=
  threshold_strict_lower_refuted 2 4 2 (by decide) (by decide) (by decide) (by decide)

theorem threshold_332_refuted : ¬ ThresholdLocalLaw.{0,0} 3 3 2 :=
  threshold_strict_lower_refuted 3 3 2 (by decide) (by decide) (by decide) (by decide)

theorem threshold_341_refuted : ¬ ThresholdLocalLaw.{0,0} 3 4 1 :=
  threshold_strict_lower_refuted 3 4 1 (by decide) (by decide) (by decide) (by decide)

/-- The three-port interface on the actual standalone K4. -/
def legalPort (x : ℤ) : Prop := 1 ≤ |x| ∧ |x| ≤ 4
def balancedPorts (x y z : ℤ) : Prop :=
  legalPort x ∧ legalPort y ∧ legalPort z ∧ x+y+z=0

def portAlphabet : Finset (ℤ × ℤ × ℤ) :=
  let d := (Finset.Icc (-4 : ℤ) 4).erase 0
  (d ×ˢ d ×ˢ d).filter fun t => t.1+t.2.1+t.2.2=0

theorem portAlphabet_mem (x y z : ℤ) :
    (x,y,z) ∈ portAlphabet ↔ balancedPorts x y z :=
  CampaignXXXIPhaseThree.mem_alphabet91 x y z

theorem portAlphabet_size :
    portAlphabet.card = 36 ∧ (portAlphabet.filter fun t => 0 < t.1).card = 18 :=
  CampaignXXXIPhaseThree.alphabet91_size

def specPortRow (x y z t : ℤ) : Fin 6 → ℤ := ![x,y,z,t,x-t,y+t]
def specTriangleChoices (x y : ℤ) : Finset ℤ :=
  let l := max 0 (max x (-y))
  let r := min 0 (min x (-y))
  (((Finset.Icc (l-4) (r+4)).erase 0).erase x).erase (-y)

theorem spec_triangle_extension_exact (x y z : ℤ) (h : balancedPorts x y z) (t : ℤ) :
    Localized specK4 (specPortRow x y z t) ↔ t ∈ specTriangleChoices x y :=
  CampaignXXXIPhaseThree.triangle_extension_exact x y z h t

theorem spec_triangle_choices_card (x y z : ℤ) (h : balancedPorts x y z) :
    ((specTriangleChoices x y).card : ℤ) = 6-max |x| (max |y| |z|) :=
  CampaignXXXIPhaseThree.triangleChoices_card x y z h

theorem triangle_universal (x y z : ℤ) :
    (∃ f, Localized specK4 f ∧ f 0=x ∧ f 1=y ∧ f 2=z) ↔ (x,y,z) ∈ portAlphabet :=
  CampaignXXXIPhaseThree.triangle_universal x y z

theorem triangle_universal_balanced (x y z : ℤ) :
    (∃ f, Localized specK4 f ∧ f 0=x ∧ f 1=y ∧ f 2=z) ↔ balancedPorts x y z :=
  (triangle_universal x y z).trans (portAlphabet_mem x y z)

/-- The actual hub carrier: three dense cliques in the core and twelve
subdivided spokes to one shared outer vertex. -/
abbrev SpecHubV := Fin 12 ⊕ (Fin 12 ⊕ Unit)
abbrev SpecHubE := Fin 24 ⊕ (Fin 12 ⊕ Fin 12)

def specHubCore : MultiGraph (Fin 12) (Fin 24) where
  src := ![0,0,0,1,1,2,4,4,4,5,5,6,8,8,8,9,9,10,0,1,6,7,10,11]
  dst := ![1,2,3,2,3,3,5,6,7,6,7,7,9,10,11,10,11,11,4,5,8,9,2,3]

def specHub : MultiGraph SpecHubV SpecHubE where
  src := Sum.elim (fun e => .inl (specHubCore.src e))
    (Sum.elim (fun _ => .inr (.inr ())) (fun v => .inr (.inl v)))
  dst := Sum.elim (fun e => .inl (specHubCore.dst e))
    (Sum.elim (fun v => .inr (.inl v)) (fun v => .inl v))

theorem specHubCore_frozen_graph : toFrozenGraph specHubCore = CampaignXXXI.g12 := rfl

theorem specHub_frozen_graph : toFrozenGraph specHub = CampaignXXXI.hubGraph := rfl

def specHardPort : Fin 12 → ℤ := ![-2,1,1,1,-2,1,1,1,1,-2,1,-2]

theorem hub_lift_gap :
    Bridgeless specHub ∧ (∃ f, Localized specHub f) ∧
    (∃ f, IsNZFlow specHub 4 f ∧ ∀ v, f (.inr (.inr v)) = specHardPort v) ∧
    ¬ ∃ f, Localized specHub f ∧ ∀ v, f (.inr (.inr v)) = specHardPort v :=
  CampaignXXXI.hub_lift_gap

/-- Four directed core edges and n subdivided paths in the opposite
direction; contraction of the distinct core endpoints has its own graph. -/
abbrev SpecMixedLiftV (n : ℕ) := Fin 2 ⊕ Fin n
abbrev SpecMixedLiftE (n : ℕ) := Fin 4 ⊕ (Fin n ⊕ Fin n)
abbrev SpecMixedContractV (n : ℕ) := Unit ⊕ Fin n
abbrev SpecMixedContractE (n : ℕ) := Fin n ⊕ Fin n

def specMixedLift (n : ℕ) : MultiGraph (SpecMixedLiftV n) (SpecMixedLiftE n) where
  src
    | .inl _ => .inl 1
    | .inr (.inl _) => .inl 0
    | .inr (.inr i) => .inr i
  dst
    | .inl _ => .inl 0
    | .inr (.inl i) => .inr i
    | .inr (.inr _) => .inl 1

def specMixedContract (n : ℕ) :
    MultiGraph (SpecMixedContractV n) (SpecMixedContractE n) where
  src
    | .inl _ => .inl ()
    | .inr i => .inr i
  dst
    | .inl i => .inr i
    | .inr _ => .inl ()

theorem specMixedLift_frozen_graph (n : ℕ) :
    toFrozenGraph (specMixedLift n) = CampaignXXXI.mixedLiftGraph n := rfl

theorem specMixedContract_frozen_graph (n : ℕ) :
    toFrozenGraph (specMixedContract n) = CampaignXXXI.mixedContractGraph n := rfl

def specMixedContractFlow (n : ℕ) : SpecMixedContractE n → ℤ := fun _ => 2

theorem spec_mixed_contract_localized (n : ℕ) :
    Localized (specMixedContract n) (specMixedContractFlow n) :=
  CampaignXXXI.mixed_contractFlow_localized n

theorem mixed_lift_iff_n_le_four (n : ℕ) :
    (∃ f : SpecMixedLiftE n → ℤ, Localized (specMixedLift n) f ∧
      ∀ e : SpecMixedContractE n, f (.inr e)=specMixedContractFlow n e) ↔ n ≤ 4 :=
  CampaignXXXI.mixed_lift_iff_n_le_four n

theorem spec_mixed_non_decomposable (n : ℕ) (hn : 5 ≤ n) :
    Bridgeless (specMixedLift n) ∧ (∃ f, Localized (specMixedLift n) f) ∧
    Localized (specMixedContract n) (specMixedContractFlow n) ∧
    ¬ ∃ f : SpecMixedLiftE n → ℤ, Localized (specMixedLift n) f ∧
      ∀ e : SpecMixedContractE n, f (.inr e)=specMixedContractFlow n e :=
  CampaignXXXI.mixed_non_decomposable n hn

abbrev SpecPetV (n : ℕ) := Bool ⊕ (Fin n × Fin 3)
abbrev SpecPetE (n : ℕ) := Unit ⊕ (Fin n × Fin 6)

def specPetSrc {n : ℕ} (i : Fin n) : Fin 6 → SpecPetV n :=
  ![.inl false,.inl false,.inl true,.inr (i,0),.inr (i,0),.inr (i,1)]
def specPetDst {n : ℕ} (i : Fin n) : Fin 6 → SpecPetV n :=
  ![.inr (i,0),.inr (i,1),.inr (i,2),.inr (i,1),.inr (i,2),.inr (i,2)]

def specPetals (n : ℕ) : MultiGraph (SpecPetV n) (SpecPetE n) where
  src := Sum.elim (fun _ => .inl true) fun ij => specPetSrc ij.1 ij.2
  dst := Sum.elim (fun _ => .inl false) fun ij => specPetDst ij.1 ij.2

theorem specPetals_frozen_graph (n : ℕ) :
    toFrozenGraph (specPetals n) = CampaignXXXIPhaseThree.petals n := rfl

def specMixedPathValue {n : ℕ} (i : Fin n) : ℤ :=
  if i.val % 2 = 0 then 1 else -1

def specPetFlow (n : ℕ) : SpecPetE n → ℤ :=
  Sum.elim (fun _ => 2) fun ij =>
    specMixedPathValue ij.1 * (![1,1,-2,-2,3,-1] : Fin 6 → ℤ) ij.2

/-- Arbitrarily many triangular cells must each carry a current above
two somewhere, despite their shared protected chord. -/
theorem petals_separation (k : ℕ) :
    let r := 2*k+5
    CutBound (specPetals r) 3 ∧ Localized (specPetals r) (specPetFlow r) ∧
    ¬ InSmallCut (specPetals r) (.inl ()) ∧
    ∀ f, Localized (specPetals r) f → ∀ i : Fin r, ∃ j,
      InSmallCut (specPetals r) (.inr (i,j)) ∧ 3 ≤ |f (.inr (i,j))| :=
  CampaignXXXIPhaseThree.petals_separation k

/- The reduced domain still contains genuinely mixed graphs in every
   member of the triangular family, not just constant-cap examples. -/
theorem spec_petals_connected (n : ℕ) : Connected (specPetals n) := by
  refine ⟨⟨.inl false⟩,?_⟩
  intro S hs hn
  have ht : Sum.inl true ∈ S ↔ Sum.inl false ∈ S := hs (.inl ())
  have allv (v : SpecPetV n) : v ∈ S ↔ Sum.inl false ∈ S := by
    rcases v with a|⟨i,j⟩
    · cases a
      · rfl
      exact ht
    fin_cases j
    · exact (hs (.inr (i,0))).symm
    · exact (hs (.inr (i,1))).symm
    · exact (hs (.inr (i,2))).symm.trans ht
  obtain ⟨x,hx⟩ := hn
  exact fun y => (allv y).mpr ((allv x).mp hx)

theorem spec_reduced_mixed_witness (k : ℕ) :
    let n := 2*k+5
    let G := specPetals n
    Connected G ∧ Loopless G ∧ CutBound G 3 ∧ 4 ≤ (oddVertices G).card ∧
    Localized G (specPetFlow n) ∧ ¬ InSmallCut G (.inl ()) ∧
    ∀ f, Localized G f → ∀ i : Fin n, ∃ j, InSmallCut G (.inr (i,j)) ∧
      3 ≤ |f (.inr (i,j))| := by
  dsimp only
  have h := CampaignXXXIPhaseThree.petals_separation k
  have hc : 3*(2*k+5) ≤ (oddVertices (specPetals (2*k+5))).card :=
    CampaignXXXIPhaseThree.petals_many_odd _
  exact ⟨spec_petals_connected _,fun i => CampaignXXXIPhaseThree.petals_loopless i,
    h.1,by omega,h.2.1,h.2.2.1,h.2.2.2⟩

end NextRiemannChallenge.CutLocalizedFiveFlow
