module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.AlternatingSeamCover
public import NextRiemannChallenge.CampaignXXXIIPhaseThree
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.AlternatingSeamCover
open Finset
open CampaignXXVIII (CubicMultiGraph Incident BFCover ClassOne)
open CampaignXXVIIIPhaseThree (PetersenColorable g52Chain)
open CampaignXXXII (SeamLaw EvenSub Extends CDC ParityFill)
open CampaignXXXIIPhaseTwo
open CampaignXXXIIPhaseThree (Tree95 treelike95)
universe u v w z
variable {V : Type u} {E : Type v} {n : ℕ}

def ofFrozenGraph [Fintype E] [DecidableEq V] (G : CubicMultiGraph V E) : MultiGraph V E :=
  ⟨G.src,G.tgt⟩

def toGeneral (G : MultiGraph V E) : CampaignXXXIIPhaseThree.GeneralGraph95 V E :=
  ⟨G.src,G.dst⟩

def fromGeneral (G : CampaignXXXIIPhaseThree.GeneralGraph95 V E) : MultiGraph V E :=
  ⟨G.src,G.tgt⟩

theorem typed_roundtrip (G : CampaignXXXIIPhaseThree.GeneralGraph95 V E) :
    toGeneral (fromGeneral G) = G := rfl

theorem general_roundtrip (G : MultiGraph V E) : fromGeneral (toGeneral G) = G := rfl

def sets [Fintype E] (M : Fin n → E → Bool) := fun i => row (M i)
def bits [DecidableEq E] (A : Fin n → Finset E) := fun i e => decide (e ∈ A i)

variable [Fintype E] [DecidableEq V]

theorem sets_bits [DecidableEq E] (A : Fin n → Finset E) : sets (bits A) = A := by
  funext i
  ext e
  simp [sets,row,bits]

theorem bits_sets [DecidableEq E] (M : Fin n → E → Bool) : bits (sets M) = M := by
  funext i e
  simp [sets,row,bits]

theorem hits_sets [DecidableEq E] (M : Fin n → E → Bool) (e : E) :
    CampaignXXXII.hits (sets M) e = hits M e := by
  simp [CampaignXXXII.hits,hits,sets,row]

theorem sets_front (M : Fin 6 → E → Bool) :
    sets (firstThree M) = CampaignXXXII.front (sets M) := rfl

omit [Fintype E] in
theorem count_incident (G : MultiGraph V E) (h : ∀ e, G.src e ≠ G.dst e)
    (A : Finset E) (x : V) :
    degree G A x = (A.filter fun e => G.src e = x ∨ G.dst e = x).card := by
  classical
  have hd : Disjoint (A.filter fun e => G.src e = x) (A.filter fun e => G.dst e = x) :=
    disjoint_left.mpr fun e he hf => h e ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  unfold degree incEdges
  rw [← card_union_of_disjoint hd, filter_or]

theorem loopless (G : MultiGraph V E) (c : Cubic G) (b : Bridgeless G) :
    ∀ e, G.src e ≠ G.dst e := CampaignXXXII.loopless_of_cubic_cuts _ _ c b

def toFrozenGraph (G : MultiGraph V E) (c : Cubic G) (b : Bridgeless G) :
    CubicMultiGraph V E where
  src := G.src
  tgt := G.dst
  loopless := loopless G c b
  degree x := (count_incident G (loopless G c b) univ x).symm.trans (c x)

theorem of_to (G : MultiGraph V E) (c : Cubic G) (b : Bridgeless G) :
    ofFrozenGraph (toFrozenGraph G c b) = G := rfl

variable (G : CubicMultiGraph V E)

theorem of_cubic : Cubic (ofFrozenGraph G) :=
  fun x => (count_incident _ G.loopless univ x).trans (G.degree x)

theorem to_of (b : Bridgeless (ofFrozenGraph G)) :
    toFrozenGraph (ofFrozenGraph G) (of_cubic G) b = G := rfl

theorem cut_eq (S : Finset V) :
    cutEdges (ofFrozenGraph G) S = CampaignXXVIIIPhaseTwo.cutEdges G S := by
  ext e
  unfold cutEdges CampaignXXVIIIPhaseTwo.cutEdges
  rw [mem_filter,mem_filter]
  unfold CampaignXXVIIIPhaseTwo.Crosses ofFrozenGraph
  dsimp only
  tauto

theorem bridge_iff [Fintype V] [DecidableEq E] :
    Bridgeless (ofFrozenGraph G) ↔ CampaignXXVIII.Bridgeless G := by
  refine ⟨CampaignXXXIIPhaseThree.cubic_bridgeless_from_cuts95 G,?_⟩
  intro h S hs
  rw [cut_eq] at hs
  obtain ⟨e,he⟩ := card_eq_one.mp hs
  exact CampaignXXVIIIPhaseThree.cut_singleton_not_bridgeless _ _ e he h

theorem pm_iff (p : E → Bool) :
    IsPerfectMatching (ofFrozenGraph G) p ↔ CampaignXXVIII.IsPerfectMatching G (row p) := by
  unfold IsPerfectMatching CampaignXXVIII.IsPerfectMatching
  exact forall_congr' fun x => (count_incident _ G.loopless _ x).congr_left

theorem even_iff (p : E → Bool) :
    IsEvenSubgraph (ofFrozenGraph G) p ↔ EvenSub G (row p) := by
  unfold IsEvenSubgraph EvenSub
  apply forall_congr'
  intro x
  rw [count_incident _ G.loopless]
  rfl

variable [DecidableEq E]

theorem bf_iff (M : Fin 6 → E → Bool) :
    IsBFCover (ofFrozenGraph G) M ↔ BFCover G (sets M) := by
  refine and_congr (forall_congr' fun i => pm_iff G (M i)) ?_
  change (∀ e, hits M e = 2) ↔ ∀ e, CampaignXXXII.hits (sets M) e = 2
  simp only [hits_sets]

theorem cdc_iff (C : Fin 5 → E → Bool) :
    IsFiveCDC (ofFrozenGraph G) C ↔ CDC G (sets C) :=
  and_congr (forall_congr' fun i => even_iff G (C i)) (by simp only [hits_sets])

theorem edge_iff (M : Fin 6 → E → Bool) (C : Fin n → E → Bool) :
    (∀ e, seamRule (hits (firstThree M) e) (hits C e)) ↔
    ∀ e, CampaignXXXII.rule (CampaignXXXII.hits (CampaignXXXII.front (sets M)) e)
      (CampaignXXXII.hits (sets C) e) := by
  rw [← sets_front]
  simp only [hits_sets, seamRule, CampaignXXXII.rule]

theorem witness_iff (M : Fin 6 → E → Bool) (C : Fin 3 → E → Bool) :
    IsAlternatingSeamCover (ofFrozenGraph G) M C ↔
    BFCover G (sets M) ∧ Extends G (sets M) (sets C) :=
  and_congr (bf_iff G M) (and_congr (forall_congr' fun i => even_iff G (C i)) (edge_iff M C))

def HasSeam (H : MultiGraph V E) := ∃ M C, IsAlternatingSeamCover H M C

theorem has_iff : HasSeam (ofFrozenGraph G) ↔ CampaignXXXII.AlternatingSeamCover G := by
  constructor
  · rintro ⟨M,C,h⟩
    exact ⟨_,_,(witness_iff G M C).mp h⟩
  · rintro ⟨M,C,h,k⟩
    refine ⟨bits M,bits C,(witness_iff G _ _).mpr ?_⟩
    rw [sets_bits,sets_bits]
    exact ⟨h,k⟩

theorem bf_exists_iff : (∃ M, IsBFCover (ofFrozenGraph G) M) ↔ ∃ M, BFCover G M := by
  constructor
  · rintro ⟨M,h⟩
    exact ⟨_,(bf_iff G M).mp h⟩
  · rintro ⟨M,h⟩
    exact ⟨bits M,(bf_iff G _).mpr (by rw [sets_bits]; exact h)⟩

theorem cdc_exists_iff : (∃ C, IsFiveCDC (ofFrozenGraph G) C) ↔ ∃ C, CDC G C := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨_,(cdc_iff G C).mp h⟩
  · rintro ⟨C,h⟩
    exact ⟨bits C,(cdc_iff G _).mpr (by rw [sets_bits]; exact h)⟩

def HasFR (H : MultiGraph V E) : Prop :=
  ∃ A : Fin 3 → E → Bool, (∀ i, IsPerfectMatching H (A i)) ∧ ∀ e, ¬ ∀ i, A i e = true

theorem fr_iff : HasFR (ofFrozenGraph G) ↔ CampaignXXXII.FanRaspaud G := by
  constructor
  · rintro ⟨M,h,k⟩
    refine ⟨sets M,fun i => (pm_iff G _).mp (h i),?_⟩
    simpa only [sets,row,mem_filter,mem_univ,true_and] using k
  · rintro ⟨M,h,k⟩
    refine ⟨bits M,fun i => (pm_iff G _).mpr ?_,by simpa [bits] using k⟩
    change CampaignXXVIII.IsPerfectMatching G (sets (bits M) i)
    rw [sets_bits]
    exact h i

end NextRiemannChallenge.AlternatingSeamCover

namespace NextRiemannChallenge.AlternatingSeamCover
open CampaignXXVIII (CubicMultiGraph BFCover ClassOne)
open CampaignXXXII (SeamLaw CDC Extends ParityFill)
open CampaignXXXIIPhaseTwo
open CampaignXXXIIPhaseThree (Tree95 treelike95)
open CampaignXXVIIIPhaseThree (PetersenColorable g52Chain)
open Finset
universe u v w z

theorem transfer
    (P : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E], MultiGraph V E → Prop)
    (Q : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E], CubicMultiGraph V E → Prop)
    (h : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : CubicMultiGraph V E), P (ofFrozenGraph G) ↔ Q G) :
    (∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : MultiGraph V E), Cubic G → Bridgeless G → P G) ↔
    (∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : CubicMultiGraph V E), CampaignXXVIII.Bridgeless G → Q G) := by
  constructor
  · intro a V E _ _ _ _ G b
    exact (h G).mp (a V E _ (of_cubic G) ((bridge_iff G).mpr b))
  · intro a V E _ _ _ _ G c b
    let H := toFrozenGraph G c b
    exact (h H).mpr (a V E H ((bridge_iff H).mp b))

theorem standalone_alternatingSeamCover_iff_frozen :
    AlternatingSeamCover.{u,v} ↔ SeamLaw.{u,v} :=
  transfer (fun G => HasSeam G) (fun G => CampaignXXXII.AlternatingSeamCover G) (fun G => has_iff G)

theorem standalone_bergeFulkerson_iff_frozen :
    BergeFulkerson.{u,v} ↔ CampaignXXVIII.BergeFulkerson.{u,v} :=
  transfer (fun G => ∃ M, IsBFCover G M) (fun G => ∃ M, BFCover G M) (fun G => bf_exists_iff G)

def FrozenFanLaw : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), CampaignXXVIII.Bridgeless G → CampaignXXXII.FanRaspaud G

theorem standalone_fanRaspaud_iff_frozen : FanRaspaud.{u,v} ↔ FrozenFanLaw.{u,v} :=
  transfer (fun G => HasFR G) (fun G => CampaignXXXII.FanRaspaud G) (fun G => fr_iff G)

theorem standalone_cubicFiveCDC_iff_frozen :
    CubicFiveCDC.{u,v} ↔ CampaignXXXII.FiveCDC.{u,v} :=
  transfer (fun G => ∃ C, IsFiveCDC G C) (fun G => ∃ C, CDC G C) (fun G => cdc_exists_iff G)

theorem spec_alternatingSeamCover_implies_bergeFulkerson (h : AlternatingSeamCover.{u,v}) :
    BergeFulkerson.{u,v} := by
  intro V E _ _ _ _ G c b
  obtain ⟨M,_,hm,_⟩ := h V E G c b
  exact ⟨M,hm⟩

theorem spec_alternatingSeamCover_implies_fanRaspaud (h : AlternatingSeamCover.{u,v}) :
    FanRaspaud.{u,v} := by
  apply standalone_fanRaspaud_iff_frozen.mpr
  intro V E _ _ _ _ G b
  exact CampaignXXXII.asc_fan (standalone_alternatingSeamCover_iff_frozen.mp h V E G b)

theorem spec_alternatingSeamCover_implies_cubicFiveCDC (h : AlternatingSeamCover.{u,v}) :
    CubicFiveCDC.{u,v} :=
  standalone_cubicFiveCDC_iff_frozen.mpr
    (CampaignXXXII.asc_five (standalone_alternatingSeamCover_iff_frozen.mp h))

section Darts
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]

theorem dart_degree [DecidableEq E] (H : MultiGraph V E) (p : E → Bool) (x : V) :
    (univ.filter fun d : E × Bool => d.1 ∈ row p ∧
      CampaignXXXIIPhaseThree.owner95 (toGeneral H) d = x).card = degree H (row p) x := by
  classical
  unfold degree incEdges
  rw [card_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, CampaignXXXIIPhaseThree.owner95, toGeneral,
    ite_true, Bool.false_eq_true, ite_false, Finset.sum_add_distrib]
  rw [add_comm,← card_filter,← card_filter, row, filter_filter,filter_filter]
  simp

variable [DecidableEq E]

theorem general_cdc_iff (H : MultiGraph V E) (C : Fin 5 → E → Bool) :
    IsFiveCDC H C ↔ CampaignXXXIIPhaseThree.GeneralCDC95 (toGeneral H) (sets C) := by
  unfold IsFiveCDC CampaignXXXIIPhaseThree.GeneralCDC95
  simp only [hits_sets]
  refine and_congr (forall_congr' fun i => forall_congr' fun x => ?_) Iff.rfl
  exact iff_of_eq (congrArg (fun m : ℕ => m % 2 = 0) (dart_degree H (C i) x).symm)

theorem standalone_generalBridgelessFiveCDC_iff_frozen :
    GeneralBridgelessFiveCDC.{u,v} ↔ CampaignXXXIIPhaseThree.GeneralBridgelessFiveCDC.{u,v} := by
  constructor
  · intro h V E _ _ _ _ G b
    obtain ⟨C,hc⟩ := h V E (fromGeneral G) b
    exact ⟨_,(general_cdc_iff _ C).mp hc⟩
  · intro h V E _ _ _ _ G b
    obtain ⟨C,hc⟩ := h V E (toGeneral G) b
    exact ⟨bits C,(general_cdc_iff _ _).mpr (by rw [sets_bits]; exact hc)⟩

end Darts

/-- The cubic expansion has dart vertices in the edge universe. Transport
its vertex set through a finite ordinal rather than equating universes. -/
theorem seam_change_vertex_universe (h : SeamLaw.{u,v}) : SeamLaw.{w,v} := by
  intro V E _ _ _ _ G hb
  let W := ULift.{u} (Fin (Fintype.card V))
  let p : V ≃ W := (Fintype.equivFin V).trans Equiv.ulift.symm
  let H : CubicMultiGraph W E := {
    src := p ∘ G.src
    tgt := p ∘ G.tgt
    loopless := fun e => fun he => G.loopless e (p.injective he)
    degree := by
      intro x
      obtain ⟨y,rfl⟩ := p.surjective x
      simpa only [Function.comp_apply, Equiv.apply_eq_iff_eq] using G.degree y }
  have I : CampaignXXXII.SeamIso G H :=
    ⟨p,Equiv.refl _,by intro e x; simp [CampaignXXVIII.Incident,H]⟩
  apply (CampaignXXXII.alternating_seam_iso I).mpr
  apply h W E H
  apply CampaignXXXIIPhaseThree.cubic_bridgeless_from_cuts95
  intro S
  have cut := (bridge_iff G).mpr hb (univ.filter fun x => p x ∈ S)
  simpa [cutEdges,ofFrozenGraph,H] using cut

theorem spec_alternatingSeamCover_implies_generalFiveCDC (h : AlternatingSeamCover.{u,v}) :
    GeneralBridgelessFiveCDC.{u,v} :=
  standalone_generalBridgelessFiveCDC_iff_frozen.mpr
    (CampaignXXXIIPhaseThree.seam_implies_general95
      (seam_change_vertex_universe (standalone_alternatingSeamCover_iff_frozen.mp h)))

section Reduction
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Connected (H : MultiGraph V E) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun a b => ∃ e, (H.src e = a ∧ H.dst e = b) ∨
    (H.dst e = a ∧ H.src e = b)) x y

def Simple (H : MultiGraph V E) : Prop :=
  ∀ e f, ((H.src e = H.src f ∧ H.dst e = H.dst f) ∨
    (H.src e = H.dst f ∧ H.dst e = H.src f)) → e = f

/-- In a cubic graph the leftover edges form the third matching. -/
def Tait (H : MultiGraph V E) : Prop :=
  ∃ a b, IsPerfectMatching H a ∧ IsPerfectMatching H b ∧ Disjoint (row a) (row b)

def Reduced (H : MultiGraph V E) : Prop :=
  Connected H ∧ Simple H ∧ (∀ e, H.src e ≠ H.dst e) ∧
    (∀ S, 0 < (cutEdges H S).card → 3 ≤ (cutEdges H S).card) ∧ ¬ Tait H

omit [Fintype V] in
theorem tait_iff (G : CubicMultiGraph V E) : Tait (ofFrozenGraph G) ↔ ClassOne G := by
  constructor
  · rintro ⟨a,b,ha,hb,hd⟩
    exact ⟨_,_,(pm_iff G a).mp ha,(pm_iff G b).mp hb,hd⟩
  · rintro ⟨a,b,ha,hb,hd⟩
    refine ⟨fun e => decide (e ∈ a),fun e => decide (e ∈ b),(pm_iff G _).mpr ?_,
      (pm_iff G _).mpr ?_,?_⟩
    all_goals simp [row,ha,hb,hd]

omit [Fintype V] in
theorem reduced_graph_iff (G : CubicMultiGraph V E) :
    Reduced (ofFrozenGraph G) ↔ SeamConnected G ∧ SeamSimple G ∧
      (∀ S, 0 < (CampaignXXVIIIPhaseTwo.cutEdges G S).card →
        3 ≤ (CampaignXXVIIIPhaseTwo.cutEdges G S).card) ∧ ¬ ClassOne G := by
  unfold Reduced
  simp only [cut_eq,tait_iff,and_iff_right (show ∀ e, (ofFrozenGraph G).src e ≠
    (ofFrozenGraph G).dst e from G.loopless)]
  rfl

def ReducedLaw : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E), Cubic G → Bridgeless G → Reduced G → HasSeam G

theorem spec_reduced_iff : AlternatingSeamCover.{u,v} ↔ ReducedLaw.{u,v} := by
  constructor
  · intro h V E _ _ _ _ G c b _
    exact h V E G c b
  · intro h
    apply standalone_alternatingSeamCover_iff_frozen.mpr
    apply seamLaw_reduced_iff94.mpr
    intro V E _ _ _ _ G hb hc hs hk hn
    exact (has_iff G).mp (h V E _ (of_cubic G) ((bridge_iff G).mpr hb)
      ((reduced_graph_iff G).mpr ⟨hc,hs,hk,hn⟩))

/-- Failure has a witness in the reduced domain, without a uniqueness assertion. -/
theorem spec_minimal_counterexample_iff :
    ¬ AlternatingSeamCover.{u,v} ↔
      ∃ (V : Type u) (E : Type v) (_ : Fintype V) (_ : Fintype E)
        (_ : DecidableEq V) (_ : DecidableEq E) (G : MultiGraph V E),
        Cubic G ∧ Bridgeless G ∧ Reduced G ∧ ¬ HasSeam G := by
  classical
  rw [spec_reduced_iff, ReducedLaw]
  simp only [not_forall,exists_prop]

/- Even without assuming bridgelessness on the loopless carriers. -/
omit [Fintype V] in
theorem spec_triangle_on_carriers {W : Type w} {D : Type z}
    [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (G : CubicMultiGraph V E) (H : CubicMultiGraph W D)
    (t : SeamTriangleExpansion94 G H) :
    HasSeam (ofFrozenGraph H) ↔ HasSeam (ofFrozenGraph G) :=
  (has_iff H).trans ((seam_triangle_expansion_iff94 G H t).trans (has_iff G).symm)

omit [Fintype V] in
theorem spec_triangle_expansion_iff {W : Type w} {D : Type z}
    [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (G : MultiGraph V E) (H : MultiGraph W D)
    (cg : Cubic G) (bg : Bridgeless G) (ch : Cubic H) (bh : Bridgeless H)
    (t : SeamTriangleExpansion94 (toFrozenGraph G cg bg) (toFrozenGraph H ch bh)) :
    HasSeam H ↔ HasSeam G :=
  spec_triangle_on_carriers _ _ t

end Reduction

section Fixed
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] in
theorem fixed_iff (G : CubicMultiGraph V E) (M : Fin 6 → E → Bool)
    (h : IsBFCover (ofFrozenGraph G) M) :
    (∃ C, IsAlternatingSeamCover (ofFrozenGraph G) M C) ↔ ParityFill G (sets M) := by
  have hb := (bf_iff G _).mp h
  rw [← CampaignXXXII.extension_iff_parity_fill hb]
  constructor
  · rintro ⟨C,hc⟩
    exact ⟨_,((witness_iff G _ _).mp hc).2⟩
  · rintro ⟨C,hc⟩
    exact ⟨bits C,(witness_iff G _ _).mpr (by rw [sets_bits]; exact ⟨hb,hc⟩)⟩

omit [Fintype V] in
theorem spec_extension_iff_parity_fill (H : MultiGraph V E) (c : Cubic H) (b : Bridgeless H)
    (M : Fin 6 → E → Bool) (hm : IsBFCover H M) :
    (∃ C, IsAlternatingSeamCover H M C) ↔ ParityFill (toFrozenGraph H c b) (sets M) :=
  fixed_iff (toFrozenGraph H c b) M hm

theorem spec_parity_fill_iff_component (H : MultiGraph V E) (c : Cubic H) (b : Bridgeless H)
    (M : Fin 6 → E → Bool) (hm : IsBFCover H M) :
    (∃ C, IsAlternatingSeamCover H M C) ↔
      ∀ S, D1Component94 (toFrozenGraph H c b) (sets M) S →
        (S.filter (seamVertex94 (toFrozenGraph H c b) (sets M))).card % 2 = 0 := by
  let G := toFrozenGraph H c b
  have hf := (bf_iff G M).mp hm
  refine (fixed_iff G M hm).trans ((parity_fill_iff_component94 G hf).trans ?_)
  simp only [G,marked_cut_seam_vertices94 _ hf]

def Avoid (H : MultiGraph V E) : Prop :=
  ∃ M C, IsAlternatingSeamCover H M C ∧
    ∀ i, Disjoint (row (firstThree M i)) (row (C i))

omit [Fintype V] in
theorem avoid_bridge (G : CubicMultiGraph V E) :
    Avoid (ofFrozenGraph G) ↔ CampaignXXXII.ExactC3Avoid G := by
  constructor
  · rintro ⟨M,C,h,d⟩
    obtain ⟨hm,hc⟩ := (witness_iff G _ _).mp h
    exact ⟨_,_,hm,hc,d⟩
  · rintro ⟨M,C,hm,hc,d⟩
    refine ⟨bits M,bits C,(witness_iff G _ _).mpr ?_,?_⟩
    · rw [sets_bits,sets_bits]
      exact ⟨hm,hc⟩
    · change ∀ i, Disjoint (CampaignXXXII.front (sets (bits M)) i) (sets (bits C) i)
      rw [sets_bits,sets_bits]
      exact d

omit [Fintype V] in
theorem spec_avoid_iff_petersen (H : MultiGraph V E) (c : Cubic H) (b : Bridgeless H) :
    Avoid H ↔ PetersenColorable (toFrozenGraph H c b) :=
  (avoid_bridge (toFrozenGraph H c b)).trans (CampaignXXXII.avoid_iff_petersen _)

end Fixed

open CampaignXXVIII (petersenGraph)
open CampaignXXXII (cdcTwoK4Graph cdcTwoK4Colors)
open CampaignXXVIIIPhaseThree (WChainV)

theorem spec_infinite_post_petersen_separation (k : ℕ) :
    Fintype.card (WChainV k) = 52 + 8*k ∧
      Cubic (ofFrozenGraph (g52Chain k)) ∧ Bridgeless (ofFrozenGraph (g52Chain k)) ∧
      Connected (ofFrozenGraph (g52Chain k)) ∧ Simple (ofFrozenGraph (g52Chain k)) ∧
      ¬ Tait (ofFrozenGraph (g52Chain k)) ∧ ¬ PetersenColorable (g52Chain k) ∧
      ¬ Avoid (ofFrozenGraph (g52Chain k)) ∧ HasSeam (ofFrozenGraph (g52Chain k)) := by
  obtain ⟨hv,_,hc,hs,hb,ht,hp,ha,hw⟩ := CampaignXXXIIPhaseThree.g95Family k
  exact ⟨hv,of_cubic _,(bridge_iff _).mpr hb,hc,hs,mt (tait_iff _).mp ht,hp,
    mt (avoid_bridge _).mp ha,(has_iff _).mpr hw⟩

theorem spec_treelike_reduced_witness (l r : Tree95) :
    Cubic (ofFrozenGraph (treelike95 l r)) ∧ Bridgeless (ofFrozenGraph (treelike95 l r)) ∧
    Reduced (ofFrozenGraph (treelike95 l r)) ∧ HasSeam (ofFrozenGraph (treelike95 l r)) := by
  obtain ⟨hc,hs,hb,hk,hn,h⟩ := CampaignXXXIIPhaseThree.treelike_reduced95 l r
  exact ⟨of_cubic _,(bridge_iff _).mpr hb,(reduced_graph_iff _).mpr ⟨hc,hs,hk,hn⟩,
    (has_iff _).mpr h⟩

theorem spec_petersen_sharp :
    Cubic (ofFrozenGraph petersenGraph) ∧ Bridgeless (ofFrozenGraph petersenGraph) ∧
    HasSeam (ofFrozenGraph petersenGraph) ∧
    (¬ ∃ (M : Fin 6 → Fin 15 → Bool) (C : Fin 2 → Fin 15 → Bool),
      IsBFCover (ofFrozenGraph petersenGraph) M ∧
      (∀ i, IsEvenSubgraph (ofFrozenGraph petersenGraph) (C i)) ∧
      ∀ e, seamRule (hits (firstThree M) e) (hits C e)) ∧
    (¬ ∃ M C, IsAlternatingSeamCover (ofFrozenGraph petersenGraph) M C ∧
      ∀ e, hits (firstThree M) e = 1 → hits C e = 1) := by
  refine ⟨of_cubic _,(bridge_iff _).mpr CampaignXXVIII.petersenBridgeless,
    (has_iff _).mpr CampaignXXXII.petersenAlternatingSeam,?_,?_⟩
  · rintro ⟨M,C,hm,hc,he⟩
    exact CampaignXXXII.petersen_two_rows_refuted93
      ⟨sets M,sets C,(bf_iff _ _).mp hm,fun i => (even_iff _ _).mp (hc i),(edge_iff _ _).mp he⟩
  · rintro ⟨M,C,h,h1⟩
    obtain ⟨hm,hc⟩ := (witness_iff _ _ _).mp h
    apply CampaignXXXII.petersen_single_hits_refuted93
    refine ⟨_,_,hm,hc,?_⟩
    rw [← sets_front]
    simpa only [hits_sets] using h1

theorem spec_celmins_swart_obstruction :
    Cubic (ofFrozenGraph cel94Graph) ∧ Bridgeless (ofFrozenGraph cel94Graph) ∧
    Connected (ofFrozenGraph cel94Graph) ∧
    IsAlternatingSeamCover (ofFrozenGraph cel94Graph) (bits cel94GoodCover) (bits cel94GoodCycles) ∧
    ∀ π : Equiv.Perm (Fin 6), IsBFCover (ofFrozenGraph cel94Graph) (bits (cel94BadCover ∘ π)) ∧
      ¬ ∃ C, IsAlternatingSeamCover (ofFrozenGraph cel94Graph) (bits (cel94BadCover ∘ π)) C := by
  refine ⟨of_cubic _,(bridge_iff _).mpr cel94Bridgeless,cel94_connected,
    (witness_iff _ _ _).mpr ?_,?_⟩
  · rw [sets_bits,sets_bits]
    exact ⟨cel94GoodBF,cel94GoodExtends⟩
  · intro π
    refine ⟨(bf_iff _ _).mpr (by rw [sets_bits]; exact cel94_permBF π),?_⟩
    rintro ⟨C,h⟩
    have he := ((witness_iff _ _ _).mp h).2
    rw [sets_bits] at he
    exact cel94_noExtend π ⟨_,he⟩

theorem spec_cdc_nonextendable :
    Cubic (ofFrozenGraph cdcTwoK4Graph) ∧ Bridgeless (ofFrozenGraph cdcTwoK4Graph) ∧
    IsFiveCDC (ofFrozenGraph cdcTwoK4Graph) (bits cdcTwoK4Colors) ∧
    ∀ π : Equiv.Perm (Fin 5), ¬ ∃ M C,
      IsAlternatingSeamCover (ofFrozenGraph cdcTwoK4Graph) M C ∧
      CampaignXXXII.completeRows (sets M) (sets C) = cdcTwoK4Colors ∘ π := by
  refine ⟨of_cubic _,(bridge_iff _).mpr CampaignXXXII.cdcTwoK4_bridgeless,
    (cdc_iff _ _).mpr (by rw [sets_bits]; exact CampaignXXXII.cdcTwoK4_cdc),?_⟩
  rintro π ⟨M,C,h,eq⟩
  obtain ⟨hm,hc⟩ := (witness_iff _ _ _).mp h
  exact CampaignXXXII.cdc_unpairable93 π ⟨_,_,hm,hc,eq⟩

end NextRiemannChallenge.AlternatingSeamCover
