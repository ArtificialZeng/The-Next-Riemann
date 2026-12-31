module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.ThreeComplementCurrent
public import NextRiemannChallenge.CampaignXXVIIIPhaseThree

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.ThreeComplementCurrent
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]

/-- No choice of new edge indices, order or orientation. -/
def toFrozenGraph (G : CubicMultiGraph V E) : CampaignXXVIII.CubicMultiGraph V E :=
  ⟨G.src, G.tgt, G.loopless, G.degree⟩

def ofFrozenGraph (G : CampaignXXVIII.CubicMultiGraph V E) : CubicMultiGraph V E :=
  ⟨G.src, G.tgt, G.loopless, G.degree⟩

theorem ofFrozen_toFrozen (G : CubicMultiGraph V E) : ofFrozenGraph (toFrozenGraph G) = G := rfl
theorem toFrozen_ofFrozen (G : CampaignXXVIII.CubicMultiGraph V E) :
    toFrozenGraph (ofFrozenGraph G) = G := rfl

variable (G : CubicMultiGraph V E)

theorem standalone_bridgeless_iff_frozen :
    Bridgeless G ↔ CampaignXXVIII.Bridgeless (toFrozenGraph G) := Iff.rfl

theorem standalone_flow_iff_frozen (f : E → ZMod 5) :
    Flow G f ↔ CampaignXXVIII.Flow (toFrozenGraph G) f := Iff.rfl

theorem standalone_matching_iff_frozen (M : Finset E) :
    IsPerfectMatching G M ↔ CampaignXXVIII.IsPerfectMatching (toFrozenGraph G) M := Iff.rfl

variable [DecidableEq E]

theorem standalone_bfCover_iff_frozen (M : Fin 6 → Finset E) :
    BFCover G M ↔ CampaignXXVIII.BFCover (toFrozenGraph G) M := Iff.rfl

theorem standalone_activeComplementWitness_iff_frozen (k : ℕ) :
    ActiveComplementWitness G k ↔ CampaignXXVIII.ActiveComplementWitness (toFrozenGraph G) k :=
  Iff.rfl

theorem standalone_complementCurrentLaw_iff_frozen (k : ℕ) :
    ComplementCurrentLaw.{u,v} k ↔ CampaignXXVIII.ComplementCurrentLaw.{u,v} k :=
  ⟨fun h V E _ _ _ _ H => h V E (ofFrozenGraph H),
   fun h V E _ _ _ _ H => h V E (toFrozenGraph H)⟩

theorem standalone_threeComplementCurrentLaw_iff_frozen :
    ThreeComplementCurrentLaw.{u,v} ↔ CampaignXXVIII.ThreeComplementCurrentLaw.{u,v} :=
  standalone_complementCurrentLaw_iff_frozen 3

theorem standalone_tutteFiveFlow_iff_frozen :
    TutteFiveFlow.{u,v} ↔ CampaignXXVIII.TutteFiveFlow.{u,v} :=
  ⟨fun h V E _ _ _ _ H => h V E (ofFrozenGraph H),
   fun h V E _ _ _ _ H => h V E (toFrozenGraph H)⟩

theorem standalone_bergeFulkerson_iff_frozen :
    BergeFulkerson.{u,v} ↔ CampaignXXVIII.BergeFulkerson.{u,v} :=
  ⟨fun h V E _ _ _ _ H => h V E (ofFrozenGraph H),
   fun h V E _ _ _ _ H => h V E (toFrozenGraph H)⟩

theorem threeComplementCurrentLaw_implies_tutteFiveFlow
    (h : ThreeComplementCurrentLaw.{u,v}) : TutteFiveFlow.{u,v} := by
  intro V E _ _ _ _ H hb
  obtain ⟨_, f, _, _, _, hn⟩ := h V E H hb
  exact ⟨fun e => ∑ i, f i e, hn⟩

theorem threeComplementCurrentLaw_implies_bergeFulkerson
    (h : ThreeComplementCurrentLaw.{u,v}) : BergeFulkerson.{u,v} := by
  intro V E _ _ _ _ H hb
  obtain ⟨M, _, hm, _⟩ := h V E H hb
  exact ⟨M, hm⟩

theorem twoComplementCurrentLaw_refuted : ¬ ComplementCurrentLaw.{0,0} 2 :=
  mt (standalone_complementCurrentLaw_iff_frozen 2).mp CampaignXXVIII.twoComplementCurrentLaw_refuted

theorem activeComplementWitness_two_iff_classOne [Fintype V] :
    ActiveComplementWitness G 2 ↔ ClassOne G :=
  CampaignXXVIII.activeComplementWitness_two_iff_classOne (toFrozenGraph G)

section Gauge

variable (M : Fin 6 → Finset E) (f : Fin 6 → E → ZMod 5) (π : Equiv.Perm (Fin 6))

theorem slots_bfCover_iff : BFCover G (M ∘ π) ↔ BFCover G M := by
  constructor
  · intro h
    simpa [Function.comp_def] using
      (show BFCover G ((M ∘ π) ∘ π.symm) from
        CampaignXXVIIIPhaseTwo.cover_index_permutation (toFrozenGraph G) _ π.symm h)
  · exact CampaignXXVIIIPhaseTwo.cover_index_permutation (toFrozenGraph G) M π

omit [DecidableEq E] in
theorem slots_supported_iff :
    (∀ i, ComplementSupported G (M (π i)) (f (π i))) ↔
      ∀ i, ComplementSupported G (M i) (f i) :=
  ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩

omit [DecidableEq E] in
theorem slots_count :
    (Finset.univ.filter fun i => f (π i) ≠ 0).card =
      (Finset.univ.filter fun i => f i ≠ 0).card :=
  CampaignXXVIIIPhaseTwo.filter_card_perm π (fun i => f i ≠ 0)

omit [DecidableEq E] in
theorem slots_nowhereZero_iff :
    NowhereZeroFlow G (fun e => ∑ i, f (π i) e) ↔ NowhereZeroFlow G (fun e => ∑ i, f i e) := by
  rw [show (fun e => ∑ i, f (π i) e) = (fun e => ∑ i, f i e) from
    funext fun e => Equiv.sum_comp π (fun i => f i e)]

variable (a : (ZMod 5)ˣ)

omit [DecidableEq E] in
theorem scale_flow_iff (g : E → ZMod 5) :
    Flow G (fun e => a.val * g e) ↔ Flow G g := by
  constructor
  · intro h
    have hi : Flow G (fun e => (↑a⁻¹ : ZMod 5) * (a.val * g e)) :=
      CampaignXXVIII.flow_scale (toFrozenGraph G) _ h _
    simpa [← mul_assoc] using hi
  · exact fun h => CampaignXXVIII.flow_scale (toFrozenGraph G) g h _

omit [DecidableEq E] in
theorem scale_supported_iff (m : Finset E) (g : E → ZMod 5) :
    ComplementSupported G m (fun e => a.val * g e) ↔ ComplementSupported G m g := by
  simp [ComplementSupported, scale_flow_iff]

omit [DecidableEq E] in
theorem scale_rows_iff (b : Fin 6 → (ZMod 5)ˣ) :
    (∀ i, ComplementSupported G (M i) (fun e => (b i).val * f i e)) ↔
      ∀ i, ComplementSupported G (M i) (f i) :=
  forall_congr' fun i => scale_supported_iff G (b i) _ _

omit [DecidableEq E] in
theorem scale_rows_count (b : Fin 6 → (ZMod 5)ˣ) :
    (Finset.univ.filter fun i => (fun e => (b i).val * f i e) ≠ 0).card =
      (Finset.univ.filter fun i => f i ≠ 0).card := by
  congr 1
  ext i
  simp [funext_iff]

omit [DecidableEq E] in
theorem scale_total_iff :
    NowhereZeroFlow G (fun e => ∑ i, a.val * f i e) ↔
      NowhereZeroFlow G (fun e => ∑ i, f i e) := by
  simp [← Finset.mul_sum, NowhereZeroFlow, scale_flow_iff]

end Gauge
end NextRiemannChallenge.ThreeComplementCurrent

namespace NextRiemannChallenge.ThreeComplementCurrent
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- At zero budget the empty graph is the sole boundary case. -/
theorem active_zero_iff_empty (G : CubicMultiGraph V E) :
    ActiveComplementWitness G 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨_, f, _, _, hk, hn⟩
    have h : ∀ i, f i = 0 := by
      intro i
      by_contra hi
      have hp : 0 < (Finset.univ.filter fun i => f i ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact (not_lt_of_ge hk) hp
    constructor
    intro v
    obtain ⟨e, _⟩ := Finset.card_pos.mp (show 0 <
      (Finset.univ.filter fun e => G.src e = v ∨ G.tgt e = v).card by rw [G.degree]; decide)
    exact hn.2 e (by simp [h])
  · intro hv
    exact ⟨fun _ => ∅, fun _ => 0,
      ⟨fun _ v => (hv.false v).elim, fun e => (hv.false (G.src e)).elim⟩,
      fun _ => ⟨fun v => (hv.false v).elim, fun e _ => (hv.false (G.src e)).elim⟩,
      by simp, fun v => (hv.false v).elim, fun e => (hv.false (G.src e)).elim⟩

end NextRiemannChallenge.ThreeComplementCurrent

namespace NextRiemannChallenge.ThreeComplementCurrent
open scoped BigOperators
universe u v

theorem ofFrozenGraph_active_iff {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CampaignXXVIII.CubicMultiGraph V E) (k : ℕ) :
    ActiveComplementWitness (ofFrozenGraph G) k ↔ CampaignXXVIII.ActiveComplementWitness G k :=
  Iff.rfl

def standalonePetersen : CubicMultiGraph (Fin 10) (Fin 15) :=
  ofFrozenGraph CampaignXXVIII.petersenGraph

def PetersenColorable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E) : Prop :=
  ∃ c : E → Fin 15, ∀ v, ∃ u : Fin 10,
    (Finset.univ.filter (fun e => Incident G e v)).image c =
      Finset.univ.filter (fun e => Incident standalonePetersen e u)

def FixedActiveComplementWitness {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CubicMultiGraph V E)
    (Ms : Fin 6 → Finset E) (k : ℕ) : Prop :=
  BFCover G Ms ∧ ∃ fs : Fin 6 → E → ZMod 5,
    (∀ i, ComplementSupported G (Ms i) (fs i)) ∧
    ((Finset.univ.filter fun i => fs i ≠ 0).card ≤ k) ∧
    NowhereZeroFlow G (fun e => ∑ i, fs i e)

def IntegerFlow {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) (f : E → ℤ) : Prop :=
  ∀ v, ∑ e, ((if G.src e=v then f e else 0) - (if G.tgt e=v then f e else 0)) = 0

def IntegerComplementOrientation {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CubicMultiGraph V E)
    (M : Finset E) (f : E → ℤ) : Prop :=
  IntegerFlow G f ∧ ∀ e, if e∈M then f e=0 else (f e=1 ∨ f e=(-1))

def IsO6C4C {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E) : Prop :=
  BFCover G Ms ∧ ∃ fs : Fin 6 → E → ℤ,
    (∀ i, IntegerComplementOrientation G (Ms i) (fs i)) ∧
    (∀ e, ∑ i, fs i e=0)

def StarTait {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) (c : E → Fin 3) : Prop :=
  ∀ v j, ((Finset.univ.filter fun e => Incident G e v ∧ c e = j).card = 1)

theorem ofFrozenGraph_fixed_iff {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CampaignXXVIII.CubicMultiGraph V E)
    (Ms : Fin 6 → Finset E) (k : ℕ) :
    FixedActiveComplementWitness (ofFrozenGraph G) Ms k ↔
      CampaignXXVIIIPhaseThree.FixedActiveComplementWitness G Ms k := Iff.rfl

theorem ofFrozenGraph_o6_iff {V : Type u} {E : Type v} [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CampaignXXVIII.CubicMultiGraph V E)
    (Ms : Fin 6 → Finset E) :
    IsO6C4C (ofFrozenGraph G) Ms ↔ CampaignXXVIIIPhaseThree.IsO6C4C G Ms := Iff.rfl

theorem petersen_exact_threshold_three :
    Bridgeless standalonePetersen ∧ ActiveComplementWitness standalonePetersen 3 ∧
      ¬ ActiveComplementWitness standalonePetersen 2 :=
  CampaignXXVIII.petersenThreeSharp

theorem flowerFamily_standalone_exactThree (m : ℕ) (hm : 2 ≤ m) :
    let G := ofFrozenGraph (CampaignXXVIIIPhaseTwo.flowerGraph (2*m+1) (by omega))
    Bridgeless G ∧ ¬ ClassOne G ∧ ActiveComplementWitness G 3 ∧
      ¬ ActiveComplementWitness G 2 :=
  CampaignXXVIIIPhaseTwo.flowerFamilyExactlyThree m hm

theorem g52Chain_standalone_native_full (k : ℕ) :
    Fintype.card (CampaignXXVIIIPhaseThree.WChainV k) = 52+8*k ∧
    Fintype.card (CampaignXXVIIIPhaseThree.WChainE k) = 78+12*k ∧
    (let G := ofFrozenGraph (CampaignXXVIIIPhaseThree.g52Chain k)
     Bridgeless G ∧ ¬ PetersenColorable G ∧ ¬ ClassOne G ∧
      ActiveComplementWitness G 3 ∧ ¬ ActiveComplementWitness G 2) :=
  CampaignXXVIIIPhaseThree.g52Chain_native_full k

theorem badFlowerFixedCover_exactSeparation :
    let G := ofFrozenGraph CampaignXXVIIIPhaseTwo.badFlowerGraph
    let Ms := CampaignXXVIIIPhaseTwo.badFlowerCover
    Bridgeless G ∧ BFCover G Ms ∧
      (∃ fs : Fin 6 → Fin 42 → ZMod 5,
        (∀ i, ComplementSupported G (Ms i) (fs i)) ∧
        (Finset.univ.filter (fun i => fs i ≠ 0)).card = 4 ∧
        NowhereZeroFlow G (fun e => ∑ i, fs i e)) ∧
      (¬ ∃ fs : Fin 6 → Fin 42 → ZMod 5,
        (∀ i, ComplementSupported G (Ms i) (fs i)) ∧
        (Finset.univ.filter (fun i => fs i ≠ 0)).card ≤ 3 ∧
        NowhereZeroFlow G (fun e => ∑ i, fs i e)) :=
  CampaignXXVIIIPhaseTwo.badFlowerFixedCover_exactSeparation

theorem badFlower_o6_not_activeThree :
    let G := ofFrozenGraph CampaignXXVIIIPhaseTwo.badFlowerGraph
    let Ms := CampaignXXVIIIPhaseTwo.badFlowerCover
    IsO6C4C G Ms ∧ ¬ FixedActiveComplementWitness G Ms 3 :=
  CampaignXXVIIIPhaseThree.badFlower_o6_not_activeThree

theorem o6Distinct_activeThree_exact :
    let G := ofFrozenGraph CampaignXXVIIIPhaseThree.o6DistinctGraph
    let Ms := CampaignXXVIIIPhaseThree.o6DistinctCover
    FixedActiveComplementWitness G Ms 3 ∧
      ¬ FixedActiveComplementWitness G Ms 2 ∧ ¬ IsO6C4C G Ms :=
  CampaignXXVIIIPhaseThree.o6Distinct_activeThree_exact

theorem activeTwo_not_o6 :
    let G := ofFrozenGraph CampaignXXVIIIPhaseThree.o6ConverseGraph
    let Ms := CampaignXXVIIIPhaseThree.o6ConverseCover
    FixedActiveComplementWitness G Ms 2 ∧ ¬ IsO6C4C G Ms :=
  CampaignXXVIIIPhaseThree.activeTwo_not_o6

section CutExports
open CampaignXXVIIIPhaseTwo CampaignXXVIIIPhaseThree
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Exact two-cut reduction, with the bipartite Tait cap hypothesis retained
and both sides expressed in the standalone current predicate. -/
theorem twoCut_standalone_bipartiteTaitCap_iff (G : CubicMultiGraph V E) (S : Finset V)
    (a b : E) (hab : a ≠ b) (hcut : cutEdges (toFrozenGraph G) S = {a,b})
    (hbridge : Bridgeless G) {k : ℕ}
    (β : TwoCapVertex (Finset.univ\S) → Bool)
    (hβ : ∀e, β ((twoCutCapOfBridge (toFrozenGraph G) (Finset.univ\S) a b hab
      (by rwa [cutEdges_complement]) hbridge).src e) ≠
      β ((twoCutCapOfBridge (toFrozenGraph G) (Finset.univ\S) a b hab
        (by rwa [cutEdges_complement]) hbridge).tgt e))
    (c : TwoCapEdge (toFrozenGraph G) (Finset.univ\S) → Fin 3)
    (hc : StarTait (ofFrozenGraph (twoCutCapOfBridge (toFrozenGraph G) (Finset.univ\S)
      a b hab (by rwa [cutEdges_complement]) hbridge)) c) :
    ActiveComplementWitness G k ↔ ActiveComplementWitness
      (ofFrozenGraph (twoCutCapOfBridge (toFrozenGraph G) S a b hab hcut hbridge)) k := by
  exact CampaignXXVIIIPhaseThree.twoCut_bipartiteTaitCap_iff (toFrozenGraph G) S a b hab hcut hbridge β hβ c hc

/-- Exact three-cut reduction, with the bipartite Tait cap hypothesis retained. -/
theorem threeCut_standalone_bipartiteTaitCap_iff (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges (toFrozenGraph G) S).card=3) {k : ℕ}
    (b : CapVertex (Finset.univ\S) → Bool)
    (hb : ∀ e, b ((threeCutCap (toFrozenGraph G) (Finset.univ\S)
      (by rwa [cutEdges_complement])).src e) ≠
      b ((threeCutCap (toFrozenGraph G) (Finset.univ\S) (by rwa [cutEdges_complement])).tgt e))
    (c : CapEdge (toFrozenGraph G) (Finset.univ\S) → Fin 3)
    (ht : StarTait (ofFrozenGraph (threeCutCap (toFrozenGraph G) (Finset.univ\S)
      (by rwa [cutEdges_complement]))) c) :
    ActiveComplementWitness G k ↔
      ActiveComplementWitness (ofFrozenGraph (threeCutCap (toFrozenGraph G) S hc)) k := by
  exact CampaignXXVIIIPhaseThree.threeCut_bipartiteTaitCap_iff (toFrozenGraph G) S hc b hb c ht

end CutExports

section PortCodes
open CampaignXXVIIIPhaseThree

theorem normalizedPortCodes_ten_summary :
    (∀ (r : Fin 3) (a b c : ZMod 5), a.val ≤ b.val → b.val ≤ c.val → a+b+c=1 →
      (r=1 → a=0) → (r=2 → a=0 ∧ b=0) →
      (r=0 → ¬ (a=0 ∧ b=0 ∧ c=1)) →
      ∃ i : Fin 10, normalizedPortCodes i=(r,![a,b,c])) ∧
    (∀ i, CurrentStarTemplate (portTemplateMatching i) (portTemplateRows i) ({0,1,2}:Finset (Fin 6))) ∧
    (∀ i : Fin 10,
      (Finset.univ.filter (fun j : Fin 3 =>
        portTemplateMatching i (⟨j.val,by omega⟩ : Fin 6)=0)).card = (normalizedPortCodes i).1.val ∧
      (∀ j : Fin 3, portTemplateRows i ((⟨j.val,by omega⟩ : Fin 6)) 0 = (normalizedPortCodes i).2 j)) :=
  ⟨normalizedPortCodes_complete,portTemplate_valid,portTemplate_code_exact⟩

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]
theorem standalone_single_current_unmatched_port_impossible (G : CubicMultiGraph V E)
    (M : Fin 6 → Finset E) (f : Fin 6 → E → ZMod 5) (I : Finset (Fin 6))
    (hM : BFCover G M) (hf : ∀ i, ComplementSupported G (M i) (f i))
    (hI : ∀ i, i∉I → f i=0) (hn : ∀ e, (∑ i,f i e)≠0)
    (e : E) (j : Fin 6) (hm : ∀ i∈I, e∉M i)
    (hzero : ∀ i, i≠j → f i e=0) : False :=
  CampaignXXVIIIPhaseThree.single_current_unmatched_port_impossible
    (toFrozenGraph G) M f I hM hf hI hn e j hm hzero

theorem normalizedPortCodes_distinct : Function.Injective normalizedPortCodes := by decide

theorem bipartite_port_profile_standalone_realizable (G : CubicMultiGraph V E)
    (b : V → Bool) (hb : ∀ e, b (G.src e) ≠ b (G.tgt e))
    (c : E → Fin 3) (hc : StarTait G c) (i : Fin 10) (e : E) (he : c e=0) :
    ∃ M : Fin 6 → Finset E, ∃ f : Fin 6 → E → ZMod 5,
      BFCover G M ∧ (∀ j, ComplementSupported G (M j) (f j)) ∧
      (∀ j, j∉({0,1,2}:Finset (Fin 6)) → f j=0) ∧
      NowhereZeroFlow G (fun a=>∑ j,f j a) ∧
      (Finset.univ.filter (fun j : Fin 3 => e∈M ⟨j.val,by omega⟩)).card =
        (normalizedPortCodes i).1.val ∧
      (∀ j : Fin 3, f ⟨j.val,by omega⟩ e = (normalizedPortCodes i).2 j) :=
  CampaignXXVIIIPhaseThree.bipartite_port_profile_realizable (toFrozenGraph G) b hb c hc i e he

end PortCodes
end NextRiemannChallenge.ThreeComplementCurrent

namespace NextRiemannChallenge.ThreeComplementCurrent
open scoped BigOperators
universe u₁ v₁ u₂ v₂
variable {V : Type u₁} {E : Type v₁} {W : Type u₂} {F : Type v₂}
  [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

/-- A labelled isomorphism of multigraphs, permitting an independent
    orientation reversal on every edge. Parallel edges remain distinct. -/
structure UnorientedIso (G : CubicMultiGraph V E) (H : CubicMultiGraph W F) where
  vertexEquiv : V ≃ W
  edgeEquiv : E ≃ F
  rev : E → Bool
  src_eq : ∀ e, H.src (edgeEquiv e) = vertexEquiv (if rev e then G.tgt e else G.src e)
  tgt_eq : ∀ e, H.tgt (edgeEquiv e) = vertexEquiv (if rev e then G.src e else G.tgt e)

variable {G : CubicMultiGraph V E} {H : CubicMultiGraph W F}

/-- The inverse has the same reversal flag on each corresponding edge. -/
def UnorientedIso.symm (I : UnorientedIso G H) : UnorientedIso H G where
  vertexEquiv := I.vertexEquiv.symm
  edgeEquiv := I.edgeEquiv.symm
  rev e := I.rev (I.edgeEquiv.symm e)
  src_eq e := by
    have hs := I.src_eq (I.edgeEquiv.symm e)
    have ht := I.tgt_eq (I.edgeEquiv.symm e)
    simp only [Equiv.apply_symm_apply] at hs ht
    apply I.vertexEquiv.injective
    cases h : I.rev (I.edgeEquiv.symm e) <;> simp [h] at hs ht ⊢
    · exact hs.symm
    · exact ht.symm
  tgt_eq e := by
    have hs := I.src_eq (I.edgeEquiv.symm e)
    have ht := I.tgt_eq (I.edgeEquiv.symm e)
    simp only [Equiv.apply_symm_apply] at hs ht
    apply I.vertexEquiv.injective
    cases h : I.rev (I.edgeEquiv.symm e) <;> simp [h] at hs ht ⊢
    · exact ht.symm
    · exact hs.symm

theorem iso_incident_iff (I : UnorientedIso G H) (e : E) (v : V) :
    Incident H (I.edgeEquiv e) (I.vertexEquiv v) ↔ Incident G e v := by
  unfold Incident
  rw [I.src_eq,I.tgt_eq]
  cases I.rev e <;> simp [or_comm]

def isoMatching (I : UnorientedIso G H) (M : Finset E) : Finset F :=
  M.map I.edgeEquiv.toEmbedding

theorem isoMatching_mem_iff (I : UnorientedIso G H) (M : Finset E) (e : E) :
    I.edgeEquiv e ∈ isoMatching I M ↔ e ∈ M := by
  simp [isoMatching]

theorem isoMatching_symm (I : UnorientedIso G H) (M : Finset E) :
    isoMatching I.symm (isoMatching I M) = M := by
  ext e
  have h := (isoMatching_mem_iff I.symm (isoMatching I M) (I.edgeEquiv e)).trans
    (isoMatching_mem_iff I M e)
  simpa [UnorientedIso.symm] using h

theorem isoMatching_filter (I : UnorientedIso G H) (M : Finset E) (v : V) :
    (isoMatching I M).filter (fun f => Incident H f (I.vertexEquiv v)) =
      isoMatching I (M.filter fun e => Incident G e v) := by
  ext f
  obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective f
  simp [isoMatching_mem_iff,iso_incident_iff]

theorem iso_isPerfectMatching_iff (I : UnorientedIso G H) (M : Finset E) :
    IsPerfectMatching H (isoMatching I M) ↔ IsPerfectMatching G M := by
  constructor
  · intro h v
    have hh := h (I.vertexEquiv v)
    rw [isoMatching_filter] at hh
    simpa [isoMatching] using hh
  · intro h w
    obtain ⟨v,rfl⟩ := I.vertexEquiv.surjective w
    rw [isoMatching_filter]
    simpa [isoMatching] using h v

section
variable [DecidableEq E] [DecidableEq F]

theorem iso_bfCover_iff (I : UnorientedIso G H) (Ms : Fin 6 → Finset E) :
    BFCover H (fun i => isoMatching I (Ms i)) ↔ BFCover G Ms := by
  constructor
  · rintro ⟨hp,hc⟩
    refine ⟨fun i => (iso_isPerfectMatching_iff I (Ms i)).mp (hp i),fun e => ?_⟩
    simpa [isoMatching_mem_iff] using hc (I.edgeEquiv e)
  · rintro ⟨hp,hc⟩
    refine ⟨fun i => (iso_isPerfectMatching_iff I (Ms i)).mpr (hp i),fun f => ?_⟩
    obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective f
    simpa [isoMatching_mem_iff] using hc e

end

/-- Edge currents acquire a minus sign exactly on reversal of orientation. -/
def isoCurrent (I : UnorientedIso G H) (f : E → ZMod 5) : F → ZMod 5 :=
  fun e => if I.rev (I.edgeEquiv.symm e) then -f (I.edgeEquiv.symm e) else f (I.edgeEquiv.symm e)

theorem isoCurrent_apply (I : UnorientedIso G H) (f : E → ZMod 5) (e : E) :
    isoCurrent I f (I.edgeEquiv e) = (if I.rev e then -f e else f e) := by
  simp [isoCurrent]

theorem isoCurrent_symm (I : UnorientedIso G H) (f : E → ZMod 5) :
    isoCurrent I.symm (isoCurrent I f) = f := by
  funext e
  cases h : I.rev e <;> simp [isoCurrent,UnorientedIso.symm,h]

theorem isoCurrent_zero_iff (I : UnorientedIso G H) (f : E → ZMod 5) (e : E) :
    isoCurrent I f (I.edgeEquiv e) = 0 ↔ f e = 0 := by
  cases h : I.rev e <;> simp [isoCurrent_apply,h]

theorem isoCurrent_eq_zero_iff (I : UnorientedIso G H) (f : E → ZMod 5) :
    isoCurrent I f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext e
    exact (isoCurrent_zero_iff I f e).mp (congrFun h (I.edgeEquiv e))
  · intro h
    funext x
    obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective x
    exact (isoCurrent_zero_iff I f e).mpr (congrFun h e)

theorem isoCurrent_sum (I : UnorientedIso G H) (fs : Fin 6 → E → ZMod 5) :
    (fun x => ∑ i, isoCurrent I (fs i) x) = isoCurrent I (fun e => ∑ i, fs i e) := by
  funext x
  obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective x
  cases h : I.rev e <;> simp [isoCurrent_apply,h,Finset.sum_neg_distrib]

theorem iso_divergence_eq (I : UnorientedIso G H) (f : E → ZMod 5) (v : V) :
    (∑ x : F, ((if H.src x = I.vertexEquiv v then isoCurrent I f x else 0) -
      (if H.tgt x = I.vertexEquiv v then isoCurrent I f x else 0))) =
    ∑ e : E, ((if G.src e = v then f e else 0) -
      (if G.tgt e = v then f e else 0)) := by
  symm
  apply Fintype.sum_equiv I.edgeEquiv
  intro e
  rw [I.src_eq,I.tgt_eq,isoCurrent_apply]
  cases I.rev e
  · simp
  · simp only [↓reduceIte, Equiv.apply_eq_iff_eq]
    split_ifs <;> ring

theorem iso_flow_iff (I : UnorientedIso G H) (f : E → ZMod 5) :
    Flow H (isoCurrent I f) ↔ Flow G f := by
  constructor
  · intro h v
    have hh := h (I.vertexEquiv v)
    rwa [iso_divergence_eq] at hh
  · intro h w
    obtain ⟨v,rfl⟩ := I.vertexEquiv.surjective w
    change (∑ x : F, ((if H.src x = I.vertexEquiv v then isoCurrent I f x else 0) -
      (if H.tgt x = I.vertexEquiv v then isoCurrent I f x else 0))) = 0
    rw [iso_divergence_eq]
    exact h v

theorem iso_nowhereZeroFlow_iff (I : UnorientedIso G H) (f : E → ZMod 5) :
    NowhereZeroFlow H (isoCurrent I f) ↔ NowhereZeroFlow G f := by
  constructor
  · rintro ⟨hf,hn⟩
    exact ⟨(iso_flow_iff I f).mp hf,fun e hz => hn (I.edgeEquiv e)
      ((isoCurrent_zero_iff I f e).mpr hz)⟩
  · rintro ⟨hf,hn⟩
    refine ⟨(iso_flow_iff I f).mpr hf,fun x => ?_⟩
    obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective x
    exact fun hz => hn e ((isoCurrent_zero_iff I f e).mp hz)

theorem iso_complementSupported_iff (I : UnorientedIso G H) (M : Finset E) (f : E → ZMod 5) :
    ComplementSupported H (isoMatching I M) (isoCurrent I f) ↔ ComplementSupported G M f := by
  constructor
  · rintro ⟨hf,hm⟩
    exact ⟨(iso_flow_iff I f).mp hf,fun e he =>
      (isoCurrent_zero_iff I f e).mp (hm _ ((isoMatching_mem_iff I M e).mpr he))⟩
  · rintro ⟨hf,hm⟩
    refine ⟨(iso_flow_iff I f).mpr hf,fun x hx => ?_⟩
    obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective x
    exact (isoCurrent_zero_iff I f e).mpr (hm e ((isoMatching_mem_iff I M e).mp hx))

section
variable [DecidableEq E] [DecidableEq F]

theorem iso_activeComplementWitness_forward (I : UnorientedIso G H) (k : ℕ)
    (h : ActiveComplementWitness G k) : ActiveComplementWitness H k := by
  classical
  obtain ⟨Ms,fs,hc,hf,hk,hz⟩ := h
  refine ⟨fun i => isoMatching I (Ms i),fun i => isoCurrent I (fs i),
    (iso_bfCover_iff I Ms).mpr hc,
    fun i => (iso_complementSupported_iff I (Ms i) (fs i)).mpr (hf i),?_,?_⟩
  · have heq : (Finset.univ.filter (fun i => isoCurrent I (fs i) ≠ 0)) =
        Finset.univ.filter (fun i => fs i ≠ 0) := by ext i; simp [isoCurrent_eq_zero_iff]
    rw [heq]
    exact hk
  · rw [isoCurrent_sum]
    exact (iso_nowhereZeroFlow_iff I _).mpr hz

theorem iso_activeComplementWitness_iff (I : UnorientedIso G H) (k : ℕ) :
    ActiveComplementWitness G k ↔ ActiveComplementWitness H k :=
  ⟨iso_activeComplementWitness_forward I k,iso_activeComplementWitness_forward I.symm k⟩

end

theorem iso_exists_nowhereZeroFlow_iff (I : UnorientedIso G H) :
    (∃ f, NowhereZeroFlow H f) ↔ ∃ f, NowhereZeroFlow G f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨isoCurrent I.symm f,(iso_nowhereZeroFlow_iff I.symm f).mpr hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨isoCurrent I f,(iso_nowhereZeroFlow_iff I f).mpr hf⟩

section
variable [DecidableEq E] [DecidableEq F]

theorem iso_exists_bfCover_iff (I : UnorientedIso G H) :
    (∃ Ms, BFCover H Ms) ↔ ∃ Ms, BFCover G Ms := by
  constructor
  · rintro ⟨Ms,hMs⟩
    exact ⟨fun i => isoMatching I.symm (Ms i),(iso_bfCover_iff I.symm Ms).mpr hMs⟩
  · rintro ⟨Ms,hMs⟩
    exact ⟨fun i => isoMatching I (Ms i),(iso_bfCover_iff I Ms).mpr hMs⟩

end

theorem iso_classOne_forward (I : UnorientedIso G H) (h : ClassOne G) : ClassOne H := by
  obtain ⟨A,B,hA,hB,hAB⟩ := h
  refine ⟨isoMatching I A,isoMatching I B,(iso_isPerfectMatching_iff I A).mpr hA,
    (iso_isPerfectMatching_iff I B).mpr hB,Finset.disjoint_left.mpr ?_⟩
  intro f hfA hfB
  obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective f
  exact Finset.disjoint_left.mp hAB ((isoMatching_mem_iff I A e).mp hfA)
    ((isoMatching_mem_iff I B e).mp hfB)

theorem iso_classOne_iff (I : UnorientedIso G H) : ClassOne H ↔ ClassOne G :=
  ⟨iso_classOne_forward I.symm,iso_classOne_forward I⟩

/-- One step in the undirected graph after deleting the specified edge. -/
abbrev IsoDeletedStep (G : CubicMultiGraph V E) (del : E) (v w : V) : Prop :=
  ∃ f, f ≠ del ∧ ((G.src f = v ∧ G.tgt f = w) ∨ (G.tgt f = v ∧ G.src f = w))

theorem isoDeletedStep_symm (del : E) {v w : V}
    (h : IsoDeletedStep G del v w) : IsoDeletedStep G del w v := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,h.elim (fun hh => Or.inr ⟨hh.2,hh.1⟩) (fun hh => Or.inl ⟨hh.2,hh.1⟩)⟩

theorem isoDeletedPath_symm (del : E) {v w : V}
    (h : Relation.ReflTransGen (IsoDeletedStep G del) v w) :
    Relation.ReflTransGen (IsoDeletedStep G del) w v := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single (isoDeletedStep_symm del hab)).trans ih

theorem iso_deletedStep_forward (I : UnorientedIso G H) (del : E) {v w : V}
    (h : IsoDeletedStep G del v w) :
    IsoDeletedStep H (I.edgeEquiv del) (I.vertexEquiv v) (I.vertexEquiv w) := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨I.edgeEquiv f,fun hz => hf (I.edgeEquiv.injective hz),?_⟩
  rw [I.src_eq,I.tgt_eq]
  cases hb : I.rev f <;> simpa [hb,or_comm] using h

theorem iso_deletedPath_forward (I : UnorientedIso G H) (del : E) {v w : V}
    (h : Relation.ReflTransGen (IsoDeletedStep G del) v w) :
    Relation.ReflTransGen (IsoDeletedStep H (I.edgeEquiv del)) (I.vertexEquiv v) (I.vertexEquiv w) :=
  Relation.ReflTransGen.lift (r := IsoDeletedStep G del)
    (p := IsoDeletedStep H (I.edgeEquiv del)) I.vertexEquiv
    (fun _ _ h => iso_deletedStep_forward I del h) v w h

theorem iso_bridgeless_forward (I : UnorientedIso G H) (h : Bridgeless G) : Bridgeless H := by
  intro x
  obtain ⟨e,rfl⟩ := I.edgeEquiv.surjective x
  have hh := iso_deletedPath_forward I e (h e)
  rw [I.src_eq,I.tgt_eq]
  cases hb : I.rev e
  · simpa [hb] using hh
  · simpa [hb] using isoDeletedPath_symm (I.edgeEquiv e) hh

theorem iso_bridgeless_iff (I : UnorientedIso G H) : Bridgeless H ↔ Bridgeless G :=
  ⟨iso_bridgeless_forward I.symm,iso_bridgeless_forward I⟩

end NextRiemannChallenge.ThreeComplementCurrent

namespace NextRiemannChallenge.ThreeComplementCurrent
open scoped BigOperators
universe u v u' v'

theorem slotFiberCounts_align {A B:Type*} [Fintype A] [DecidableEq B]
    (p q:A→B) (h:∀ b,(Finset.univ.filter fun a=>p a=b).card=
      (Finset.univ.filter fun a=>q a=b).card) :
    ∃ π:Equiv.Perm A,∀ a,q (π a)=p a := by
  classical
  have hc (b:B) : Fintype.card {a:A // p a=b}=Fintype.card {a:A // q a=b} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h b
  let e (b:B) : {a:A // p a=b} ≃ {a:A // q a=b} := Fintype.equivOfCardEq (hc b)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem slotFilter_card_perm {A:Type*} [Fintype A] [DecidableEq A]
    (π:Equiv.Perm A) (p:A→Prop) [DecidablePred p] :
    (Finset.univ.filter fun i=>p (π i)).card=(Finset.univ.filter p).card := by
  rw [Finset.card_filter,Finset.card_filter]
  exact Equiv.sum_comp π (fun i=>if p i then (1:ℕ) else 0)

def initialSlots (k:ℕ) : Finset (Fin 6) := Finset.univ.filter (fun i=>i.val<k)

theorem initialSlots_card (k:ℕ) : (initialSlots k).card=min k 6 := by
  by_cases h:k≤6
  · have hk:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have hU : initialSlots k=Finset.univ := by
      ext i
      simp only [initialSlots,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      omega
    rw [hU,Finset.card_univ]
    simp [Nat.min_eq_right (by omega : 6≤k)]

/-- Normalize the actually nonzero rows, not an a priori declared support.
The six row labels may be independently permuted in disconnected components. -/
theorem normalizeActiveSlots {E:Type v} [Fintype E] (fs:Fin 6→E→ZMod 5) {k:ℕ}
    (hk:(Finset.univ.filter fun i=>fs i≠0).card≤k) :
    ∃ π:Equiv.Perm (Fin 6), ∀ i∉initialSlots k, fs (π i)=0 := by
  classical
  let r := (Finset.univ.filter fun i=>fs i≠0).card
  have hr:r≤6 := by simpa [r] using (Finset.card_le_univ (Finset.univ.filter fun i=>fs i≠0))
  let p (i:Fin 6) := decide (i.val<r)
  let q (i:Fin 6) := decide (fs i≠0)
  have htrue : (Finset.univ.filter fun i=>p i=true).card=r := by
    simpa [p,initialSlots,Nat.min_eq_left hr] using initialSlots_card r
  have hqtrue : (Finset.univ.filter fun i=>q i=true).card=r := by simp [q,r]
  have hcount (b:Bool) : (Finset.univ.filter fun i=>p i=b).card=
      (Finset.univ.filter fun i=>q i=b).card := by
    cases b
    · have hp := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i=>p i=true)
      have hq := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i=>q i=true)
      rw [htrue] at hp
      rw [hqtrue] at hq
      simp only [Finset.card_univ,Fintype.card_fin,Bool.not_eq_true] at hp hq
      omega
    · exact htrue.trans hqtrue.symm
  obtain ⟨π,hπ⟩ := slotFiberCounts_align p q hcount
  refine ⟨π,fun i hi=>?_⟩
  have hi' : ¬ i.val<k := by simpa [initialSlots] using hi
  have hir : ¬ i.val<r := fun h=>hi' (lt_of_lt_of_le h hk)
  have hfalse : p i=false := by simp [p,hir]
  have hqfalse : q (π i)=false := (hπ i).trans hfalse
  simpa [q] using hqfalse

variable {V:Type u} {E:Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

theorem activeComplementWitness_iff_initialSlots (G:CubicMultiGraph V E) (k:ℕ) :
    ActiveComplementWitness G k ↔
      ∃ (Ms:Fin 6→Finset E) (fs:Fin 6→E→ZMod 5),
        BFCover G Ms ∧ (∀ i,ComplementSupported G (Ms i) (fs i)) ∧
        (∀ i∉initialSlots k,fs i=0) ∧ NowhereZeroFlow G (fun e=>∑ i,fs i e) := by
  constructor
  · rintro ⟨M,f,hM,hf,hk,hn⟩
    obtain ⟨π,hπ⟩ := normalizeActiveSlots f hk
    refine ⟨M∘π,f∘π,⟨fun i=>hM.1 (π i),?_⟩,fun i=>hf (π i),hπ,?_⟩
    · intro e
      change (Finset.univ.filter fun i=>e∈M (π i)).card=2
      rw [slotFilter_card_perm π (fun i=>e∈M i)]
      exact hM.2 e
    · have he : (fun e=>∑ i,(f∘π) i e)=(fun e=>∑ i,f i e) := by
        funext e
        exact Equiv.sum_comp π (fun i=>f i e)
      rw [he]
      exact hn
  · rintro ⟨M,f,hM,hf,hk,hn⟩
    refine ⟨M,f,hM,hf,?_,hn⟩
    have hsub : (Finset.univ.filter fun i=>f i≠0)⊆initialSlots k := by
      intro i hi
      by_contra hnot
      exact (Finset.mem_filter.mp hi).2 (hk i hnot)
    exact (Finset.card_le_card hsub).trans ((initialSlots_card k).trans_le (min_le_left _ _))

end NextRiemannChallenge.ThreeComplementCurrent

namespace NextRiemannChallenge.ThreeComplementCurrent
open scoped BigOperators
universe u v u' v'
variable {V:Type u} {E:Type v} {W:Type u'} {F:Type v'}
variable [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]

/-- The native disjoint union retains all parallel-edge occurrence labels via
the disjoint sum of the two edge carriers. -/
def disjointUnion (G:CubicMultiGraph V E) (H:CubicMultiGraph W F) :
    CubicMultiGraph (V⊕W) (E⊕F) where
  src := Sum.elim (Sum.inl∘G.src) (Sum.inr∘H.src)
  tgt := Sum.elim (Sum.inl∘G.tgt) (Sum.inr∘H.tgt)
  loopless e := by
    cases e with
    | inl e => exact fun h=>G.loopless e (Sum.inl.inj h)
    | inr e => exact fun h=>H.loopless e (Sum.inr.inj h)
  degree x := by
    cases x with
    | inl x =>
      rw [Finset.card_filter,Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Sum.inl.injEq,reduceCtorEq,
        or_self,ite_false,Finset.sum_const_zero,add_zero]
      rw [←Finset.card_filter]
      exact G.degree x
    | inr x =>
      rw [Finset.card_filter,Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Sum.inr.injEq,reduceCtorEq,
        or_self,ite_false,Finset.sum_const_zero,zero_add]
      rw [←Finset.card_filter]
      exact H.degree x

def unionMatching (M:Finset E) (N:Finset F) : Finset (E⊕F) :=
  @Finset.filter _ (Sum.elim (·∈M) (·∈N))
    (fun e=>by cases e <;> dsimp <;> infer_instance) Finset.univ

def unionCurrent (f:E→ZMod 5) (g:F→ZMod 5) : E⊕F→ZMod 5 := Sum.elim f g

theorem unionMatching_inl (M:Finset E) (N:Finset F) (e:E) :
    Sum.inl e ∈ unionMatching M N ↔ e∈M := by simp [unionMatching]

theorem unionMatching_inr (M:Finset E) (N:Finset F) (e:F) :
    Sum.inr e ∈ unionMatching M N ↔ e∈N := by simp [unionMatching]

theorem card_filter_indicator {A:Type*} [Fintype A] [DecidableEq A]
    (M:Finset A) (p:A→Prop) [DecidablePred p] :
    (M.filter p).card = ∑ e, if e∈M ∧ p e then (1:ℕ) else 0 := by
  rw [Finset.card_filter]
  symm
  rw [←Finset.sum_filter]
  have h : (Finset.univ.filter fun e=>e∈M∧p e)=M.filter p := by ext; simp
  rw [h]
  simp

theorem unionMatching_perfect_iff (G:CubicMultiGraph V E) (H:CubicMultiGraph W F)
    (M:Finset E) (N:Finset F) :
    IsPerfectMatching (disjointUnion G H) (unionMatching M N) ↔
      IsPerfectMatching G M ∧ IsPerfectMatching H N := by
  have hl (x:V) : ((unionMatching M N).filter (fun e=>Incident (disjointUnion G H) e (Sum.inl x))).card =
      (M.filter (fun e=>Incident G e x)).card := by
    rw [card_filter_indicator,card_filter_indicator,Fintype.sum_sum_type]
    simp [Incident,disjointUnion,unionMatching_inl,unionMatching_inr]
  have hr (x:W) : ((unionMatching M N).filter (fun e=>Incident (disjointUnion G H) e (Sum.inr x))).card =
      (N.filter (fun e=>Incident H e x)).card := by
    rw [card_filter_indicator,card_filter_indicator,Fintype.sum_sum_type]
    simp [Incident,disjointUnion,unionMatching_inl,unionMatching_inr]
  constructor
  · intro h
    exact ⟨fun x=>(hl x).symm.trans (h (Sum.inl x)),
      fun x=>(hr x).symm.trans (h (Sum.inr x))⟩
  · rintro ⟨hG,hH⟩ x
    cases x with
    | inl x => exact (hl x).trans (hG x)
    | inr x => exact (hr x).trans (hH x)

theorem unionMatching_cover_iff (G:CubicMultiGraph V E) (H:CubicMultiGraph W F)
    (M:Fin 6→Finset E) (N:Fin 6→Finset F) :
    BFCover (disjointUnion G H) (fun i=>unionMatching (M i) (N i)) ↔
      BFCover G M ∧ BFCover H N := by
  constructor
  · intro h
    refine ⟨⟨fun i=>((unionMatching_perfect_iff G H (M i) (N i)).mp (h.1 i)).1,?_⟩,
      ⟨fun i=>((unionMatching_perfect_iff G H (M i) (N i)).mp (h.1 i)).2,?_⟩⟩
    · intro e
      simpa only [unionMatching_inl] using h.2 (Sum.inl e)
    · intro e
      simpa only [unionMatching_inr] using h.2 (Sum.inr e)
  · rintro ⟨hG,hH⟩
    refine ⟨fun i=>(unionMatching_perfect_iff G H (M i) (N i)).mpr ⟨hG.1 i,hH.1 i⟩,?_⟩
    intro e
    cases e with
    | inl e => simpa only [unionMatching_inl] using hG.2 e
    | inr e => simpa only [unionMatching_inr] using hH.2 e

omit [DecidableEq E] [DecidableEq F] in
theorem unionCurrent_flow_iff (G:CubicMultiGraph V E) (H:CubicMultiGraph W F)
    (f:E→ZMod 5) (g:F→ZMod 5) :
    Flow (disjointUnion G H) (unionCurrent f g) ↔ Flow G f ∧ Flow H g := by
  constructor
  · intro h
    constructor
    · intro v
      have hv := h (Sum.inl v)
      rw [Fintype.sum_sum_type] at hv
      simpa [disjointUnion,unionCurrent] using hv
    · intro v
      have hv := h (Sum.inr v)
      rw [Fintype.sum_sum_type] at hv
      simpa [disjointUnion,unionCurrent] using hv
  · rintro ⟨hG,hH⟩ v
    rw [Fintype.sum_sum_type]
    cases v with
    | inl v => simpa [disjointUnion,unionCurrent] using hG v
    | inr v => simpa [disjointUnion,unionCurrent] using hH v

theorem unionCurrent_complement_iff (G:CubicMultiGraph V E) (H:CubicMultiGraph W F)
    (M:Finset E) (N:Finset F) (f:E→ZMod 5) (g:F→ZMod 5) :
    ComplementSupported (disjointUnion G H) (unionMatching M N) (unionCurrent f g) ↔
      ComplementSupported G M f ∧ ComplementSupported H N g := by
  constructor
  · intro h
    have ⟨hG,hH⟩ := (unionCurrent_flow_iff G H f g).mp h.1
    exact ⟨⟨hG,fun e he=>h.2 (Sum.inl e) ((unionMatching_inl M N e).mpr he)⟩,
      ⟨hH,fun e he=>h.2 (Sum.inr e) ((unionMatching_inr M N e).mpr he)⟩⟩
  · rintro ⟨hG,hH⟩
    refine ⟨(unionCurrent_flow_iff G H f g).mpr ⟨hG.1,hH.1⟩,?_⟩
    intro e he
    cases e with
    | inl e => exact hG.2 e ((unionMatching_inl M N e).mp he)
    | inr e => exact hH.2 e ((unionMatching_inr M N e).mp he)

omit [DecidableEq E] [DecidableEq F] in
theorem unionCurrent_nowhereZero_iff (G:CubicMultiGraph V E) (H:CubicMultiGraph W F)
    (f:E→ZMod 5) (g:F→ZMod 5) :
    NowhereZeroFlow (disjointUnion G H) (unionCurrent f g) ↔ NowhereZeroFlow G f ∧ NowhereZeroFlow H g := by
  constructor
  · intro h
    have ⟨hG,hH⟩ := (unionCurrent_flow_iff G H f g).mp h.1
    exact ⟨⟨hG,fun e=>h.2 (Sum.inl e)⟩,⟨hH,fun e=>h.2 (Sum.inr e)⟩⟩
  · rintro ⟨hG,hH⟩
    refine ⟨(unionCurrent_flow_iff G H f g).mpr ⟨hG.1,hH.1⟩,?_⟩
    intro e
    cases e with
    | inl e => exact hG.2 e
    | inr e => exact hH.2 e

theorem disjointUnion_activeComplementWitness_iff (G:CubicMultiGraph V E) (H:CubicMultiGraph W F)
    (k:ℕ) :
    ActiveComplementWitness (disjointUnion G H) k ↔
      ActiveComplementWitness G k ∧ ActiveComplementWitness H k := by
  constructor
  · intro h
    obtain ⟨M,f,hM,hf,hk,hn⟩ := (activeComplementWitness_iff_initialSlots _ k).mp h
    let L (i:Fin 6) := Finset.univ.filter fun e:E=>Sum.inl e∈M i
    let R (i:Fin 6) := Finset.univ.filter fun e:F=>Sum.inr e∈M i
    let fl (i:Fin 6) (e:E) := f i (Sum.inl e)
    let fr (i:Fin 6) (e:F) := f i (Sum.inr e)
    have hM_eq (i:Fin 6) : unionMatching (L i) (R i)=M i := by
      ext e; cases e <;> simp [L,R,unionMatching_inl,unionMatching_inr]
    have hf_eq (i:Fin 6) : unionCurrent (fl i) (fr i)=f i := by
      funext e; cases e <;> rfl
    have hM' : BFCover (disjointUnion G H) (fun i=>unionMatching (L i) (R i)) := by
      simpa only [hM_eq] using hM
    have hcover := (unionMatching_cover_iff G H L R).mp hM'
    have hs (i:Fin 6) : ComplementSupported G (L i) (fl i) ∧ ComplementSupported H (R i) (fr i) := by
      apply (unionCurrent_complement_iff G H (L i) (R i) (fl i) (fr i)).mp
      rw [hM_eq,hf_eq]
      exact hf i
    have hsum : unionCurrent (fun e=>∑i,fl i e) (fun e=>∑i,fr i e)=(fun e=>∑i,f i e) := by
      funext e; cases e <;> rfl
    have hz : NowhereZeroFlow G (fun e=>∑i,fl i e) ∧ NowhereZeroFlow H (fun e=>∑i,fr i e) := by
      apply (unionCurrent_nowhereZero_iff G H _ _).mp
      rwa [hsum]
    refine ⟨(activeComplementWitness_iff_initialSlots G k).mpr
      ⟨L,fl,hcover.1,fun i=>(hs i).1,?_,hz.1⟩,
      (activeComplementWitness_iff_initialSlots H k).mpr
      ⟨R,fr,hcover.2,fun i=>(hs i).2,?_,hz.2⟩⟩
    · intro i hi; funext e; simp [fl,hk i hi]
    · intro i hi; funext e; simp [fr,hk i hi]
  · rintro ⟨hG,hH⟩
    obtain ⟨M,f,hM,hf,hkf,hnf⟩ := (activeComplementWitness_iff_initialSlots G k).mp hG
    obtain ⟨N,g,hN,hg,hkg,hng⟩ := (activeComplementWitness_iff_initialSlots H k).mp hH
    apply (activeComplementWitness_iff_initialSlots _ k).mpr
    refine ⟨fun i=>unionMatching (M i) (N i),fun i=>unionCurrent (f i) (g i),
      (unionMatching_cover_iff G H M N).mpr ⟨hM,hN⟩,
      fun i=>(unionCurrent_complement_iff G H _ _ _ _).mpr ⟨hf i,hg i⟩,?_,?_⟩
    · intro i hi
      funext e; cases e <;> simp [unionCurrent,hkf i hi,hkg i hi]
    · have hsum : (fun e=>∑ i,unionCurrent (f i) (g i) e)=
          unionCurrent (fun e=>∑i,f i e) (fun e=>∑i,g i e) := by
        funext e; cases e <;> rfl
      rw [hsum]
      exact (unionCurrent_nowhereZero_iff G H _ _).mpr ⟨hnf,hng⟩

end NextRiemannChallenge.ThreeComplementCurrent

namespace NextRiemannChallenge.ThreeComplementCurrent
universe u v u' v'

def sumLocalRel {A B:Type*} (r:A→A→Prop) (s:B→B→Prop) : A⊕B→A⊕B→Prop
  | .inl a,.inl b => r a b
  | .inr a,.inr b => s a b
  | _,_ => False

theorem sumLocalPath_inl_iff {A B:Type*} (r:A→A→Prop) (s:B→B→Prop)
    (a b:A) :
    Relation.ReflTransGen (sumLocalRel r s) (Sum.inl a) (Sum.inl b) ↔
      Relation.ReflTransGen r a b := by
  constructor
  · intro h
    have aux {z:A⊕B} (hp:Relation.ReflTransGen (sumLocalRel r s) (Sum.inl a) z) :
        ∃ b:A, z=Sum.inl b ∧ Relation.ReflTransGen r a b := by
      induction hp with
      | refl => exact ⟨a,rfl,.refl⟩
      | @tail b c _ he ih =>
        obtain ⟨x,rfl,hx⟩ := ih
        cases c with
        | inl y => exact ⟨y,rfl,hx.tail he⟩
        | inr y => exact False.elim he
    obtain ⟨x,hx,hh⟩ := aux h
    exact (Sum.inl.inj hx).symm ▸ hh
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail he

theorem sumLocalPath_inr_iff {A B:Type*} (r:A→A→Prop) (s:B→B→Prop)
    (a b:B) :
    Relation.ReflTransGen (sumLocalRel r s) (Sum.inr a) (Sum.inr b) ↔
      Relation.ReflTransGen s a b := by
  constructor
  · intro h
    have aux {z:A⊕B} (hp:Relation.ReflTransGen (sumLocalRel r s) (Sum.inr a) z) :
        ∃ b:B, z=Sum.inr b ∧ Relation.ReflTransGen s a b := by
      induction hp with
      | refl => exact ⟨a,rfl,.refl⟩
      | @tail b c _ he ih =>
        obtain ⟨x,rfl,hx⟩ := ih
        cases c with
        | inl y => exact False.elim he
        | inr y => exact ⟨y,rfl,hx.tail he⟩
    obtain ⟨x,hx,hh⟩ := aux h
    exact (Sum.inr.inj hx).symm ▸ hh
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail he

variable {V:Type u} {E:Type v} {W:Type u'} {F:Type v'}
variable [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

def graphAvoidStep (G:CubicMultiGraph V E) (d:Option E) (v w:V) : Prop :=
  ∃ e:E, some e≠d ∧ ((G.src e=v∧G.tgt e=w)∨(G.tgt e=v∧G.src e=w))

theorem graphAvoid_union_left (G:CubicMultiGraph V E) (H:CubicMultiGraph W F) (e:E) :
    graphAvoidStep (disjointUnion G H) (some (Sum.inl e)) =
      sumLocalRel (graphAvoidStep G (some e)) (graphAvoidStep H none) := by
  funext x y
  apply propext
  cases x <;> cases y <;> simp [graphAvoidStep,disjointUnion,sumLocalRel,Sum.exists]

theorem graphAvoid_union_right (G:CubicMultiGraph V E) (H:CubicMultiGraph W F) (e:F) :
    graphAvoidStep (disjointUnion G H) (some (Sum.inr e)) =
      sumLocalRel (graphAvoidStep G none) (graphAvoidStep H (some e)) := by
  funext x y
  apply propext
  cases x <;> cases y <;> simp [graphAvoidStep,disjointUnion,sumLocalRel,Sum.exists]

theorem bridgeless_iff_avoidPath (G:CubicMultiGraph V E) :
    Bridgeless G ↔ ∀ e, Relation.ReflTransGen (graphAvoidStep G (some e)) (G.src e) (G.tgt e) := by
  have he (e:E) :
      (fun v w=>∃ f:E,f≠e∧((G.src f=v∧G.tgt f=w)∨(G.tgt f=v∧G.src f=w))) =
      graphAvoidStep G (some e) := by
    funext v w; apply propext; simp [graphAvoidStep]
  simp only [Bridgeless,he]

theorem disjointUnion_bridgeless_iff (G:CubicMultiGraph V E) (H:CubicMultiGraph W F) :
    Bridgeless (disjointUnion G H) ↔ Bridgeless G ∧ Bridgeless H := by
  rw [bridgeless_iff_avoidPath,bridgeless_iff_avoidPath,bridgeless_iff_avoidPath]
  constructor
  · intro h
    constructor
    · intro e
      have he := h (Sum.inl e)
      rw [graphAvoid_union_left] at he
      exact (sumLocalPath_inl_iff _ _ _ _).mp he
    · intro e
      have he := h (Sum.inr e)
      rw [graphAvoid_union_right] at he
      exact (sumLocalPath_inr_iff _ _ _ _).mp he
  · rintro ⟨hG,hH⟩ e
    cases e with
    | inl e =>
      rw [graphAvoid_union_left]
      exact (sumLocalPath_inl_iff _ _ _ _).mpr (hG e)
    | inr e =>
      rw [graphAvoid_union_right]
      exact (sumLocalPath_inr_iff _ _ _ _).mpr (hH e)

end NextRiemannChallenge.ThreeComplementCurrent

namespace NextRiemannChallenge.ThreeComplementCurrent
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Undirected adjacency keeps the identity of an edge in the multigraph. -/
def adjacency (G : CubicMultiGraph V E) (x y : V) : Prop :=
  ∃ e : E, (G.src e=x ∧ G.tgt e=y) ∨ (G.tgt e=x ∧ G.src e=y)

def Connected (G : CubicMultiGraph V E) : Prop :=
  Nonempty V ∧ ∀ x y, Relation.ReflTransGen (adjacency G) x y

omit [Fintype V] [DecidableEq E] in
theorem adjacency_symm (G : CubicMultiGraph V E) : ∀ {x y}, adjacency G x y → adjacency G y x := by
  intro x y h
  obtain ⟨e,h|h⟩ := h
  · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩

omit [Fintype V] [DecidableEq E] in
theorem reach_symm (G : CubicMultiGraph V E) {x y : V}
    (h : Relation.ReflTransGen (adjacency G) x y) :
    Relation.ReflTransGen (adjacency G) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (adjacency_symm G h)).trans ih

noncomputable def componentSet (G : CubicMultiGraph V E) (r : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => Relation.ReflTransGen (adjacency G) r w)

omit [DecidableEq E] in
theorem mem_componentSet (G : CubicMultiGraph V E) (r w : V) :
    w ∈ componentSet G r ↔ Relation.ReflTransGen (adjacency G) r w := by
  classical
  simp [componentSet]

omit [DecidableEq E] in
theorem self_mem_componentSet (G : CubicMultiGraph V E) (r : V) :
    r ∈ componentSet G r := (mem_componentSet G r r).2 .refl

omit [DecidableEq E] in
theorem componentSet_eq_of_reach (G : CubicMultiGraph V E) {x y : V}
    (h : Relation.ReflTransGen (adjacency G) x y) :
    componentSet G x = componentSet G y := by
  ext z
  simp only [mem_componentSet]
  exact ⟨fun hz => (reach_symm G h).trans hz,fun hz => h.trans hz⟩

omit [DecidableEq E] in
theorem componentSet_incident (G : CubicMultiGraph V E) {e : E} {w : V}
    (h : Incident G e w) : componentSet G (G.src e) = componentSet G w := by
  rcases h with h|h
  · rw [h]
  · apply componentSet_eq_of_reach
    exact Relation.ReflTransGen.single ⟨e,Or.inl ⟨rfl,h⟩⟩

omit [DecidableEq E] in
theorem componentSet_closed (G : CubicMultiGraph V E) (r : V) (e : E) :
    G.src e ∈ componentSet G r ↔ G.tgt e ∈ componentSet G r := by
  simp only [mem_componentSet]
  have h : adjacency G (G.src e) (G.tgt e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨fun z => z.tail h,fun z => z.tail (adjacency_symm G h)⟩

abbrev ComponentV (S : Finset V) := {w : V // w ∈ S}
abbrev ComponentE (G : CubicMultiGraph V E) (S : Finset V) :=
  {e : E // G.src e ∈ S}

def componentSrc (G : CubicMultiGraph V E) (S : Finset V) (e : ComponentE G S) :
    ComponentV S := ⟨G.src e.val,e.property⟩
def componentTgt (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S) (e : ComponentE G S) :
    ComponentV S := ⟨G.tgt e.val,(hc e.val).1 e.property⟩

def componentEmbedding (G : CubicMultiGraph V E) (S : Finset V) :
    ComponentE G S ↪ E := ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype V] [DecidableEq E] in
theorem incident_src_mem (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S) {e : E} {w : V}
    (hw : w ∈ S) (hi : Incident G e w) : G.src e ∈ S := by
  rcases hi with h|h
  · simpa [h] using hw
  · exact (hc e).2 (by simpa [h] using hw)

omit [Fintype V] [DecidableEq E] in
theorem componentDegree (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S) (w : ComponentV S) :
    (Finset.univ.filter fun e : ComponentE G S =>
      componentSrc G S e=w ∨ componentTgt G S hc e=w).card=3 := by
  have hmap : (Finset.univ.filter fun e : ComponentE G S =>
      componentSrc G S e=w ∨ componentTgt G S hc e=w).map (componentEmbedding G S) =
      Finset.univ.filter fun e : E => Incident G e w.val := by
    ext e
    constructor
    · intro h
      obtain ⟨f,hf,he⟩ := Finset.mem_map.mp h
      have hfe : f.val=e := he
      have hi := (Finset.mem_filter.mp hf).2
      subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.elim (fun h => Or.inl (congrArg Subtype.val h))
        (fun h => Or.inr (congrArg Subtype.val h))⟩
    · intro h
      have hi := (Finset.mem_filter.mp h).2
      let f : ComponentE G S := ⟨e,incident_src_mem G S hc w.property hi⟩
      refine Finset.mem_map.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      exact hi.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
  rw [← Finset.card_map (f:=componentEmbedding G S),hmap]
  exact G.degree w.val

def componentGraph (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S) :
    CubicMultiGraph (ComponentV S) (ComponentE G S) where
  src := componentSrc G S
  tgt := componentTgt G S hc
  loopless := fun e h => G.loopless e.val (congrArg Subtype.val h)
  degree := componentDegree G S hc

omit [Fintype V] [DecidableEq V] in
theorem component_lift_path (S : Finset V) (R : V → V → Prop)
    (hc : ∀ x y, R x y → x ∈ S → y ∈ S)
    {x y : V} (h : Relation.ReflTransGen R x y) (hx : x ∈ S) :
    ∃ hy : y ∈ S, Relation.ReflTransGen (fun a b : ComponentV S => R a.val b.val)
      ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | refl => exact ⟨hx,.refl⟩
  | tail _ h ih =>
    obtain ⟨hy,hh⟩ := ih
    exact ⟨hc _ _ h hy,hh.tail h⟩

omit [Fintype V] [DecidableEq E] in
theorem adjacency_closed (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S)
    (x y : V) (h : adjacency G x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨e,⟨h1,h2⟩|⟨h1,h2⟩⟩ := h
  · rw [← h2]; exact (hc e).1 (by rwa [h1])
  · rw [← h2]; exact (hc e).2 (by rwa [h1])

omit [Fintype V] [DecidableEq E] in
theorem componentGraph_adjacency (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S) {x y : ComponentV S}
    (h : adjacency G x.val y.val) :
    adjacency (componentGraph G S hc) x y := by
  obtain ⟨e,⟨h1,h2⟩|⟨h1,h2⟩⟩ := h
  · exact ⟨⟨e,by rw [h1]; exact x.property⟩,Or.inl ⟨Subtype.ext h1,Subtype.ext h2⟩⟩
  · exact ⟨⟨e,by rw [h2]; exact y.property⟩,Or.inr ⟨Subtype.ext h1,Subtype.ext h2⟩⟩

omit [DecidableEq E] in
theorem componentGraph_connected (G : CubicMultiGraph V E) (r : V) :
    Connected (componentGraph G (componentSet G r) (componentSet_closed G r)) := by
  let S := componentSet G r
  let hc := componentSet_closed G r
  refine ⟨⟨⟨r,self_mem_componentSet G r⟩⟩,?_⟩
  intro x y
  have hxy := (reach_symm G ((mem_componentSet G r x.val).1 x.property)).trans
    ((mem_componentSet G r y.val).1 y.property)
  obtain ⟨hy,hp⟩ := component_lift_path S (adjacency G) (adjacency_closed G S hc)
    hxy x.property
  exact Relation.ReflTransGen.mono (fun _ _ h => componentGraph_adjacency G S hc h) _ _ hp

omit [Fintype V] [DecidableEq E] in
theorem componentGraph_bridgeless (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S) (hb : Bridgeless G) :
    Bridgeless (componentGraph G S hc) := by
  intro e
  let R : V → V → Prop := fun x y => ∃ f : E, f≠e.val ∧
    ((G.src f=x ∧ G.tgt f=y) ∨ (G.tgt f=x ∧ G.src f=y))
  have hclosed : ∀ x y, R x y → x∈S → y∈S := by
    intro x y h hx
    obtain ⟨f,_,hf⟩ := h
    exact adjacency_closed G S hc x y ⟨f,hf⟩ hx
  obtain ⟨hy,hp⟩ := component_lift_path S R hclosed (hb e.val) e.property
  refine Relation.ReflTransGen.mono ?_ _ _ hp
  intro x y h
  obtain ⟨f,hne,⟨h1,h2⟩|⟨h1,h2⟩⟩ := h
  · refine ⟨⟨f,by rw [h1]; exact x.property⟩,?_,Or.inl ⟨Subtype.ext h1,Subtype.ext h2⟩⟩
    exact fun hh => hne (congrArg Subtype.val hh)
  · refine ⟨⟨f,by rw [h2]; exact y.property⟩,?_,Or.inr ⟨Subtype.ext h1,Subtype.ext h2⟩⟩
    exact fun hh => hne (congrArg Subtype.val hh)


def extendComponentMatching (G : CubicMultiGraph V E) (S : Finset V)
    (M : Finset (ComponentE G S)) : Finset E :=
  M.map (componentEmbedding G S)

def extendComponentFlow (G : CubicMultiGraph V E) (S : Finset V)
    (f : ComponentE G S → ZMod 5) (e : E) : ZMod 5 :=
  if h : G.src e ∈ S then f ⟨e,h⟩ else 0

omit [Fintype V] [DecidableEq E] in
theorem extendComponentMatching_mem (G : CubicMultiGraph V E) (S : Finset V)
    (M : Finset (ComponentE G S)) (e : ComponentE G S) :
    e.val ∈ extendComponentMatching G S M ↔ e ∈ M := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
    have hh : x=e := Subtype.ext he
    simpa [hh] using hx
  · intro h
    exact Finset.mem_map.mpr ⟨e,h,rfl⟩

omit [Fintype V] [DecidableEq E] in
theorem extendComponentMatching_incidence (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S)
    (M : Finset (ComponentE G S)) (hM : IsPerfectMatching (componentGraph G S hc) M)
    (w : V) (hw : w∈S) :
    ((extendComponentMatching G S M).filter fun e => Incident G e w).card=1 := by
  have hmap : (M.filter fun e => Incident (componentGraph G S hc) e ⟨w,hw⟩).map
      (componentEmbedding G S) =
      (extendComponentMatching G S M).filter (fun e => Incident G e w) := by
    ext e
    constructor
    · intro he
      obtain ⟨x,hx,hxe⟩ := Finset.mem_map.mp he
      have hh : x.val=e := hxe
      subst e
      obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(extendComponentMatching_mem G S M x).2 hm,
        hi.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))⟩
    · intro he
      obtain ⟨hm,hi⟩ := Finset.mem_filter.mp he
      let x : ComponentE G S := ⟨e,incident_src_mem G S hc hw hi⟩
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr
        ⟨(extendComponentMatching_mem G S M x).1 hm,
          hi.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩,rfl⟩
  rw [← hmap,Finset.card_map]
  exact hM ⟨w,hw⟩

omit [Fintype V] [DecidableEq E] in
theorem componentEdges_map_univ (G : CubicMultiGraph V E) (S : Finset V) :
    (Finset.univ : Finset (ComponentE G S)).map (componentEmbedding G S) =
      Finset.univ.filter (fun e => G.src e∈S) := by
  ext e
  constructor
  · intro he
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp he
    have hh : x.val=e := hx
    subst e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩
  · intro he
    exact Finset.mem_map.mpr ⟨⟨e,(Finset.mem_filter.mp he).2⟩,Finset.mem_univ _,rfl⟩

omit [Fintype V] [DecidableEq E] in
theorem extendComponentFlow_isFlow (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e ∈ S ↔ G.tgt e ∈ S)
    (f : ComponentE G S → ZMod 5)
    (hf : Flow (componentGraph G S hc) f) :
    Flow G (extendComponentFlow G S f) := by
  intro w
  let U := Finset.univ.filter (fun e : E => G.src e∈S)
  let g : E → ZMod 5 := fun e =>
    (if G.src e=w then extendComponentFlow G S f e else 0) -
    (if G.tgt e=w then extendComponentFlow G S f e else 0)
  have hsum : ∑ e : E, g e = ∑ e ∈ U, g e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have hn : G.src e∉S := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [g,extendComponentFlow,hn]
  change (∑ e : E,g e)=0
  rw [hsum]
  by_cases hw : w∈S
  · have hu : U = (Finset.univ : Finset (ComponentE G S)).map (componentEmbedding G S) :=
      (componentEdges_map_univ G S).symm
    rw [hu,Finset.sum_map]
    have heq (e : ComponentE G S) : g ((componentEmbedding G S) e) =
        ((if (componentGraph G S hc).src e = ⟨w,hw⟩ then f e else 0) -
        (if (componentGraph G S hc).tgt e = ⟨w,hw⟩ then f e else 0)) := by
      simp [g,componentEmbedding,extendComponentFlow,e.property,componentGraph,componentSrc,componentTgt]
    simp_rw [heq]
    exact hf ⟨w,hw⟩
  · apply Finset.sum_eq_zero
    intro e he
    have hs := (Finset.mem_filter.mp he).2
    have ht := (hc e).1 hs
    have hsn : G.src e≠w := fun h => hw (h ▸ hs)
    have htn : G.tgt e≠w := fun h => hw (h ▸ ht)
    simp [g,hsn,htn]

structure ComponentCertificate (G : CubicMultiGraph V E) (S : Finset V) (k : ℕ) where
  Ms : Fin 6 → Finset E
  fs : Fin 6 → E → ZMod 5
  localMatching : ∀ i w, w∈S → ((Ms i).filter fun e => Incident G e w).card=1
  localCover : ∀ e, G.src e∈S → (Finset.univ.filter fun i => e∈Ms i).card=2
  supportZero : ∀ i e, e∈Ms i → fs i e=0
  rowFlow : ∀ i, Flow G (fs i)
  inactive : ∀ i : Fin 6, ¬ i.val<k → fs i=0
  localNZ : ∀ e, G.src e∈S → (∑ i, fs i e)≠0

omit [Fintype V] in
theorem liftComponentCertificate (G : CubicMultiGraph V E) (S : Finset V)
    (hc : ∀ e, G.src e∈S ↔ G.tgt e∈S) (k : ℕ)
    (Ms : Fin 6 → Finset (ComponentE G S)) (fs : Fin 6 → ComponentE G S → ZMod 5)
    (hM : BFCover (componentGraph G S hc) Ms)
    (hf : ∀ i, ComplementSupported (componentGraph G S hc) (Ms i) (fs i))
    (hI : ∀ i : Fin 6, ¬ i.val<k → fs i=0)
    (hNZ : NowhereZeroFlow (componentGraph G S hc) (fun e => ∑ i,fs i e)) :
    Nonempty (ComponentCertificate G S k) := by
  refine ⟨⟨fun i => extendComponentMatching G S (Ms i),
    fun i => extendComponentFlow G S (fs i),?_,?_,?_,?_,?_,?_⟩⟩
  · intro i w hw
    exact extendComponentMatching_incidence G S hc _ (hM.1 i) w hw
  · intro e he
    have h : (Finset.univ.filter fun i => e ∈ extendComponentMatching G S (Ms i)) =
        (Finset.univ.filter fun i => (⟨e,he⟩ : ComponentE G S) ∈ Ms i) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact extendComponentMatching_mem G S (Ms i) ⟨e,he⟩
    rw [h]
    exact hM.2 ⟨e,he⟩
  · intro i e he
    obtain ⟨x,hx,hxe⟩ := Finset.mem_map.mp he
    have hh : x.val=e := hxe
    subst e
    change extendComponentFlow G S (fs i) x.val=0
    simpa [extendComponentFlow,x.property] using (hf i).2 x hx
  · intro i
    exact extendComponentFlow_isFlow G S hc _ (hf i).1
  · intro i hi
    funext e
    simp [extendComponentFlow,hI i hi]
  · intro e he
    simpa [extendComponentFlow,he] using hNZ.2 ⟨e,he⟩

-- Ordinary functions of the component *set*, not a chosen representative vertex,
-- ensure a consistent relabeling of all six currents on every edge of that component.
theorem assembleComponentCertificates (G : CubicMultiGraph V E) (k : ℕ)
    (hC : ∀ S : Finset V, (∃ r : V, S=componentSet G r) →
      Nonempty (ComponentCertificate G S k)) :
    ActiveComplementWitness G k := by
  classical
  let cm : Finset V → Fin 6 → Finset E := fun S =>
    if h : ∃ r : V, S=componentSet G r then (Classical.choice (hC S h)).Ms else fun _ => ∅
  let cf : Finset V → Fin 6 → E → ZMod 5 := fun S =>
    if h : ∃ r : V, S=componentSet G r then (Classical.choice (hC S h)).fs else 0
  let C (w : V) : ComponentCertificate G (componentSet G w) k :=
    Classical.choice (hC (componentSet G w) ⟨w,rfl⟩)
  have hm (w : V) : cm (componentSet G w)=(C w).Ms := by
    simp [cm,C]
  have hf (w : V) : cf (componentSet G w)=(C w).fs := by
    simp [cf,C]
  let M : Fin 6 → Finset E := fun i => Finset.univ.filter
    (fun e => e∈cm (componentSet G (G.src e)) i)
  let f : Fin 6 → E → ZMod 5 := fun i e => cf (componentSet G (G.src e)) i e
  have hrow (i : Fin 6) : Flow G (f i) := by
    intro w
    have heq (e : E) :
        ((if G.src e=w then f i e else 0) - (if G.tgt e=w then f i e else 0)) =
        ((if G.src e=w then (C w).fs i e else 0) - (if G.tgt e=w then (C w).fs i e else 0)) := by
      by_cases he : Incident G e w
      · simp only [f]
        rw [componentSet_incident G he,hf w]
      · have h1 : G.src e≠w := fun h => he (Or.inl h)
        have h2 : G.tgt e≠w := fun h => he (Or.inr h)
        simp [h1,h2]
    simp_rw [heq]
    exact (C w).rowFlow i w
  refine ⟨M,f,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩⟩
  · intro i w
    have hh : (M i).filter (fun e => Incident G e w) =
        ((C w).Ms i).filter (fun e => Incident G e w) := by
      ext e
      simp only [Finset.mem_filter,M,Finset.mem_univ,true_and]
      by_cases he : Incident G e w
      · have h := componentSet_incident G he
        simp [he,h,hm]
      · simp [he]
    rw [hh]
    exact (C w).localMatching i w (self_mem_componentSet G w)
  · intro e
    have hh : (Finset.univ.filter fun i => e∈M i) =
        (Finset.univ.filter fun i => e∈(C (G.src e)).Ms i) := by
      ext i
      simp [M,hm]
    rw [hh]
    exact (C (G.src e)).localCover e (self_mem_componentSet G (G.src e))
  · intro i
    refine ⟨hrow i,?_⟩
    intro e he
    have hmem : e∈(C (G.src e)).Ms i := by
      simpa [M,hm] using he
    simpa [f,hf] using (C (G.src e)).supportZero i e hmem
  · have hs : (Finset.univ.filter fun i => f i≠0) ⊆
        (Finset.univ.filter fun i : Fin 6 => i.val<k) := by
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      by_contra hn
      apply hi
      funext e
      simp [f,hf,(C (G.src e)).inactive i hn]
    apply le_trans (Finset.card_le_card hs)
    have hi : (Finset.univ.filter fun i : Fin 6 => i.val<k).card ≤ k := by
      let s : Finset (Fin 6) := Finset.univ.filter fun i => i.val<k
      let g : Fin 6 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
      have hsub : s.map g ⊆ Finset.range k := by
        intro n hn
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hn
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      simpa [s] using Finset.card_le_card hsub
    exact hi
  · -- The sum of the six row flows is a flow, by finite distributivity.
    intro w
    have hsum : (∑ e : E, ((if G.src e=w then ∑ i, f i e else 0) -
        (if G.tgt e=w then ∑ i, f i e else 0))) =
        ∑ i : Fin 6, ∑ e : E, ((if G.src e=w then f i e else 0) -
        (if G.tgt e=w then f i e else 0)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_sub_distrib]
      by_cases h1 : G.src e=w <;> by_cases h2 : G.tgt e=w <;> simp [h1,h2]
    change (∑ e : E, ((if G.src e=w then ∑ i, f i e else 0) -
      (if G.tgt e=w then ∑ i, f i e else 0)))=0
    rw [hsum]
    exact Finset.sum_eq_zero (fun i _ => hrow i w)
  · intro e
    simpa [f,hf] using (C (G.src e)).localNZ e (self_mem_componentSet G (G.src e))


theorem connected_reduction_complementCurrentLaw (k : ℕ) :
    ComplementCurrentLaw.{u,v} k ↔
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : CubicMultiGraph V E), Connected G → Bridgeless G → ActiveComplementWitness G k := by
  constructor
  · intro h V E _ _ _ _ G _ hb
    exact h V E G hb
  · intro h V E _ _ _ _ G hb
    apply assembleComponentCertificates G k
    intro S hr
    obtain ⟨r,rfl⟩ := hr
    let CG := componentGraph G (componentSet G r) (componentSet_closed G r)
    have hlocal := h (ComponentV (componentSet G r)) (ComponentE G (componentSet G r)) CG
      (componentGraph_connected G r) (componentGraph_bridgeless G _ _ hb)
    obtain ⟨Ms,fs,hM,hF,hI,hNZ⟩ := (activeComplementWitness_iff_initialSlots CG k).1 hlocal
    exact liftComponentCertificate G _ _ k Ms fs hM hF
      (fun i hi => hI i (by simpa [initialSlots] using hi)) hNZ

end NextRiemannChallenge.ThreeComplementCurrent
