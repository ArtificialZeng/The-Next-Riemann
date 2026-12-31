module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXXIIPhaseOne
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIIPhaseTwo
open NextRiemannChallenge.CampaignXXVIII NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open NextRiemannChallenge.CampaignXXVIIIPhaseThree NextRiemannChallenge.CampaignXXXII
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section ShoreParity94
open Finset
open scoped BigOperators

def D1Closed (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) (S : Finset V) : Prop :=
  ∀ e, hits (front M) e=1 → (G.src e∈S ↔ G.tgt e∈S)

def markedCut94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (S : Finset V) (j : ℕ) : Finset E :=
  univ.filter fun e => hits (front M) e=j ∧ ¬ (G.src e∈S ↔ G.tgt e∈S)

def unitVertex94 (v : V) : V → ZMod 2 := fun w => if w=v then 1 else 0

def incidence94 (G : CubicMultiGraph V E) (e : E) : V → ZMod 2 :=
  fun v => if Incident G e v then 1 else 0

omit [Fintype V] [DecidableEq E] in
theorem incidence_eq_units94 (G : CubicMultiGraph V E) (e : E) :
    incidence94 G e = unitVertex94 (G.src e) + unitVertex94 (G.tgt e) := by
  funext v
  have hrs : v=G.src e ↔ G.src e=v := eq_comm
  have hrt : v=G.tgt e ↔ G.tgt e=v := eq_comm
  by_cases hs : G.src e=v <;> by_cases ht : G.tgt e=v
  · exact (G.loopless e (hs.trans ht.symm)).elim
  all_goals simp [incidence94,unitVertex94,Incident,hrs,hrt,hs,ht]

omit [Fintype V] [DecidableEq E] in
theorem incidence_shore94 (G : CubicMultiGraph V E) (e : E) (S : Finset V) :
    (∑ v ∈ S, incidence94 G e v) =
      if ¬ (G.src e∈S ↔ G.tgt e∈S) then 1 else 0 := by
  rw [incidence_eq_units94]
  simp only [Pi.add_apply,Finset.sum_add_distrib,unitVertex94,Finset.sum_ite_eq']
  by_cases hs : G.src e ∈ S <;> by_cases ht : G.tgt e ∈ S <;> simp [hs,ht]
  decide

omit [Fintype V] [DecidableEq E] in
theorem incidence_star94 (G : CubicMultiGraph V E) (t : E → ZMod 2) (v : V) :
    (∑ e : E, t e • incidence94 G e) v = ∑ e ∈ st93 G v, t e := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,incidence94,st93,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : Incident G e v <;> simp [h]

omit [Fintype V] [DecidableEq E] in
theorem shore_sum94 (G : CubicMultiGraph V E) (S : Finset V) (t : E → ZMod 2) :
    (∑ v ∈ S, ∑ e ∈ st93 G v, t e) =
      ∑ e : E, if ¬(G.src e∈S ↔ G.tgt e∈S) then t e else 0 := by
  simp_rw [← incidence_star94 G t]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,incidence_shore94]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp

omit [Fintype V] in
theorem marked_shore94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (S : Finset V) (j : ℕ) :
    (∑ v ∈ S, (((st93 G v).filter fun e => hits (front M) e=j).card : ZMod 2)) =
      ((markedCut94 G M S j).card : ZMod 2) := by
  have h := shore_sum94 G S (fun e => if hits (front M) e=j then (1:ZMod 2) else 0)
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [h]
  unfold markedCut94
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1 : hits (front M) e=j <;> by_cases h2 : ¬(G.src e∈S ↔ G.tgt e∈S) <;>
    simp [h1,h2]

def seamVertex94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) (v : V) : Prop :=
  ((st93 G v).filter fun e => hits (front M) e=0).card=1

instance (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) (v : V) :
    Decidable (seamVertex94 G M v) := by unfold seamVertex94; infer_instance

omit [Fintype V] in
theorem seamVertex_degree_iff94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (v : V) :
    seamVertex94 G M v ↔ ((seam M).filter fun e => Incident G e v).card=2 := by
  have he : ((seam M).filter fun e => Incident G e v) =
      st93 G v \ ((st93 G v).filter fun e => hits (front M) e=1) := by
    ext e
    simp [seam,st93]
    tauto
  rw [he,card_sdiff_of_subset (filter_subset _ _),star_three]
  unfold seamVertex94
  have hp := seam_profile G h v
  dsimp only at hp
  rcases hp with h0|h1
  · rw [h0.1,h0.2.1]; decide
  · rw [h1.1,h1.2.1]; decide

omit [Fintype V] in
theorem marked_cut_zero_two_parity94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (S : Finset V) :
    (markedCut94 G M S 0).card % 2 = (markedCut94 G M S 2).card % 2 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
  rw [← marked_shore94, ← marked_shore94]
  apply Finset.sum_congr rfl
  intro v _
  have hp := seam_profile G h v
  dsimp only at hp
  rcases hp with h0|h1
  · rw [h0.1,h0.2.2]
  · rw [h1.1,h1.2.2]

omit [Fintype V] in
theorem marked_cut_seam_vertices94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (S : Finset V) :
    (markedCut94 G M S 0).card % 2 = (S.filter (seamVertex94 G M)).card % 2 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
  rw [← marked_shore94,card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  unfold seamVertex94
  have hp := seam_profile G h v
  dsimp only at hp
  rcases hp with h0|h1
  · simp [h0.1]
  · simp [h1.1]

omit [Fintype V] in
theorem closed_shore_even_card94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (S : Finset V) (hc : D1Closed G M S) : S.card % 2=0 := by
  have hem : markedCut94 G M S 1 = ∅ := by
    ext e
    simp only [markedCut94,mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact fun ⟨he,hne⟩ => hne (hc e he)
  have hs := marked_shore94 G M S 1
  rw [hem,card_empty,Nat.cast_zero] at hs
  have hsum : (∑ v ∈ S, (((st93 G v).filter fun e => hits (front M) e=1).card : ZMod 2)) =
      (S.card : ZMod 2) := by
    calc
      _ = ∑ _v ∈ S, (1:ZMod 2) := by
        apply Finset.sum_congr rfl
        intro v _
        have hp := seam_profile G h v
        dsimp only at hp
        rcases hp with h0|h1
        · rw [h0.2.1]; decide
        · rw [h1.2.1]; decide
      _ = _ := by simp
  rw [hsum] at hs
  exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mp hs

omit [Fintype V] in
theorem parity_fill_closed_shore_forward94 (G : CubicMultiGraph V E)
    {M : Fin 6 → Finset E} (h : BFCover G M) (hf : ParityFill G M)
    (S : Finset V) (hc : D1Closed G M S) :
    (markedCut94 G M S 0).card % 2=0 := by
  obtain ⟨t,ht,hb⟩ := hf
  have hs := shore_sum94 G S t
  simp only [ht,Finset.sum_const_zero] at hs
  have heq : (∑ e : E, if ¬(G.src e∈S ↔ G.tgt e∈S) then t e else 0) =
      ((markedCut94 G M S 0).card : ZMod 2) := by
    unfold markedCut94
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro e _
    have hb' := front_bound G h e
    have hh : hits (front M) e=0 ∨ hits (front M) e=1 ∨ hits (front M) e=2 := by omega
    rcases hh with h0|h1|h2
    · simp [h0,(hb e).1 h0]
    · simp [h1,hc e h1]
    · simp [h2,(hb e).2 h2]
  rw [heq] at hs
  exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mp hs.symm

def d1Column94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) (e : E) :
    V → ZMod 2 := if hits (front M) e=1 then incidence94 G e else 0

def demand94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) : V → ZMod 2 :=
  ∑ e : E, if hits (front M) e=0 then incidence94 G e else 0

omit [Fintype V] [DecidableEq E] in
theorem dual_incidence94 (G : CubicMultiGraph V E) (e : E)
    (φ : Module.Dual (ZMod 2) (V → ZMod 2))
    (S : Finset V) (hS : ∀ v, φ (unitVertex94 v)=1 ↔ v∈S) :
    φ (incidence94 G e) = if ¬(G.src e∈S ↔ G.tgt e∈S) then 1 else 0 := by
  rw [incidence_eq_units94,map_add]
  have hφ (v : V) : φ (unitVertex94 v) = if v∈S then 1 else 0 := by
    by_cases h : v∈S
    · simp [h,(hS v).mpr h]
    · have hn : φ (unitVertex94 v) ≠ 1 := fun he => h ((hS v).mp he)
      have hz : φ (unitVertex94 v)=0 := by
        rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) _ with hh|hh
        · exact hh
        · exact (hn hh).elim
      simp [h,hz]
  rw [hφ,hφ]
  by_cases hs : G.src e∈S <;> by_cases ht : G.tgt e∈S <;> simp [hs,ht]
  decide

theorem parity_fill_iff_closed_shore (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) :
    ParityFill G M ↔ ∀ S : Finset V, D1Closed G M S →
      (markedCut94 G M S 0).card % 2=0 := by
  constructor
  · intro hf S hc
    exact parity_fill_closed_shore_forward94 G h hf S hc
  · intro hc
    classical
    let W := Submodule.span (ZMod 2) (Set.range (d1Column94 G M))
    have hd : demand94 G M ∈ W := by
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
      intro φ hφ
      let S := univ.filter fun v => φ (unitVertex94 v)=1
      have hS (v : V) : φ (unitVertex94 v)=1 ↔ v∈S := by simp [S]
      have hs : D1Closed G M S := by
        intro e he
        have hz : φ (d1Column94 G M e)=0 :=
          ((Submodule.mem_dualAnnihilator φ).mp hφ) _ (Submodule.subset_span (Set.mem_range_self e))
        rw [d1Column94,ite_eq_left he,dual_incidence94 G e φ S hS] at hz
        by_contra hn
        simp [hn] at hz
      have hpar : ((markedCut94 G M S 0).card : ZMod 2)=0 :=
        (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr (hc S hs)
      unfold demand94
      rw [map_sum,←hpar]
      unfold markedCut94
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h0 : hits (front M) e=0
      · simp [h0,dual_incidence94 G e φ S hS]
      · simp [h0]
    obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hd
    let t : E → ZMod 2 := fun e => if hits (front M) e=0 then 1 else
      if hits (front M) e=1 then c e else 0
    refine ⟨t,?_,?_⟩
    · intro v
      rw [← incidence_star94 G t v]
      have heq : (∑ e : E, t e • incidence94 G e) =
          demand94 G M + ∑ e : E, c e • d1Column94 G M e := by
        unfold demand94
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        by_cases h0 : hits (front M) e=0 <;> by_cases h1 : hits (front M) e=1 <;>
          simp [t,d1Column94,h0,h1] at *
      rw [heq,hc']
      change (demand94 G M v + demand94 G M v)=0
      exact (show ∀ x : ZMod 2, x+x=0 by decide) _
    · intro e
      constructor
      · intro he; simp [t,he]
      · intro he; simp [t,he]
end ShoreParity94

section Complement94
open Finset
open scoped BigOperators

def halfSwap94 : Fin 6 ≃ Fin 6 :=
  ⟨fun i => i+3,fun i => i+3,by intro i; fin_cases i <;> decide,by intro i; fin_cases i <;> decide⟩

def swapFront94 (M : Fin 6 → Finset E) : Fin 6 → Finset E :=
  fun i => M (halfSwap94 i)

omit [Fintype V] in
theorem swap_bf94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) : BFCover G (swapFront94 M) := by
  constructor
  · intro i
    exact h.1 _
  · intro e
    rw [←h.2 e]
    apply Finset.card_bij (fun i _ => halfSwap94 i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact halfSwap94.injective he
    · intro j hj
      refine ⟨halfSwap94.symm j,?_,halfSwap94.apply_symm_apply j⟩
      exact mem_filter.mpr ⟨mem_univ _,by simpa [swapFront94] using (mem_filter.mp hj).2⟩

omit [Fintype E] [DecidableEq E] in
theorem front_swap_eq_back94 (M : Fin 6 → Finset E) :
    front (swapFront94 M) = back93 M := by
  funext i
  fin_cases i <;> rfl

omit [Fintype V] in
theorem front_swap_hits94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (e : E) :
    hits (front M) e + hits (front (swapFront94 M)) e=2 := by
  rw [front_swap_eq_back94]
  have he := h.2 e
  rw [card_filter] at he
  rw [hit3,hit3]
  simpa [-sum_boole,Fin.sum_univ_succ,add_assoc,flag93,front,back93,Fin.castLE] using! he

omit [Fintype V] in
theorem swap_closed_iff94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (S : Finset V) :
    D1Closed G (swapFront94 M) S ↔ D1Closed G M S := by
  constructor <;> intro hc e he <;> apply hc e <;>
    have hh := front_swap_hits94 G h e <;> omega

omit [Fintype V] in
theorem swap_cut_zero_eq_two94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (S : Finset V) :
    markedCut94 G (swapFront94 M) S 0 = markedCut94 G M S 2 := by
  ext e
  simp only [markedCut94,mem_filter,mem_univ,true_and]
  have hh := front_swap_hits94 G h e
  have he : hits (front (swapFront94 M)) e=0 ↔ hits (front M) e=2 := by omega
  rw [he]

theorem parity_fill_complement_iff (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) : ParityFill G M ↔ ParityFill G (swapFront94 M) := by
  rw [parity_fill_iff_closed_shore G h,parity_fill_iff_closed_shore G (swap_bf94 G h)]
  constructor
  · intro hp S hs
    rw [swap_cut_zero_eq_two94 G h,←marked_cut_zero_two_parity94 G h]
    exact hp S ((swap_closed_iff94 G h S).mp hs)
  · intro hp S hs
    rw [marked_cut_zero_two_parity94 G h,←swap_cut_zero_eq_two94 G h]
    exact hp S ((swap_closed_iff94 G h S).mpr hs)

end Complement94

theorem even_closed_shores_not_sufficient94 :
    (∀ S : Finset _, D1Closed bad93Graph bad93Cover S → S.card % 2=0) ∧
    ¬ ParityFill bad93Graph bad93Cover := by
  exact ⟨fun S hs => closed_shore_even_card94 bad93Graph bad93BF S hs,bad93_no_parity_fill⟩

section AtomicShore
open Finset

/-- Components are exactly the atoms of the algebra of closed shores.
This formulation includes isolated vertices without choosing roots. -/
def D1Component94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) (S : Finset V) : Prop :=
  S.Nonempty ∧ D1Closed G M S ∧
    ∀ U : Finset V, U ⊆ S → U.Nonempty → D1Closed G M U → U = S

omit [Fintype V] in
theorem closed_diff94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) {S U : Finset V}
    (hs : D1Closed G M S) (hu : D1Closed G M U) : D1Closed G M (S \ U) := by
  intro e he
  simp only [mem_sdiff,hs e he,hu e he]

omit [Fintype V] in
theorem closed_parity_induction94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (p : V → Prop) [DecidablePred p]
    (h : ∀ S, D1Component94 G M S → (S.filter p).card % 2 = 0) (S : Finset V)
    (hs : D1Closed G M S) : (S.filter p).card % 2 = 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · by_cases ha : D1Component94 G M S
      · exact h S ha
      have hh : ¬ ∀ U : Finset V, U ⊆ S → U.Nonempty → D1Closed G M U → U = S :=
        fun q => ha ⟨hn,hs,q⟩
      push Not at hh
      obtain ⟨U,hu,hnU,hc,hd⟩ := hh
      have left := ih U (Finset.ssubset_iff_subset_ne.mpr ⟨hu,hd⟩) hc
      have hlt : S \ U ⊂ S := by
        obtain ⟨i,hi⟩ := hnU
        exact ⟨sdiff_subset,fun hsub => (mem_sdiff.mp (hsub (hu hi))).2 hi⟩
      have right := ih _ hlt (closed_diff94 G M hs hc)
      have he : (S \ U).filter p = S.filter p \ U.filter p := by
        ext; simp; tauto
      rw [he,card_sdiff_of_subset (filter_subset_filter p hu)] at right
      have := card_le_card (filter_subset_filter p hu)
      omega
    · simp [not_nonempty_iff_eq_empty.mp hn]

theorem parity_fill_iff_component94 (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) :
    ParityFill G M ↔ ∀ S : Finset V, D1Component94 G M S →
      (markedCut94 G M S 0).card % 2 = 0 := by
  rw [parity_fill_iff_closed_shore G h]
  constructor
  · exact fun hc S hs => hc S hs.2.1
  intro hc S hs
  rw [marked_cut_seam_vertices94 G h]
  apply closed_parity_induction94 G M _ _ S hs
  intro U hu
  rw [← marked_cut_seam_vertices94 G h]
  exact hc U hu

end AtomicShore

section CelminsSwart94
def cel94Src : Fin 39 → Fin 26 := ![0,0,0,1,1,2,2,3,3,4,4,4,5,5,5,6,6,7,7,7,8,9,9,10,11,11,12,12,13,14,15,15,16,16,17,18,19,19,24]
def cel94Tgt : Fin 39 → Fin 26 := ![1,2,3,23,25,21,24,20,22,8,12,14,6,8,13,9,14,10,11,15,18,10,18,17,19,22,13,25,21,21,16,20,17,22,23,23,20,24,25]
def cel94Graph : CubicMultiGraph (Fin 26) (Fin 39) where
  src := cel94Src
  tgt := cel94Tgt
  loopless := by decide
  degree := by decide
def cel94BadCover : Fin 6 → Finset (Fin 39) := ![{0,5,8,11,12,18,20,21,26,30,34,36,38},{0,6,7,11,13,15,19,23,24,27,28,33,35},{1,3,8,10,13,16,17,22,24,28,31,32,38},{1,4,7,9,12,19,21,25,26,29,32,35,37},{2,3,5,9,14,16,18,22,23,27,31,33,37},{2,4,6,10,14,15,17,20,25,29,30,34,36}]
def cel94GoodCover : Fin 6 → Finset (Fin 39) := ![{2,4,6,10,13,16,17,22,24,28,31,33,34},{2,4,6,9,12,17,22,24,26,29,31,33,34},{1,3,7,11,12,19,20,21,25,27,28,32,37},{0,5,7,9,14,16,19,21,25,27,32,35,37},{1,3,8,10,14,15,18,20,23,29,30,36,38},{0,5,8,11,13,15,18,23,26,30,35,36,38}]
def cel94GoodCycles : Fin 3 → Finset (Fin 39) := ![{0,1,3,5,9,11,20,29,35},{7,8,10,11,15,16,18,19,21,23,25,27,30,32,36,37,38},{9,10,13,14,26}]

theorem cel94BadBF : BFCover cel94Graph cel94BadCover := by
  unfold BFCover IsPerfectMatching
  decide
theorem cel94GoodBF : BFCover cel94Graph cel94GoodCover := by
  unfold BFCover IsPerfectMatching
  decide
theorem cel94Bridgeless : Bridgeless cel94Graph := bfCover_bridgeless _ _ cel94BadBF

theorem cel94GoodExtends : Extends cel94Graph cel94GoodCover cel94GoodCycles := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    fin_cases e <;> unfold rule <;> decide

theorem cel94_hasASC : AlternatingSeamCover cel94Graph :=
  ⟨cel94GoodCover,cel94GoodCycles,cel94GoodBF,cel94GoodExtends⟩

def cel94Triple : Fin 20 → Fin 3 → Fin 6 := ![![0,1,2],![0,1,3],![0,1,4],![0,1,5],![0,2,3],![0,2,4],![0,2,5],![0,3,4],![0,3,5],![0,4,5],![1,2,3],![1,2,4],![1,2,5],![1,3,4],![1,3,5],![1,4,5],![2,3,4],![2,3,5],![2,4,5],![3,4,5]]
def cel94Shore : Fin 20 → Finset (Fin 26) := ![{0,2,21,24},{4,5,8,18},{1,4,5,6,8,9,10,12,13,14,17,18,21,23},{1,2,4,5,6,8,12,13,14,21,24,25},{3,7,10,11,15,16,19,20,22,24},{0,1,2,3},{7,11,19,22},{0,1,2,3,7,8,9,10,11,12,15,16,17,18,19,20,22,23,24,25},{4,8,12,14},{0,1,2,4,5,6,7,8,9,10,12,13,14,17,18,19,21,23,24,25},{0,1,2,4,5,6,7,8,9,10,12,13,14,17,18,19,21,23,24,25},{4,8,12,14},{0,1,2,3,7,8,9,10,11,12,15,16,17,18,19,20,22,23,24,25},{7,11,19,22},{0,1,2,3},{3,7,10,11,15,16,19,20,22,24},{1,2,4,5,6,8,12,13,14,21,24,25},{1,4,5,6,8,9,10,12,13,14,17,18,21,23},{4,5,8,18},{0,2,21,24}]
def cel94Rows (i : Fin 20) : Fin 3 → Finset (Fin 39) := cel94BadCover ∘ cel94Triple i
def cel94Cross (i : Fin 20) (e : Fin 39) : Prop :=
  ¬ (cel94Graph.src e ∈ cel94Shore i ↔ cel94Graph.tgt e ∈ cel94Shore i)

instance (i : Fin 20) (e : Fin 39) : Decidable (cel94Cross i e) := by
  unfold cel94Cross
  infer_instance

def cel94Mark (i : Fin 20) (j : ℕ) : Finset (Fin 39) :=
  Finset.univ.filter fun e => hits (cel94Rows i) e = j ∧ cel94Cross i e

theorem cel94_cut_table (i : Fin 20) :
    (cel94Mark i 0).card = 3 ∧ (cel94Mark i 1).card = 0 ∧ (cel94Mark i 2).card = 3 := by
  fin_cases i <;> decide

set_option synthInstance.maxSize 2048 in
theorem cel94_select : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → ∃ i : Fin 20,
    (a = cel94Triple i 0 ∧ b = cel94Triple i 1 ∧ c = cel94Triple i 2) ∨
    (a = cel94Triple i 0 ∧ b = cel94Triple i 2 ∧ c = cel94Triple i 1) ∨
    (a = cel94Triple i 1 ∧ b = cel94Triple i 0 ∧ c = cel94Triple i 2) ∨
    (a = cel94Triple i 1 ∧ b = cel94Triple i 2 ∧ c = cel94Triple i 0) ∨
    (a = cel94Triple i 2 ∧ b = cel94Triple i 0 ∧ c = cel94Triple i 1) ∨
    (a = cel94Triple i 2 ∧ b = cel94Triple i 1 ∧ c = cel94Triple i 0) := by decide +kernel

theorem cel94_select_hits (pi : Equiv.Perm (Fin 6)) :
    ∃ i : Fin 20, ∀ e : Fin 39,
      hits (front (cel94BadCover ∘ pi)) e = hits (cel94Rows i) e := by
  obtain ⟨i,hi⟩ := cel94_select (pi 0) (pi 1) (pi 2)
    (fun h => (by decide : (0 : Fin 6) ≠ 1) (pi.injective h))
    (fun h => (by decide : (0 : Fin 6) ≠ 2) (pi.injective h))
    (fun h => (by decide : (1 : Fin 6) ≠ 2) (pi.injective h))
  refine ⟨i,fun e => ?_⟩
  rw [hitThree93,hitThree93]
  change ((if e ∈ cel94BadCover (pi 0) then 1 else 0) +
          (if e ∈ cel94BadCover (pi 1) then 1 else 0) +
          (if e ∈ cel94BadCover (pi 2) then 1 else 0)) =
    ((if e ∈ cel94BadCover (cel94Triple i 0) then 1 else 0) +
      (if e ∈ cel94BadCover (cel94Triple i 1) then 1 else 0) +
      (if e ∈ cel94BadCover (cel94Triple i 2) then 1 else 0))
  rcases hi with hi|hi|hi|hi|hi|hi <;>
    obtain ⟨ha,hb,hc⟩ := hi <;> rw [ha,hb,hc] <;> ac_rfl

theorem cel94_permBF (pi : Equiv.Perm (Fin 6)) : BFCover cel94Graph (cel94BadCover ∘ pi) := by
  constructor
  · intro i
    exact cel94BadBF.1 (pi i)
  · intro e
    rw [← Finset.card_map pi.toEmbedding]
    have he : (Finset.univ.filter fun i => e ∈ (cel94BadCover ∘ pi) i).map pi.toEmbedding =
      Finset.univ.filter fun i => e ∈ cel94BadCover i := by
      ext j
      obtain ⟨i,rfl⟩ := pi.surjective j
      simp
    rw [he]
    exact cel94BadBF.2 e

def cel94Step (x y : Fin 26) : Prop :=
  ∃ e : Fin 39, (cel94Graph.src e = x ∧ cel94Graph.tgt e = y) ∨
    (cel94Graph.tgt e = x ∧ cel94Graph.src e = y)

theorem cel94_root_connected (v : Fin 26) : Relation.ReflTransGen cel94Step 0 v := by
  fin_cases v
  · exact (Relation.ReflTransGen.refl)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(4 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(27 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩) ⟨(10 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(5 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(28 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩) ⟨(14 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(5 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(29 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩) ⟨(16 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(31 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(35 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩) ⟨(20 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(35 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(34 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(8 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(25 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(4 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(27 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(5 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(28 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(5 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(29 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(31 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(8 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(33 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(34 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(35 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(6 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(37 : Fin 39), Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(5 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(8 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(6 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(0 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩) ⟨(4 : Fin 39), Or.inl ⟨rfl,rfl⟩⟩)

theorem cel94_connected (u v : Fin 26) : Relation.ReflTransGen cel94Step u v := by
  have hs : ∀ {x y : Fin 26}, cel94Step x y → cel94Step y x := by
    intro x y h
    obtain ⟨e,h|h⟩ := h
    · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
    · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩
  have rev {a b : Fin 26} (h : Relation.ReflTransGen cel94Step a b) :
      Relation.ReflTransGen cel94Step b a := by
    induction h with
    | refl => exact .refl
    | tail h hs' ih => exact (Relation.ReflTransGen.single (hs hs')).trans ih
  exact (rev (cel94_root_connected u)).trans (cel94_root_connected v)

end CelminsSwart94

section CelminsObstruction94

theorem cel94_bad_order_shore (pi : Equiv.Perm (Fin 6)) :
    ∃ S : Finset (Fin 26), D1Closed cel94Graph (cel94BadCover ∘ pi) S ∧
      (markedCut94 cel94Graph (cel94BadCover ∘ pi) S 0).card = 3 := by
  obtain ⟨i,hi⟩ := cel94_select_hits pi
  refine ⟨cel94Shore i,?_,?_⟩
  · intro e he
    by_contra hcross
    have hx : e ∈ cel94Mark i 1 := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(hi e).symm.trans he,hcross⟩⟩
    have hz := (cel94_cut_table i).2.1
    rw [Finset.card_eq_zero] at hz
    rw [hz] at hx
    exact Finset.notMem_empty e hx
  · have hx : markedCut94 cel94Graph (cel94BadCover ∘ pi) (cel94Shore i) 0 =
        cel94Mark i 0 := by
      ext e
      constructor
      · intro h
        have hh := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hh.1,⟨(hi e).symm.trans hh.2.1,hh.2.2⟩⟩
      · intro h
        have hh := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hh.1,⟨(hi e).trans hh.2.1,hh.2.2⟩⟩
    rw [hx]
    exact (cel94_cut_table i).1

theorem cel94_noParityFill (pi : Equiv.Perm (Fin 6)) :
    ¬ ParityFill cel94Graph (cel94BadCover ∘ pi) := by
  intro h
  obtain ⟨S,hclosed,hcount⟩ := cel94_bad_order_shore pi
  have hz := parity_fill_closed_shore_forward94 cel94Graph (cel94_permBF pi) h S hclosed
  rw [hcount] at hz
  omega

theorem cel94_noExtend (pi : Equiv.Perm (Fin 6)) :
    ¬ ∃ C, Extends cel94Graph (cel94BadCover ∘ pi) C := by
  rintro ⟨C,hC⟩
  exact cel94_noParityFill pi (parity_fill_of_extension hC)

end CelminsObstruction94

section Connection94

open Finset

def seamAdj (G : CubicMultiGraph V E) (v w : V) : Prop :=
  ∃ e, (G.src e=v ∧ G.tgt e=w) ∨ (G.tgt e=v ∧ G.src e=w)
def SeamReach (G : CubicMultiGraph V E) := Relation.ReflTransGen (seamAdj G)
def SeamConnected (G : CubicMultiGraph V E) : Prop := ∀ v w, SeamReach G v w

omit [Fintype V] [DecidableEq E] in
theorem seamAdj_symm (G : CubicMultiGraph V E) {v w : V} (h : seamAdj G v w) :
    seamAdj G w v := by
  obtain ⟨e,h|h⟩ := h
  · exact ⟨e,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,Or.inl ⟨h.2,h.1⟩⟩

omit [Fintype V] [DecidableEq E] in
theorem seamReach_symm (G : CubicMultiGraph V E) {v w : V} (h : SeamReach G v w) :
    SeamReach G w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hh ih => exact (Relation.ReflTransGen.single (seamAdj_symm G hh)).trans ih

def seamSetoid (G : CubicMultiGraph V E) : Setoid V where
  r := SeamReach G
  iseqv := ⟨fun _ => .refl,fun h => seamReach_symm G h,fun h k => h.trans k⟩

def seamComponent (G : CubicMultiGraph V E) := Quotient (seamSetoid G)
def seamLabel (G : CubicMultiGraph V E) (v : V) : seamComponent G := Quotient.mk _ v

omit [Fintype V] [DecidableEq E] in
theorem seamLabel_eq (G : CubicMultiGraph V E) {v w : V} :
    seamLabel G v = seamLabel G w ↔ SeamReach G v w :=
  ⟨Quotient.exact,fun h => @Quotient.sound V (seamSetoid G) v w h⟩

omit [Fintype V] [DecidableEq E] in
theorem seamLabel_edge (G : CubicMultiGraph V E) (e : E) :
    seamLabel G (G.src e) = seamLabel G (G.tgt e) :=
  (seamLabel_eq G).2 (.single ⟨e,Or.inl ⟨rfl,rfl⟩⟩)

abbrev SeamFiberV (G : CubicMultiGraph V E) (c : seamComponent G) :=
  {v : V // seamLabel G v = c}
abbrev SeamFiberE (G : CubicMultiGraph V E) (c : seamComponent G) :=
  {e : E // seamLabel G (G.src e) = c}

noncomputable instance seamFiberVFintype (G : CubicMultiGraph V E) (c : seamComponent G) :
    Fintype (SeamFiberV G c) := Fintype.ofFinite _
noncomputable instance seamFiberEFintype (G : CubicMultiGraph V E) (c : seamComponent G) :
    Fintype (SeamFiberE G c) := Fintype.ofFinite _

def seamFiberSrc (G : CubicMultiGraph V E) (c : seamComponent G) (e : SeamFiberE G c) :
    SeamFiberV G c := ⟨G.src e.val,e.property⟩
def seamFiberTgt (G : CubicMultiGraph V E) (c : seamComponent G) (e : SeamFiberE G c) :
    SeamFiberV G c := ⟨G.tgt e.val,(seamLabel_edge G e.val).symm.trans e.property⟩

omit [Fintype V] [DecidableEq E] in
theorem seamIncident_label (G : CubicMultiGraph V E) {e : E} {v : V}
    (h : Incident G e v) : seamLabel G (G.src e) = seamLabel G v := by
  rcases h with h|h
  · rw [h]
  · rw [← h]; exact seamLabel_edge G e

omit [Fintype V] [DecidableEq E] in
theorem seamFiber_incident (G : CubicMultiGraph V E) (c : seamComponent G)
    (e : SeamFiberE G c) (v : SeamFiberV G c) :
    (seamFiberSrc G c e=v ∨ seamFiberTgt G c e=v) ↔ Incident G e.val v.val := by
  simp [seamFiberSrc,seamFiberTgt,Incident,Subtype.ext_iff]

omit [Fintype V] [DecidableEq E] in
theorem seamFiber_edge_map (G : CubicMultiGraph V E) (c : seamComponent G)
    (v : SeamFiberV G c) :
    (univ.filter (fun e : SeamFiberE G c => seamFiberSrc G c e=v ∨ seamFiberTgt G c e=v)).map
      ⟨Subtype.val,Subtype.val_injective⟩ =
      univ.filter (fun e : E => Incident G e v.val) := by
  ext e
  simp only [mem_map,mem_filter,mem_univ,true_and,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f,h,rfl⟩
    exact (seamFiber_incident G c f v).1 h
  · intro h
    exact ⟨⟨e,(seamIncident_label G h).trans v.property⟩,
      (seamFiber_incident G c _ v).2 h,rfl⟩

noncomputable def seamFiberGraph (G : CubicMultiGraph V E) (c : seamComponent G) :
    CubicMultiGraph (SeamFiberV G c) (SeamFiberE G c) where
  src := seamFiberSrc G c
  tgt := seamFiberTgt G c
  loopless := fun e h => G.loopless e.val (congrArg Subtype.val h)
  degree := by
    intro v
    have h := congrArg Finset.card (seamFiber_edge_map G c v)
    simpa using h.trans (G.degree v.val)

-- Lift a walk to its component, including a prohibited edge if specified.
omit [Fintype V] [DecidableEq E] in
theorem seamFiber_lift_walk (G : CubicMultiGraph V E) (c : seamComponent G)
    (P : E → Prop) (a b : SeamFiberV G c)
    (h : Relation.ReflTransGen
      (fun v w => ∃ e, P e ∧ ((G.src e=v ∧ G.tgt e=w) ∨ (G.tgt e=v ∧ G.src e=w)))
      a.val b.val) :
    Relation.ReflTransGen
      (fun v w => ∃ e : SeamFiberE G c, P e.val ∧
        ((seamFiberSrc G c e=v ∧ seamFiberTgt G c e=w) ∨
        (seamFiberTgt G c e=v ∧ seamFiberSrc G c e=w))) a b := by
  have lift : ∀ {w : V}, (h : Relation.ReflTransGen
      (fun v w => ∃ e, P e ∧ ((G.src e=v ∧ G.tgt e=w) ∨ (G.tgt e=v ∧ G.src e=w)))
      a.val w) → ∀ hw : seamLabel G w=c,
      Relation.ReflTransGen
      (fun v w => ∃ e : SeamFiberE G c, P e.val ∧
        ((seamFiberSrc G c e=v ∧ seamFiberTgt G c e=w) ∨
        (seamFiberTgt G c e=v ∧ seamFiberSrc G c e=w))) a ⟨w,hw⟩ := by
    intro w hh
    induction hh with
    | refl => intro hw; exact .refl
    | @tail y z hxy hyz ih =>
      intro hz
      obtain ⟨e,hP,he⟩ := hyz
      have hy : seamLabel G y=c :=
        ((seamLabel_eq G).2 (.single ⟨e,he⟩)).trans hz
      have hec : seamLabel G (G.src e)=c :=
        (seamIncident_label G (show Incident G e y from he.elim (fun j=>Or.inl j.1) (fun j=>Or.inr j.1))).trans hy
      apply (ih hy).tail
      refine ⟨⟨e,hec⟩,hP,?_⟩
      rcases he with he|he
      · exact Or.inl ⟨Subtype.ext he.1,Subtype.ext he.2⟩
      · exact Or.inr ⟨Subtype.ext he.1,Subtype.ext he.2⟩
  exact lift h b.property

omit [Fintype V] [DecidableEq E] in
theorem seamFiber_connected (G : CubicMultiGraph V E) (c : seamComponent G) :
    SeamConnected (seamFiberGraph G c) := by
  intro a b
  have h := (seamLabel_eq G).1 (a.property.trans b.property.symm)
  have h' := Relation.ReflTransGen.mono (r := seamAdj G) (p := fun v w => ∃ e, True ∧ ((G.src e=v ∧ G.tgt e=w) ∨ (G.tgt e=v ∧ G.src e=w)))
    (fun _ _ ⟨e,he⟩=>⟨e,trivial,he⟩) _ _ h
  exact Relation.ReflTransGen.mono (p := seamAdj (seamFiberGraph G c))
    (fun _ _ ⟨e,_,he⟩=>⟨e,he⟩) _ _ (seamFiber_lift_walk G c (fun _=>True) a b h')

omit [Fintype V] [DecidableEq E] in
theorem seamFiber_bridgeless (G : CubicMultiGraph V E) (h : Bridgeless G) (c : seamComponent G) :
    Bridgeless (seamFiberGraph G c) := by
  intro e
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨f,hf,hp⟩=>⟨f,fun he=>hf (congrArg Subtype.val he),hp⟩) _ _
    (seamFiber_lift_walk G c (fun f=>f≠e.val) (seamFiberSrc G c e) (seamFiberTgt G c e) (h e.val))

theorem no_one_bridgeless94 (G : CubicMultiGraph V E)
    (h : ∀ S : Finset V, (cutEdges G S).card ≠ 1) : Bridgeless G := by
  classical
  intro e
  by_contra hn
  let R := fun v w => ∃ f, f ≠ e ∧ ((G.src f=v ∧ G.tgt f=w) ∨ (G.tgt f=v ∧ G.src f=w))
  let S := univ.filter fun v => Relation.ReflTransGen R (G.src e) v
  have hs : G.src e∈S := mem_filter.mpr ⟨mem_univ _,.refl⟩
  have ht : G.tgt e∉S := fun he => hn (mem_filter.mp he).2
  have hcut : cutEdges G S = {e} := by
    ext f
    simp only [cutEdges,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hf
      by_contra hne
      rcases hf with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact hb (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.tail ⟨f,hne,Or.inl ⟨rfl,rfl⟩⟩⟩)
      · exact hb (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.tail ⟨f,hne,Or.inr ⟨rfl,rfl⟩⟩⟩)
    · rintro rfl
      exact Or.inl ⟨hs,ht⟩
  exact h S (by rw [hcut,card_singleton])

omit [Fintype V] [DecidableEq E] in
theorem seamConnected_cut_pos (G : CubicMultiGraph V E) (hc : SeamConnected G)
    (S : Finset V) (a b : V) (ha : a∈S) (hb : b∉S) :
    0 < (cutEdges G S).card := by
  by_contra hn
  have he : cutEdges G S = ∅ := card_eq_zero.mp (by omega)
  have step : ∀ v w : V, seamAdj G v w → v∈S → w∈S := by
    intro v w ⟨e,hh⟩ hv
    by_contra hw
    have hm : e∈cutEdges G S := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl ⟨by simpa [h1] using hv,by simpa [h2] using hw⟩
      · exact Or.inr ⟨by simpa [h1] using hv,by simpa [h2] using hw⟩
    simp [he] at hm
  have all : ∀ w, SeamReach G a w → w∈S := by
    intro w path
    induction path with
    | refl => exact ha
    | tail _ h ih => exact step _ _ h ih
  exact hb (all b (hc a b))

def SeamSimple (G : CubicMultiGraph V E) : Prop :=
  ∀ e f : E, ((G.src e=G.src f ∧ G.tgt e=G.tgt f) ∨
    (G.src e=G.tgt f ∧ G.tgt e=G.src f)) → e=f

theorem seamSimple_of_largeCuts (G : CubicMultiGraph V E) (hc : SeamConnected G)
    (hn : 2 < Fintype.card V)
    (hcut : ∀ S : Finset V, 0 < (cutEdges G S).card → 3 ≤ (cutEdges G S).card) :
    SeamSimple G := by
  intro e f hp
  by_contra hne
  let a := G.src e
  let b := G.tgt e
  have hab : a≠b := G.loopless e
  let A := univ.filter fun g : E => Incident G g a
  let B := univ.filter fun g : E => Incident G g b
  have hA : A.card=3 := G.degree a
  have hB : B.card=3 := G.degree b
  have hsub : ({e,f} : Finset E) ⊆ A ∩ B := by
    intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with h|h
    · subst g
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩⟩
    · subst g
      rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl h1.symm⟩,mem_filter.mpr ⟨mem_univ _,Or.inr h2.symm⟩⟩
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr h1.symm⟩,mem_filter.mpr ⟨mem_univ _,Or.inl h2.symm⟩⟩
  have hi : 2 ≤ (A∩B).card := by
    have hh := card_le_card hsub
    simpa [hne] using hh
  have hcA : cutEdges G ({a,b}:Finset V) = (A∪B)\(A∩B) := by
    ext g
    simp only [cutEdges,mem_filter,mem_univ,true_and,Crosses,mem_sdiff,mem_union,mem_inter,
      A,B,Incident,mem_insert,mem_singleton]
    have hh := G.loopless g
    aesop
  have hui := Finset.card_union_add_card_inter A B
  have hd := Finset.card_sdiff_add_card_eq_card (show A∩B ⊆ A∪B from inter_subset_left.trans subset_union_left)
  have hsmall : (cutEdges G ({a,b}:Finset V)).card ≤ 2 := by rw [hcA]; omega
  have hproper : ({a,b}:Finset V) ≠ univ := by
    intro h
    have := congrArg Finset.card h
    simp [hab] at this
    omega
  have hex : ∃ v : V, v∉({a,b}:Finset V) := by
    by_contra h
    apply hproper
    ext v
    simp only [mem_univ,iff_true]
    by_contra hv
    exact h ⟨v,hv⟩
  obtain ⟨v,hv⟩ := hex
  have hpos := seamConnected_cut_pos G hc ({a,b}:Finset V) a v (by simp) hv
  have := hcut _ hpos
  omega


noncomputable def seamAssemble (G : CubicMultiGraph V E) {n : ℕ}
    (A : ∀ c : seamComponent G, Fin n → Finset (SeamFiberE G c)) (i : Fin n) : Finset E :=
  by
    classical
    exact univ.filter fun e => (⟨e,rfl⟩ : SeamFiberE G (seamLabel G (G.src e))) ∈
      A (seamLabel G (G.src e)) i

omit [Fintype V] in
theorem seamAssemble_mem (G : CubicMultiGraph V E) {n : ℕ}
    (A : ∀ c : seamComponent G, Fin n → Finset (SeamFiberE G c))
    (i : Fin n) (c : seamComponent G) (e : SeamFiberE G c) :
    e.val∈seamAssemble G A i ↔ e∈A c i := by
  classical
  rcases e with ⟨e,he⟩
  subst c
  simp [seamAssemble]

omit [Fintype V] in
theorem seamAssemble_card_incident (G : CubicMultiGraph V E) {n : ℕ}
    (A : ∀ c : seamComponent G, Fin n → Finset (SeamFiberE G c))
    (i : Fin n) (c : seamComponent G) (v : SeamFiberV G c) :
    ((seamAssemble G A i).filter (fun e => Incident G e v.val)).card =
      ((A c i).filter (fun e => Incident (seamFiberGraph G c) e v)).card := by
  classical
  have he : ((A c i).filter (fun e => Incident (seamFiberGraph G c) e v)).map
      ⟨Subtype.val,Subtype.val_injective⟩ = (seamAssemble G A i).filter (fun e => Incident G e v.val) := by
    ext e
    simp only [mem_map,mem_filter,Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨f,⟨hf,hi⟩,rfl⟩
      exact ⟨(seamAssemble_mem G A i c f).2 hf,(seamFiber_incident G c f v).1 hi⟩
    · rintro ⟨hm,hi⟩
      let f : SeamFiberE G c := ⟨e,(seamIncident_label G hi).trans v.property⟩
      exact ⟨f,⟨(seamAssemble_mem G A i c f).1 hm,(seamFiber_incident G c f v).2 hi⟩,rfl⟩
  exact (congrArg Finset.card he).symm.trans (by simp)

omit [Fintype V] in
theorem seamAssemble_hits (G : CubicMultiGraph V E) {n : ℕ}
    (A : ∀ c : seamComponent G, Fin n → Finset (SeamFiberE G c))
    (c : seamComponent G) (e : SeamFiberE G c) :
    hits (seamAssemble G A) e.val = hits (A c) e := by
  classical
  unfold hits
  congr 1
  ext i
  simp [seamAssemble_mem G A i c e]

omit [Fintype V] in
theorem seamAssemble_front_hits (G : CubicMultiGraph V E)
    (A : ∀ c : seamComponent G, Fin 6 → Finset (SeamFiberE G c))
    (c : seamComponent G) (e : SeamFiberE G c) :
    hits (front (seamAssemble G A)) e.val = hits (front (A c)) e := by
  classical
  unfold hits
  congr 1
  ext i
  change (i∈univ.filter (fun j => e.val∈seamAssemble G A (Fin.castLE (by decide) j))) ↔
    (i∈univ.filter (fun j => e∈A c (Fin.castLE (by decide) j)))
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(seamAssemble_mem G A _ c e).1 (mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_univ _,(seamAssemble_mem G A _ c e).2 (mem_filter.mp h).2⟩⟩

omit [Fintype V] in
theorem seamComponents_assemble (G : CubicMultiGraph V E)
    (h : ∀ c : seamComponent G, AlternatingSeamCover (seamFiberGraph G c)) :
    AlternatingSeamCover G := by
  classical
  choose M C hm hc using h
  refine ⟨seamAssemble G M,seamAssemble G C,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i v
    let c := seamLabel G v
    let u : SeamFiberV G c := ⟨v,rfl⟩
    rw [seamAssemble_card_incident G M i c u]
    exact (hm c).1 i u
  · intro e
    let c := seamLabel G (G.src e)
    let f : SeamFiberE G c := ⟨e,rfl⟩
    change hits (seamAssemble G M) f.val = 2
    rw [seamAssemble_hits G M c f]
    exact (hm c).2 f
  · intro i v
    let c := seamLabel G v
    let u : SeamFiberV G c := ⟨v,rfl⟩
    rw [seamAssemble_card_incident G C i c u]
    exact (hc c).1 i u
  · intro e
    let c := seamLabel G (G.src e)
    let f : SeamFiberE G c := ⟨e,rfl⟩
    change rule (hits (front (seamAssemble G M)) f.val) (hits (seamAssemble G C) f.val)
    rw [seamAssemble_front_hits G M c f,seamAssemble_hits G C c f]
    exact (hc c).2 f

def ConnectedSeamLaw : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → SeamConnected G → AlternatingSeamCover G

theorem seamLaw_connected_iff : SeamLaw.{u,v} ↔ ConnectedSeamLaw.{u,v} := by
  constructor
  · intro h V E _ _ _ _ G hb _
    exact h V E G hb
  · intro h V E _ _ _ _ G hb
    apply seamComponents_assemble
    intro c
    exact h _ _ _ (seamFiber_bridgeless G hb c) (seamFiber_connected G c)


theorem seamSmall_classOne (G : CubicMultiGraph V E) (hn : Fintype.card V ≤ 2) :
    ClassOne G := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨a⟩ := hV
    have hcard : (univ.filter (fun e : E => Incident G e a)).card = 3 := G.degree a
    obtain ⟨e,he⟩ : ∃ e, e ∈ univ.filter (fun e => Incident G e a) :=
      card_pos.mp (by omega)
    obtain ⟨f,hf⟩ : ∃ f, f ∈ (univ.filter (fun e => Incident G e a)).erase e := by
      apply card_pos.mp
      rw [card_erase_of_mem he,hcard]
      decide
    have hne : f≠e := (mem_erase.mp hf).1
    have allinc (g : E) (v : V) : Incident G g v := by
      by_contra h
      have h1 : G.src g≠v := fun hh=>h (Or.inl hh)
      have h2 : G.tgt g≠v := fun hh=>h (Or.inr hh)
      have h3 := G.loopless g
      have hs : ({G.src g,G.tgt g,v}:Finset V).card=3 := by simp [h1,h2,h3]
      have hl := card_le_card (subset_univ ({G.src g,G.tgt g,v}:Finset V))
      rw [card_univ] at hl
      omega
    refine ⟨{e},{f},?_,?_,?_⟩
    · intro v
      have hF : ({e}:Finset E).filter (fun x=>Incident G x v) = {e} := by
        ext x; simp only [mem_filter,mem_singleton]
        exact ⟨And.left,fun h=>⟨h,allinc x v⟩⟩
      rw [hF,card_singleton]
    · intro v
      have hF : ({f}:Finset E).filter (fun x=>Incident G x v) = {f} := by
        ext x; simp only [mem_filter,mem_singleton]
        exact ⟨And.left,fun h=>⟨h,allinc x v⟩⟩
      rw [hF,card_singleton]
    · exact Finset.disjoint_singleton_right.mpr (show f∉({e}:Finset E) from by simpa using hne)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact ⟨∅,∅,fun v=>isEmptyElim v,fun v=>isEmptyElim v,by simp⟩

omit [Fintype V] [DecidableEq E] in
theorem seamBridgeless_no_one (G : CubicMultiGraph V E) (hb : Bridgeless G)
    (S : Finset V) : (cutEdges G S).card ≠ 1 := by
  intro hc
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have hcross : Crosses G S e := (mem_filter.mp (show e∈cutEdges G S by simp [he])).2
  have step : ∀ v w : V, (∃ f, f≠e ∧ ((G.src f=v ∧ G.tgt f=w) ∨
      (G.tgt f=v ∧ G.src f=w))) → (v∈S ↔ w∈S) := by
    intro v w ⟨f,hf,h⟩
    have hn : f∉cutEdges G S := by simpa [he]
    have hh : ¬ Crosses G S f := fun h=>hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold Crosses at hh
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] at hh <;> tauto
  have all : ∀ w : V, Relation.ReflTransGen
      (fun v w => ∃ f, f≠e ∧ ((G.src f=v ∧ G.tgt f=w) ∨ (G.tgt f=v ∧ G.src f=w)))
      (G.src e) w → (G.src e∈S ↔ w∈S) := by
    intro w hh
    induction hh with
    | refl => rfl
    | tail _ hh ih => exact ih.trans (step _ _ hh)
  have hpath := all _ (hb e)
  unfold Crosses at hcross
  tauto


omit [DecidableEq E] in
theorem seamFiber_card_lt (G : CubicMultiGraph V E) (hc : ¬ SeamConnected G)
    (c : seamComponent G) : Fintype.card (SeamFiberV G c) < Fintype.card V := by
  classical
  apply Fintype.card_lt_of_injective_not_surjective (fun v : SeamFiberV G c => v.val) Subtype.val_injective
  intro h
  apply hc
  intro a b
  obtain ⟨a',ha⟩ := h a
  obtain ⟨b',hb⟩ := h b
  change a'.val=a at ha
  change b'.val=b at hb
  rw [← ha,← hb]
  exact (seamLabel_eq G).1 (a'.property.trans b'.property.symm)

def SimpleThreeCutSeamLaw : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → SeamConnected G → SeamSimple G →
      (∀ S : Finset V, 0 < (cutEdges G S).card → 3 ≤ (cutEdges G S).card) → AlternatingSeamCover G

def TwoCutReduction94 : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E) (S : Finset V), Bridgeless G → (cutEdges G S).card=2 →
      ∃ (V' : Type u) (E' : Type v) (_ : Fintype V') (_ : Fintype E')
        (_ : DecidableEq V') (_ : DecidableEq E'), ∃ H : CubicMultiGraph V' E',
        Fintype.card V' < Fintype.card V ∧ Bridgeless H ∧ (AlternatingSeamCover H → AlternatingSeamCover G)

theorem seamLaw_simple_threeCut (hred : TwoCutReduction94.{u,v})
    (hs : SimpleThreeCutSeamLaw.{u,v}) : SeamLaw.{u,v} := by
  classical
  have main (n : ℕ) : ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E]
      [DecidableEq V] [DecidableEq E] (G : CubicMultiGraph V E), Fintype.card V=n →
        Bridgeless G → AlternatingSeamCover G := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro V E _ _ _ _ G hn hb
      by_cases hsmall : Fintype.card V ≤ 2
      · exact classOne_implies_asc93 G (seamSmall_classOne G hsmall)
      by_cases hconn : SeamConnected G
      · by_cases ht : ∃ S : Finset V, (cutEdges G S).card=2
        · obtain ⟨S,hS⟩ := ht
          obtain ⟨V',E',fV,fE,dV,dE,H,hcard,hbr,hrecover⟩ := hred V E G S hb hS
          let _ := fV; let _ := fE; let _ := dV; let _ := dE
          apply hrecover
          exact ih (Fintype.card V') (hn ▸ hcard) V' E' H rfl hbr
        · have hcut : ∀ S : Finset V, 0 < (cutEdges G S).card → 3 ≤ (cutEdges G S).card := by
            intro S hpos
            have h1 := seamBridgeless_no_one G hb S
            have h2 : (cutEdges G S).card≠2 := fun h=>ht ⟨S,h⟩
            omega
          exact hs V E G hb hconn (seamSimple_of_largeCuts G hconn (by omega) hcut) hcut
      · apply seamComponents_assemble
        intro c
        have hlt := seamFiber_card_lt G hconn c
        exact ih _ (hn ▸ hlt) _ _ _ rfl (seamFiber_bridgeless G hb c)
  intro V E _ _ _ _ G hb
  exact main _ V E G rfl hb

end Connection94

section ThreeCutSeam94
open NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open NextRiemannChallenge.CampaignXXVIIIPhaseThree
open scoped BigOperators

def seamCapRestrict (G : CubicMultiGraph V E) (S : Finset V)
    (A : Finset E) : Finset (CapEdge G S) :=
  Finset.univ.filter fun e => e.val ∈ A

omit [Fintype V] in
theorem seamCapRestrict_mem (G : CubicMultiGraph V E) (S : Finset V)
    (A : Finset E) (e : CapEdge G S) :
    e ∈ seamCapRestrict G S A ↔ e.val ∈ A := by simp [seamCapRestrict]

omit [Fintype V] [DecidableEq E] in
theorem seamCap_incident_some (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) (e : CapEdge G S) (w : {v : V // v ∈ S}) :
    Incident (threeCutCap G S hc) e (some w) ↔ Incident G e.val w.val := by
  change (capEndpoint S (G.src e.val) = some w ∨ capEndpoint S (G.tgt e.val) = some w) ↔ _
  simp only [capEndpoint_some_iff,Incident]

omit [Fintype V] [DecidableEq E] in
theorem seamCap_some_card (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) (A : Finset (CapEdge G S)) (w : {v : V // v ∈ S}) :
    (A.filter fun e => Incident (threeCutCap G S hc) e (some w)).card =
      ((capExtendMatching G S A).filter fun e => Incident G e w.val).card := by
  unfold capExtendMatching
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext e
  simp only [Finset.mem_filter,Function.comp_apply]
  exact and_congr_right fun _ => seamCap_incident_some G S hc e w

omit [Fintype V] in
theorem seamCap_restrict_some_card (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) (A : Finset E) (w : {v : V // v ∈ S}) :
    ((seamCapRestrict G S A).filter fun e => Incident (threeCutCap G S hc) e (some w)).card =
      (A.filter fun e => Incident G e w.val).card := by
  rw [seamCap_some_card]
  have he : (capExtendMatching G S (seamCapRestrict G S A)).filter (fun e => Incident G e w.val) =
      A.filter (fun e => Incident G e w.val) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he,hi⟩
      obtain ⟨x,hx,heq⟩ := Finset.mem_map.mp he
      exact ⟨heq ▸ (seamCapRestrict_mem G S A x).mp hx,hi⟩
    · rintro ⟨he,hi⟩
      have htouch : TouchesSide G S e := by
        rcases hi with hi|hi
        · exact Or.inl (hi.symm ▸ w.property)
        · exact Or.inr (hi.symm ▸ w.property)
      exact ⟨Finset.mem_map.mpr ⟨⟨e,htouch⟩,(seamCapRestrict_mem G S A _).mpr he,rfl⟩,hi⟩
  rw [he]

omit [Fintype V] in
theorem seamCap_restrict_none_card (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) (A : Finset E) :
    ((seamCapRestrict G S A).filter fun e => Incident (threeCutCap G S hc) e none).card =
      (A ∩ cutEdges G S).card := by
  rw [← Finset.card_map (f := capEdgeEmbedding G S)]
  congr 1
  ext e
  simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_inter]
  constructor
  · rintro ⟨x,⟨hx,hi⟩,heq⟩
    exact heq ▸ ⟨(seamCapRestrict_mem G S A x).mp hx,(threeCutCap_port_incident G S hc x).mp hi⟩
  · rintro ⟨ha,hi⟩
    have ht := crosses_left_touch G S e (Finset.mem_filter.mp hi).2
    exact ⟨⟨e,ht⟩,⟨(seamCapRestrict_mem G S A _).mpr ha,(threeCutCap_port_incident G S hc _).mpr hi⟩,rfl⟩

omit [Fintype V] in
theorem even_cut_parity94 (G : CubicMultiGraph V E) (S : Finset V)
    (A : Finset E) (hA : EvenSub G A) : (A ∩ cutEdges G S).card % 2 = 0 := by
  have hs : (∑ v ∈ S, (A.filter fun e => Incident G e v).card) % 2 = 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.sum_insert hv]
      have hh := hA v
      omega
  have h := incidence_cut_count G S A
  omega

omit [Fintype V] in
theorem seamCap_restrict_bf (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) (M : Fin 6 → Finset E) (hM : BFCover G M) :
    BFCover (threeCutCap G S hc) (fun i => seamCapRestrict G S (M i)) := by
  constructor
  · intro i w
    cases w with
    | none =>
      rw [seamCap_restrict_none_card]
      exact bfCover_threeCut_one_port G S M hM hc i
    | some w =>
      rw [seamCap_restrict_some_card]
      exact hM.1 i w.val
  · intro e
    simpa only [seamCapRestrict_mem] using hM.2 e.val

omit [Fintype E] in
theorem seam_hits_congr94 {F : Type*} [DecidableEq F] {n : ℕ}
    (A : Fin n → Finset E) (B : Fin n → Finset F) (e : E) (f : F)
    (h : ∀ i, e ∈ A i ↔ f ∈ B i) : hits A e = hits B f := by
  unfold hits
  congr 1
  ext i
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h i

omit [Fintype V] in
theorem seamCap_restrict_extends (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) (M : Fin 6 → Finset E) (C : Fin 3 → Finset E)
    (hC : Extends G M C) :
    Extends (threeCutCap G S hc) (fun i => seamCapRestrict G S (M i))
      (fun i => seamCapRestrict G S (C i)) := by
  constructor
  · intro i w
    cases w with
    | none =>
      rw [seamCap_restrict_none_card]
      exact even_cut_parity94 G S (C i) (hC.1 i)
    | some w =>
      rw [seamCap_restrict_some_card]
      exact hC.1 i w.val
  · intro e
    have h1 := seam_hits_congr94 (front (fun i => seamCapRestrict G S (M i))) (front M) e e.val
      (fun i => seamCapRestrict_mem G S _ e)
    have h2 := seam_hits_congr94 (fun i => seamCapRestrict G S (C i)) C e e.val
      (fun i => seamCapRestrict_mem G S _ e)
    change rule _ _
    rw [h1,h2]
    exact hC.2 e.val


def SameThreePorts (G : CubicMultiGraph V E) (S : Finset V) {n : ℕ}
    (A : Fin n → Finset (CapEdge G S)) (B : Fin n → Finset (CapEdge G (Finset.univ \ S))) : Prop :=
  ∀ i e (he : Crosses G S e), (⟨e,crosses_left_touch G S e he⟩ : CapEdge G S) ∈ A i ↔
    (⟨e,crosses_right_touch G S e he⟩ : CapEdge G (Finset.univ \ S)) ∈ B i

def seamCapGlue (G : CubicMultiGraph V E) (S : Finset V) {n : ℕ}
    (A : Fin n → Finset (CapEdge G S)) (B : Fin n → Finset (CapEdge G (Finset.univ \ S))) :
    Fin n → Finset E := fun i => capExtendMatching G S (A i) ∪ capExtendMatching G _ (B i)

omit [DecidableEq E] in
theorem seamTwoTouch_crosses (G : CubicMultiGraph V E) (S : Finset V) (e : E)
    (hl : TouchesSide G S e) (hr : TouchesSide G (Finset.univ \ S) e) : Crosses G S e := by
  unfold TouchesSide at hl hr
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and] at hr
  unfold Crosses
  tauto

theorem seamCapGlue_left (G : CubicMultiGraph V E) (S : Finset V) {n : ℕ}
    (A : Fin n → Finset (CapEdge G S)) (B : Fin n → Finset (CapEdge G (Finset.univ \ S)))
    (h : SameThreePorts G S A B) (i : Fin n) (e : CapEdge G S) :
    e.val ∈ seamCapGlue G S A B i ↔ e ∈ A i := by
  unfold seamCapGlue
  rw [Finset.mem_union,capExtendMatching_mem]
  constructor
  · rintro (he|he)
    · exact he
    · obtain ⟨r,hr,heq⟩ := Finset.mem_map.mp he
      have hr' : TouchesSide G (Finset.univ \ S) e.val := heq ▸ r.property
      have hx := seamTwoTouch_crosses G S e.val e.property hr'
      exact (h i e.val hx).mpr (by have hh : r = ⟨e.val,crosses_right_touch G S _ hx⟩ := Subtype.ext heq; rwa [← hh])
  · exact Or.inl

theorem seamCapGlue_right (G : CubicMultiGraph V E) (S : Finset V) {n : ℕ}
    (A : Fin n → Finset (CapEdge G S)) (B : Fin n → Finset (CapEdge G (Finset.univ \ S)))
    (h : SameThreePorts G S A B) (i : Fin n) (e : CapEdge G (Finset.univ \ S)) :
    e.val ∈ seamCapGlue G S A B i ↔ e ∈ B i := by
  unfold seamCapGlue
  rw [Finset.mem_union,capExtendMatching_mem]
  constructor
  · rintro (he|he)
    · obtain ⟨l,hl,heq⟩ := Finset.mem_map.mp he
      have hl' : TouchesSide G S e.val := heq ▸ l.property
      have hx := seamTwoTouch_crosses G S e.val hl' e.property
      exact (h i e.val hx).mp (by have hh : l = ⟨e.val,crosses_left_touch G S _ hx⟩ := Subtype.ext heq; rwa [← hh])
    · exact he
  · exact Or.inr

theorem seamCapGlue_restrict (G : CubicMultiGraph V E) (S : Finset V) {n : ℕ}
    (A : Fin n → Finset (CapEdge G S)) (B : Fin n → Finset (CapEdge G (Finset.univ \ S)))
    (h : SameThreePorts G S A B) (i : Fin n) :
    seamCapRestrict G S (seamCapGlue G S A B i) = A i ∧
      seamCapRestrict G (Finset.univ \ S) (seamCapGlue G S A B i) = B i := by
  constructor <;> ext e
  · exact (seamCapRestrict_mem G S _ e).trans (seamCapGlue_left G S A B h i e)
  · exact (seamCapRestrict_mem G _ _ e).trans (seamCapGlue_right G S A B h i e)

theorem seam_threeCut_iff (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) :
    AlternatingSeamCover G ↔
      ∃ (M : Fin 6 → Finset (CapEdge G S)) (C : Fin 3 → Finset (CapEdge G S))
        (N : Fin 6 → Finset (CapEdge G (Finset.univ \ S)))
        (D : Fin 3 → Finset (CapEdge G (Finset.univ \ S))),
        BFCover (threeCutCap G S hc) M ∧ Extends (threeCutCap G S hc) M C ∧
        BFCover (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) N ∧
        Extends (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) N D ∧
        SameThreePorts G S M N ∧ SameThreePorts G S C D := by
  have hc' : (cutEdges G (Finset.univ \ S)).card = 3 := by rwa [cutEdges_complement]
  constructor
  · rintro ⟨M,C,hM,hC⟩
    refine ⟨fun i => seamCapRestrict G S (M i),fun i => seamCapRestrict G S (C i),
      fun i => seamCapRestrict G _ (M i),fun i => seamCapRestrict G _ (C i),
      seamCap_restrict_bf G S hc M hM,seamCap_restrict_extends G S hc M C hC,
      seamCap_restrict_bf G _ hc' M hM,seamCap_restrict_extends G _ hc' M C hC,?_,?_⟩
    · intro i e he; simp only [seamCapRestrict_mem]
    · intro i e he; simp only [seamCapRestrict_mem]
  · rintro ⟨M,C,N,D,hM,hC,hN,hD,hm,hcD⟩
    let P := seamCapGlue G S M N
    let Q := seamCapGlue G S C D
    have hp (i : Fin 6) := seamCapGlue_restrict G S M N hm i
    have hq (i : Fin 3) := seamCapGlue_restrict G S C D hcD i
    refine ⟨P,Q,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro i v
      by_cases hv : v ∈ S
      · rw [← seamCap_restrict_some_card G S hc (P i) ⟨v,hv⟩,(hp i).1]
        exact hM.1 i (some ⟨v,hv⟩)
      · have hv' : v ∈ Finset.univ \ S := by simp [hv]
        rw [← seamCap_restrict_some_card G _ hc' (P i) ⟨v,hv'⟩,(hp i).2]
        exact hN.1 i (some ⟨v,hv'⟩)
    · intro e
      by_cases he : TouchesSide G S e
      · have hh (i : Fin 6) : e ∈ P i ↔ (⟨e,he⟩ : CapEdge G S) ∈ M i := seamCapGlue_left G S M N hm i ⟨e,he⟩
        simpa only [hh] using hM.2 (⟨e,he⟩ : CapEdge G S)
      · have he' : TouchesSide G (Finset.univ \ S) e := by
          unfold TouchesSide at *
          simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
          tauto
        have hh (i : Fin 6) : e ∈ P i ↔ (⟨e,he'⟩ : CapEdge G _) ∈ N i := seamCapGlue_right G S M N hm i ⟨e,he'⟩
        simpa only [hh] using hN.2 (⟨e,he'⟩ : CapEdge G _)
    · intro i v
      by_cases hv : v ∈ S
      · rw [← seamCap_restrict_some_card G S hc (Q i) ⟨v,hv⟩,(hq i).1]
        exact hC.1 i (some ⟨v,hv⟩)
      · have hv' : v ∈ Finset.univ \ S := by simp [hv]
        rw [← seamCap_restrict_some_card G _ hc' (Q i) ⟨v,hv'⟩,(hq i).2]
        exact hD.1 i (some ⟨v,hv'⟩)
    · intro e
      by_cases he : TouchesSide G S e
      · have hh (i : Fin 6) : e ∈ P i ↔ (⟨e,he⟩ : CapEdge G S) ∈ M i := seamCapGlue_left G S M N hm i ⟨e,he⟩
        have hh' (i : Fin 3) : e ∈ Q i ↔ (⟨e,he⟩ : CapEdge G S) ∈ C i := seamCapGlue_left G S C D hcD i ⟨e,he⟩
        change rule (hits (front P) e) (hits Q e)
        rw [seam_hits_congr94 (front P) (front M) e ⟨e,he⟩ (fun i => hh _),
          seam_hits_congr94 Q C e ⟨e,he⟩ hh']
        exact hC.2 _
      · have he' : TouchesSide G (Finset.univ \ S) e := by
          unfold TouchesSide at *
          simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
          tauto
        have hh (i : Fin 6) : e ∈ P i ↔ (⟨e,he'⟩ : CapEdge G _) ∈ N i := seamCapGlue_right G S M N hm i ⟨e,he'⟩
        have hh' (i : Fin 3) : e ∈ Q i ↔ (⟨e,he'⟩ : CapEdge G _) ∈ D i := seamCapGlue_right G S C D hcD i ⟨e,he'⟩
        change rule (hits (front P) e) (hits Q e)
        rw [seam_hits_congr94 (front P) (front N) e ⟨e,he'⟩ (fun i => hh _),
          seam_hits_congr94 Q D e ⟨e,he'⟩ hh']
        exact hD.2 _

end ThreeCutSeam94

section TaitCapSeam94

omit [Fintype V] [DecidableEq E] in
theorem seamTait_color_count (G : CubicMultiGraph V E) (c : E → Fin 3) (hc : StarTait G c)
    (A : Finset (Fin 3)) (v : V) :
    ((Finset.univ.filter fun e => c e ∈ A).filter fun e => Incident G e v).card = A.card := by
  classical
  have hcount : ((Finset.univ.filter fun e => c e ∈ A).filter fun e => Incident G e v) =
      (Finset.univ.filter fun e => Incident G e v).filter (fun e => c e ∈ A) := by
    ext e; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact and_comm
  rw [hcount,Finset.card_filter]
  let S := Finset.univ.filter fun e => Incident G e v
  change (∑ e ∈ S, if c e ∈ A then 1 else 0) = A.card
  calc
    _ = ∑ j : Fin 3, ∑ e ∈ S.filter (fun e => c e = j), (if c e ∈ A then 1 else 0) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = ∑ j : Fin 3, if j ∈ A then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨e,he⟩ := Finset.card_eq_one.mp (hc v j)
      have hS : S.filter (fun e => c e = j) = {e} := by
        simpa [S,Finset.filter_filter] using he
      have hj : c e = j := (Finset.mem_filter.mp (show e ∈ S.filter (fun e => c e = j) from by rw [hS]; simp)).2
      rw [hS,Finset.sum_singleton,hj]
    _ = A.card := by
      rw [← Finset.card_filter]
      congr 1
      ext j; simp

theorem seam_tait_opposite_cap (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3)
    (ht : ∃ c, StarTait (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) c) :
    AlternatingSeamCover G ↔ AlternatingSeamCover (threeCutCap G S hc) := by
  classical
  let R := Finset.univ \ S
  have hc' : (cutEdges G R).card = 3 := by simp only [R,cutEdges_complement,hc]
  let Lg := threeCutCap G S hc
  let Rg := threeCutCap G R hc'
  constructor
  · rintro ⟨M,C,hM,hC⟩
    exact ⟨_,_,seamCap_restrict_bf G S hc M hM,seamCap_restrict_extends G S hc M C hC⟩
  · rintro ⟨M,C,hM,hC⟩
    obtain ⟨c,hcT⟩ := ht
    have hport (j : Fin 3) : ∃ e : CapEdge G R,
        Incident Rg e none ∧ c e = j ∧ ∀ f : CapEdge G R, Incident Rg f none → c f = j → f = e := by
      obtain ⟨e,he⟩ := Finset.card_eq_one.mp (hcT none j)
      have hem : e ∈ Finset.univ.filter (fun e => Incident Rg e none ∧ c e = j) := by rw [he]; simp
      obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp hem).2
      refine ⟨e,hi,hj,fun f hf hj' => ?_⟩
      have hfm : f ∈ Finset.univ.filter (fun e => Incident Rg e none ∧ c e = j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf,hj'⟩
      rw [he] at hfm
      exact Finset.mem_singleton.mp hfm
    choose p hp hcP hu using hport
    have hx (j : Fin 3) : Crosses G S (p j).val := by
      have h := (threeCutCap_port_incident G R hc' (p j)).mp (hp j)
      rw [show cutEdges G R = cutEdges G S from cutEdges_complement G S] at h
      exact (Finset.mem_filter.mp h).2
    let l : Fin 3 → CapEdge G S := fun j => ⟨(p j).val,crosses_left_touch G S _ (hx j)⟩
    have hleft (j : Fin 3) : Incident Lg (l j) none :=
      (threeCutCap_port_incident G S hc _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx j⟩)
    have hsurj (e : CapEdge G S) (he : Incident Lg e none) : ∃ j, l j = e := by
      have he' := (Finset.mem_filter.mp ((threeCutCap_port_incident G S hc _).mp he)).2
      let r : CapEdge G R := ⟨e.val,crosses_right_touch G S _ he'⟩
      have hr : Incident Rg r none := by
        apply (threeCutCap_port_incident G R hc' _).mpr
        rw [show cutEdges G R = cutEdges G S from cutEdges_complement G S]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩
      have hpr := hu (c r) r hr rfl
      exact ⟨c r,Subtype.ext (congrArg (fun x : CapEdge G R => x.val) hpr.symm)⟩
    have hinj : Function.Injective l := by
      intro j k hjk
      have h : p j = p k := Subtype.ext (congrArg (fun x : CapEdge G S => x.val) hjk)
      rw [← hcP j,← hcP k,h]
    let S0 : Finset (CapEdge G S) := Finset.univ.filter fun e => Incident Lg e none
    let le : Fin 3 ↪ CapEdge G S := ⟨l,hinj⟩
    have hmap : Finset.univ.map le = S0 := by
      ext e
      simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter,S0]
      constructor
      · rintro ⟨j,rfl⟩; exact hleft j
      · intro h; exact hsurj e h
    let lift (A : Finset (CapEdge G S)) : Finset (CapEdge G R) :=
      Finset.univ.filter fun e => l (c e) ∈ A
    have hcard (A : Finset (CapEdge G S)) (v : CapVertex R) :
        ((lift A).filter fun e => Incident Rg e v).card =
          (A.filter fun e => Incident Lg e none).card := by
      let B : Finset (Fin 3) := Finset.univ.filter fun j => l j ∈ A
      have he : lift A = Finset.univ.filter fun e => c e ∈ B := by
        ext e; simp [lift,B]
      rw [he,seamTait_color_count Rg c hcT B v,← Finset.card_map (f := le)]
      congr 1
      have hmap' : B.map le = (Finset.univ.map le).filter fun e => e ∈ A := by
        rw [Finset.filter_map]
        rfl
      rw [hmap',hmap]
      ext e; simp only [S0,Finset.mem_filter,Finset.mem_univ,true_and]; exact and_comm
    let N : Fin 6 → Finset (CapEdge G R) := fun i => lift (M i)
    let D : Fin 3 → Finset (CapEdge G R) := fun i => lift (C i)
    have hN : BFCover Rg N := by
      constructor
      · intro i v
        rw [show N i = lift (M i) from rfl,hcard]
        exact hM.1 i none
      · intro e
        simpa only [N,lift,Finset.mem_filter,Finset.mem_univ,true_and] using hM.2 (l (c e))
    have hD : Extends Rg N D := by
      constructor
      · intro i v
        rw [show D i = lift (C i) from rfl,hcard]
        exact hC.1 i none
      · intro e
        rw [seam_hits_congr94 (front N) (front M) e (l (c e)) (fun i => by simp [N,lift,front]),
          seam_hits_congr94 D C e (l (c e)) (fun i => by simp [D,lift])]
        exact hC.2 _
    have hcompat (e : E) (he : Crosses G S e) :
        l (c ⟨e,crosses_right_touch G S e he⟩) = ⟨e,crosses_left_touch G S e he⟩ := by
      let r : CapEdge G R := ⟨e,crosses_right_touch G S _ he⟩
      have hr : Incident Rg r none := by
        apply (threeCutCap_port_incident G R hc' _).mpr
        rw [show cutEdges G R = cutEdges G S from cutEdges_complement G S]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      exact Subtype.ext (congrArg (fun x : CapEdge G R => x.val) (hu (c r) r hr rfl).symm)
    apply (seam_threeCut_iff G S hc).mpr
    refine ⟨M,C,N,D,hM,hC,hN,hD,?_,?_⟩
    · intro i e he
      simp only [N,lift,Finset.mem_filter,Finset.mem_univ,true_and,hcompat e he]
    · intro i e he
      simp only [D,lift,Finset.mem_filter,Finset.mem_univ,true_and,hcompat e he]

end TaitCapSeam94

section FixedPortMismatch94

def seamK4Src94 : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def seamK4Tgt94 : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

def seamK4Graph94 : CubicMultiGraph (Fin 4) (Fin 6) where
  src := seamK4Src94
  tgt := seamK4Tgt94
  loopless := by decide
  degree := by decide

def seamK4Matching94a : Fin 6 → Finset (Fin 6) :=
  ![{0,5},{1,4},{2,3},{0,5},{1,4},{2,3}]

def seamK4Matching94b : Fin 6 → Finset (Fin 6) :=
  ![{0,5},{0,5},{1,4},{1,4},{2,3},{2,3}]

def seamK4Rows94a : Fin 3 → Finset (Fin 6) :=
  ![∅,{1,2,3,4},{0,2,3,5}]

def seamK4Rows94b : Fin 3 → Finset (Fin 6) :=
  ![∅,∅,{1,2,3,4}]

theorem seamK4FixedA94 :
    BFCover seamK4Graph94 seamK4Matching94a ∧ Extends seamK4Graph94 seamK4Matching94a seamK4Rows94a := by
  unfold BFCover IsPerfectMatching Extends EvenSub rule hits
  decide

theorem seamK4FixedB94 :
    BFCover seamK4Graph94 seamK4Matching94b ∧ Extends seamK4Graph94 seamK4Matching94b seamK4Rows94b := by
  unfold BFCover IsPerfectMatching Extends EvenSub rule hits
  decide

theorem seamK4Tait94 : ∃ c, StarTait seamK4Graph94 c := by
  refine ⟨![0,1,2,2,1,0],?_⟩
  unfold StarTait
  decide

theorem seamK4PortMismatch94 :
    Incident seamK4Graph94 0 0 ∧ hits (front seamK4Matching94a) 0 = 1 ∧
      hits (front seamK4Matching94b) 0 = 2 ∧
      hits seamK4Rows94a 0 = 1 ∧ hits seamK4Rows94b 0 = 0 := by decide

end FixedPortMismatch94

theorem seamK4_cap_contraction94 (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3)
    (I : SeamIso seamK4Graph94 (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement]))) :
    AlternatingSeamCover G ↔ AlternatingSeamCover (threeCutCap G S hc) := by
  obtain ⟨c,hcT⟩ := seamK4Tait94
  apply seam_tait_opposite_cap G S hc
  refine ⟨fun e => c (I.edge.symm e),?_⟩
  intro v j
  obtain ⟨v,rfl⟩ := I.vertex.surjective v
  let A := Finset.univ.filter fun e => c e = j
  have he : Finset.univ.filter (fun e => c (I.edge.symm e) = j) = A.map I.edge.toEmbedding := by
    ext e
    obtain ⟨e,rfl⟩ := I.edge.surjective e
    simp [A]
  have hcomm : (Finset.univ.filter fun e =>
      Incident (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) e (I.vertex v) ∧
        c (I.edge.symm e) = j) =
      (Finset.univ.filter fun e => c (I.edge.symm e) = j).filter (fun e =>
        Incident (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) e (I.vertex v)) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  rw [hcomm,he,seam_map_card I A v]
  simpa [A,Finset.filter_filter,and_comm] using hcT v j

section TriangleExpansion94
universe u' v'
variable {V' : Type u'} {E' : Type v'} [Fintype E'] [DecidableEq V'] [DecidableEq E']

/-- Triangle expansion is certified by its two actual cubic caps: the
contracted graph and a tetrahedron. Incidence isomorphisms ignore edge orientation. -/
def SeamTriangleExpansion94 (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E')
    [Fintype V'] : Prop :=
  ∃ S : Finset V', ∃ hc : (cutEdges H S).card = 3,
    Nonempty (SeamIso G (threeCutCap H S hc)) ∧
    Nonempty (SeamIso seamK4Graph94 (threeCutCap H (Finset.univ \ S) (by rwa [cutEdges_complement])))

omit [Fintype V] in
theorem seam_triangle_expansion_iff94 (G : CubicMultiGraph V E)
    (H : CubicMultiGraph V' E') [Fintype V']
    (h : SeamTriangleExpansion94 G H) : AlternatingSeamCover H ↔ AlternatingSeamCover G := by
  obtain ⟨S,hc,⟨I⟩,⟨K⟩⟩ := h
  exact (seamK4_cap_contraction94 H S hc K).trans (alternating_seam_iso I).symm

end TriangleExpansion94

omit [Fintype V] in
theorem seam_taitColoring_starTait94 (G : CubicMultiGraph V E) (c : E → Fin 3)
    (h : TaitColoring G c) : StarTait G c := by
  intro v j
  let S := Finset.univ.filter fun e => Incident G e v
  have hi : Set.InjOn c (S : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact h v e f (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 hne hef
  have hall : S.image c = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hi]
    rw [show S.card = 3 from G.degree v]
    decide
  have hj : j ∈ S.image c := by rw [hall]; exact Finset.mem_univ _
  obtain ⟨e,he,hce⟩ := Finset.mem_image.mp hj
  have hstar : (Finset.univ.filter fun f => Incident G f v ∧ c f = j) = {e} := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨hf,hcf⟩
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩) he (hcf.trans hce.symm)
    · rintro rfl
      exact ⟨(Finset.mem_filter.mp he).2,hce⟩
  rw [hstar]; simp

theorem seam_taitColorable_opposite_cap94 (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3)
    (h : TaitColorable (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement]))) :
    AlternatingSeamCover G ↔ AlternatingSeamCover (threeCutCap G S hc) := by
  obtain ⟨c,hcT⟩ := h
  exact seam_tait_opposite_cap G S hc ⟨c,seam_taitColoring_starTait94 _ c hcT⟩

omit [Fintype E] in
theorem seam_hits_perm94 {n : ℕ} (A : Fin n → Finset E) (e : E)
    (p : Equiv.Perm (Fin n)) : hits (fun i => A (p i)) e = hits A e := by
  unfold hits
  have he : (Finset.univ.filter fun i => e ∈ A (p i)).map p.toEmbedding =
      Finset.univ.filter (fun i => e ∈ A i) := by
    ext j
    obtain ⟨i,rfl⟩ := p.surjective j
    simp
  rw [← he,Finset.card_map]

theorem seamK4FixedPortNoAlignment94 (p q : Equiv.Perm (Fin 3)) :
    ¬ (∀ i, (0 : Fin 6) ∈ front seamK4Matching94a (p i) ↔
      (0 : Fin 6) ∈ front seamK4Matching94b (q i)) := by
  intro h
  have he := seam_hits_congr94
    (fun i => front seamK4Matching94a (p i))
    (fun i => front seamK4Matching94b (q i)) 0 0 h
  rw [seam_hits_perm94,seam_hits_perm94] at he
  obtain ⟨_,ha,hb,_,_⟩ := seamK4PortMismatch94
  omega

section Splice94
open Finset

/-- A patch has three ports in order. The cut edge at position zero
survives unchanged; the other two will replace a deleted cubic vertex. -/
structure Patch94 (G : CubicMultiGraph V E) where
  side : Finset V
  port : Fin 3 ≃ ↥(cutEdges G side)

variable {G : CubicMultiGraph V E}
abbrev Patch94.Vert (A : Patch94 G) := ↥A.side
abbrev Patch94.IntE (A : Patch94 G) := ↥(insideEdges G A.side)

def Patch94.tip (A : Patch94 G) (i : Fin 3) : A.Vert :=
  portInside G A.side (A.port i).val (mem_filter.mp (A.port i).property).2

def Patch94.src (A : Patch94 G) (e : A.IntE) : A.Vert :=
  ⟨G.src e.val,(insideEndpoints G A.side e).1⟩
def Patch94.dst (A : Patch94 G) (e : A.IntE) : A.Vert :=
  ⟨G.tgt e.val,(insideEndpoints G A.side e).2⟩

omit [Fintype E] [DecidableEq E] in
theorem sum_sub94 (B : Finset E) (f : E → ℕ) :
    ∑ i : ↥B, f i.val = ∑ i ∈ B, f i := by
  exact Finset.sum_attach B f

omit [Fintype V] in
theorem patch_sum94 (A : Patch94 G) (f : E → ℕ)
    (hf : ∀ e, ¬ TouchesSide G A.side e → f e = 0) :
    ∑ e, f e = (∑ e : A.IntE, f e.val) + ∑ i, f (A.port i).val := by
  have hs : ∑ i, f (A.port i).val = ∑ i : ↥(cutEdges G A.side), f i.val :=
    Equiv.sum_comp A.port (fun i => f i.val)
  have hd : Disjoint (insideEdges G A.side) (cutEdges G A.side) := by
    exact disjoint_left.mpr fun e hi he => port_not_inside G A.side e (mem_filter.mp he).2 hi
  rw [hs,sum_sub94,sum_sub94,← sum_union hd]
  symm
  apply sum_subset (subset_univ _)
  intro e _ hn
  apply hf
  intro ht
  apply hn
  rcases touches_inside_or_cross G A.side e ht with h|h
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

omit [Fintype V] in
theorem patch_inc94 (A : Patch94 G) (x : A.Vert) (f : E → ℕ) :
    (∑ e, if Incident G e x.val then f e else 0) =
    (∑ e : A.IntE, if A.src e = x ∨ A.dst e = x then f e.val else 0) +
      ∑ i, if A.tip i = x then f (A.port i).val else 0 := by
  rw [patch_sum94 A]
  · congr 1
    · apply sum_congr rfl
      intro e _
      simp only [Subtype.ext_iff,Patch94.src,Patch94.dst,Incident]
    · apply sum_congr rfl
      intro i _
      simp only [Patch94.tip,portInside_eq_iff]
  · intro e hn
    apply ite_eq_right
    rintro (h|h)
    · exact hn (Or.inl (h.symm ▸ x.property))
    · exact hn (Or.inr (h.symm ▸ x.property))

abbrev JoinV94 (A B : Patch94 G) := A.Vert ⊕ B.Vert
abbrev JoinE94 (A B : Patch94 G) := A.IntE ⊕ B.IntE ⊕ Fin 3
def jsrc94 (A B : Patch94 G) : JoinE94 A B → JoinV94 A B
  | .inl e => .inl (A.src e)
  | .inr (.inl e) => .inr (B.src e)
  | .inr (.inr i) => .inl (A.tip i)
def jdst94 (A B : Patch94 G) : JoinE94 A B → JoinV94 A B
  | .inl e => .inl (A.dst e)
  | .inr (.inl e) => .inr (B.dst e)
  | .inr (.inr i) => .inr (B.tip i)

abbrev link94 {A B : Patch94 G} (i : Fin 3) : JoinE94 A B := .inr (.inr i)

def join94 (A B : Patch94 G) : CubicMultiGraph (JoinV94 A B) (JoinE94 A B) where
  src := jsrc94 A B
  tgt := jdst94 A B
  loopless := by
    rintro (e|e|i)
    · exact fun h => G.loopless e.val (congrArg Subtype.val (Sum.inl.inj h))
    · exact fun h => G.loopless e.val (congrArg Subtype.val (Sum.inr.inj h))
    · simp [jsrc94,jdst94]
  degree := by
    rintro (x|x)
    · have h := (patch_inc94 A x (fun _ => 1)).symm
      rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
      simp only [jsrc94,jdst94,Sum.inl.injEq,reduceCtorEq,or_false,ite_false,sum_const_zero,zero_add]
      exact h.trans (by rw [← card_filter];exact G.degree _)
    · have h := (patch_inc94 B x (fun _ => 1)).symm
      rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
      simp only [jsrc94,jdst94,Sum.inr.injEq,reduceCtorEq,or_false,false_or,ite_false,sum_const_zero,zero_add]
      exact h.trans (by rw [← card_filter];exact G.degree _)

def delta94 (a b : Bool) : ℕ := if a = b then 0 else 1

omit [Fintype V] [DecidableEq E] in
theorem cut_weight94 (H : CubicMultiGraph V E) (S : Finset V) :
    (cutEdges H S).card = ∑ e, delta94 (decide (H.src e ∈ S)) (decide (H.tgt e ∈ S)) := by
  rw [cutEdges,card_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : H.src e ∈ S <;> by_cases k : H.tgt e ∈ S <;> simp [delta94,Crosses,h,k]

def inner94 (A : Patch94 G) (f : A.Vert → Bool) :=
  ∑ e : A.IntE, delta94 (f (A.src e)) (f (A.dst e))

theorem patch_bound94 (A : Patch94 G) (hb : Bridgeless G) (f : A.Vert → Bool) (b : Bool) :
    inner94 A f + (∑ i, delta94 (f (A.tip i)) b) ≠ 1 := by
  let g := fun x => if h : x ∈ A.side then f ⟨x,h⟩ else b
  let S := univ.filter fun x => g x = true
  have hS : ∀ x, decide (x ∈ S) = g x := by intro x; simp [S]
  have h : (cutEdges G S).card ≠ 1 := by
    intro he
    obtain ⟨e,he⟩ := card_eq_one.mp he
    exact cut_singleton_not_bridgeless G S e he hb
  rw [cut_weight94] at h
  simp_rw [hS] at h
  rw [patch_sum94 A] at h
  · convert h using 2
    · unfold inner94
      apply sum_congr rfl
      intro e _
      simp [g,Patch94.src,Patch94.dst,(insideEndpoints G A.side e).1,(insideEndpoints G A.side e).2]
    · apply sum_congr rfl
      intro i _
      have hc : Crosses G A.side (A.port i).val := (mem_filter.mp (A.port i).property).2
      rcases hc with ⟨hs,ht⟩|⟨ht,hs⟩
      · simp [g,Patch94.tip,portInside,hs,ht]
      · simp [g,Patch94.tip,portInside,hs,ht,delta94,eq_comm]
  · intro e hn
    simp only [TouchesSide,not_or] at hn
    simp [g,hn.1,hn.2,delta94]

theorem port_arithmetic94 (p q : Fin 3 → Bool) (m n : ℕ)
    (hp : ∀ b : Bool, m + (∑ i, delta94 (p i) b) ≠ 1)
    (hq : ∀ b : Bool, n + (∑ i, delta94 (q i) b) ≠ 1) :
    m + (n + ∑ i, delta94 (p i) (q i)) ≠ 1 := by
  by_cases hm : 1 < m
  · omega
  by_cases hn : 1 < n
  · omega
  have aux : ∀ (a b : Fin 2) (x y : Fin 3 → Bool),
      (∀ t, a.val + (∑ i, delta94 (x i) t) ≠ 1) →
      (∀ t, b.val + (∑ i, delta94 (y i) t) ≠ 1) →
      a.val + (b.val + ∑ i, delta94 (x i) (y i)) ≠ 1 := by decide +kernel
  exact aux ⟨m,by omega⟩ ⟨n,by omega⟩ p q hp hq

theorem join_bridgeless94 (A B : Patch94 G) (hb : Bridgeless G) :
    Bridgeless (join94 A B) := by
  apply no_one_bridgeless94
  intro S
  let f := fun x : A.Vert => decide (Sum.inl x ∈ S)
  let g := fun x : B.Vert => decide (Sum.inr x ∈ S)
  rw [cut_weight94,Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact port_arithmetic94 (fun i => f (A.tip i)) (fun i => g (B.tip i))
    (inner94 A f) (inner94 B g) (patch_bound94 A hb f) (patch_bound94 B hb g)

def left94 (A B : Patch94 G) : Finset (JoinV94 A B) :=
  univ.filter fun v => Sum.isLeft v

omit [Fintype V] in
theorem link_cut94 (A B : Patch94 G) :
    cutEdges (join94 A B) (left94 A B) = univ.image (link94 (A:=A) (B:=B)) := by
  ext e
  rw [cutEdges,mem_filter]
  rcases e with e|e|i <;> simp [Crosses,left94,join94,jsrc94,jdst94,link94]

omit [Fintype V] in
theorem link_card94 (A B : Patch94 G) :
    (cutEdges (join94 A B) (left94 A B)).card = 3 := by
  rw [link_cut94,card_image_of_injective _ (by
    intro i j he
    exact Sum.inr.inj (Sum.inr.inj he))]
  simp

/-- A punctured shore of a two-edge cut. -/
structure Punct94 (G : CubicMultiGraph V E) (S : Finset V) (a b : E) where
  x : V
  hx : x ∈ S
  ha : Incident G a x
  nb : ¬ Incident G b x
  A : Patch94 G
  side : A.side = S.erase x
  zero : (A.port 0).val = b
  bound : cutEdges G A.side = insert b ((st93 G x).erase a)

omit [Fintype V] in
theorem punct_exists94 (G : CubicMultiGraph V E) (S : Finset V) (a b : E)
    (hb : Bridgeless G) (hab : a ≠ b) (hc : cutEdges G S = {a,b}) :
    Nonempty (Punct94 G S a b) := by
  have ha : Crosses G S a := (mem_filter.mp (show a ∈ cutEdges G S by simp [hc])).2
  have he : Crosses G S b := (mem_filter.mp (show b ∈ cutEdges G S by simp [hc])).2
  let x := portInside G S a ha
  have hi : Incident G a x.val := portInside_incident G S a ha
  have nb : ¬ Incident G b x.val := fun h => twoCut_distinct_inside G S hab ha he hc hb
    ((portInside_eq_iff G S b he x).mpr h).symm
  have hbound : cutEdges G (S.erase x.val) = insert b ((st93 G x.val).erase a) := by
    ext e
    have hh : Crosses G S e ↔ e = a ∨ e = b := by
      have heq := Finset.ext_iff.mp hc e
      simpa [cutEdges] using heq
    have hnot := G.loopless e
    have hx := x.property
    have hba : e = b → ¬ Incident G e x.val := by rintro rfl; exact nb
    have haa : e = a → Incident G e x.val := by intro h; rw [h]; exact hi
    simp only [cutEdges,st93,mem_filter,mem_univ,true_and,mem_insert,mem_erase,Crosses,Incident] at *
    grind
  have hcard : (cutEdges G (S.erase x.val)).card = 3 := by
    rw [hbound,card_insert_of_notMem (by simp [st93,nb]),
      card_erase_of_mem (by simp [st93,hi]),star_three]
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥(cutEdges G (S.erase x.val)) = 3 by
    simpa using hcard)).symm
  let j : ↥(cutEdges G (S.erase x.val)) := ⟨b,by simp [hbound]⟩
  let A : Patch94 G := ⟨S.erase x.val,(Equiv.swap 0 (e.symm j)).trans e⟩
  have hz : (A.port 0).val = b := by simp [A,j]
  exact ⟨⟨x.val,x.property,hi,nb,A,rfl,hz,hbound⟩⟩

variable {S : Finset V} {a b : E}

omit [Fintype V] in
theorem Punct94.touched (P : Punct94 G S a b) {e : E}
    (h : TouchesSide G P.A.side e) : TouchesSide G S e := by
  rw [P.side] at h
  simp only [TouchesSide,mem_erase] at *
  tauto

omit [Fintype V] in
theorem Punct94.skips (P : Punct94 G S a b) (h : Crosses G S a) :
    ¬ TouchesSide G P.A.side a := by
  have hi := P.ha
  have hx := P.hx
  rw [P.side]
  simp only [TouchesSide,mem_erase,Incident,Crosses] at *
  grind

theorem punct_overlap94 (P : Punct94 G S a b) (Q : Punct94 G (univ \ S) a b)
    (hc : cutEdges G S = {a,b}) (e : E) (h : TouchesSide G P.A.side e)
    (k : TouchesSide G Q.A.side e) : e = b := by
  have l := P.touched h
  have r := Q.touched k
  have hm : e ∈ cutEdges G S := by
    simp only [TouchesSide,mem_sdiff,mem_univ,true_and,cutEdges,mem_filter,Crosses] at *
    tauto
  have hw : Crosses G S e := (mem_filter.mp hm).2
  rw [hc,mem_insert,mem_singleton] at hm
  exact hm.resolve_left (fun he => P.skips (he ▸ hw) (he ▸ h))

def project94 (A B : Patch94 G) (e : E) : JoinE94 A B :=
  if hl : e ∈ cutEdges G A.side then link94 (A.port.symm ⟨e,hl⟩)
  else if hr : e ∈ cutEdges G B.side then link94 (B.port.symm ⟨e,hr⟩)
  else if hi : e ∈ insideEdges G A.side then .inl ⟨e,hi⟩
  else if hj : e ∈ insideEdges G B.side then .inr (.inl ⟨e,hj⟩)
  else link94 0

omit [Fintype V] in
theorem port_left94 (A B : Patch94 G) (i : Fin 3) :
    project94 A B (A.port i).val = link94 i := by
  simp [project94]

theorem port_right94 (P : Punct94 G S a b) (Q : Punct94 G (univ \ S) a b)
    (hc : cutEdges G S = {a,b}) (i : Fin 3) :
    project94 P.A Q.A (Q.A.port i).val = link94 i := by
  by_cases h : (Q.A.port i).val ∈ cutEdges G P.A.side
  · have hx := punct_overlap94 P Q hc _ (crosses_left_touch G _ _ (mem_filter.mp h).2)
      (crosses_left_touch G _ _ (mem_filter.mp (Q.A.port i).property).2)
    have hi : i = 0 := Q.A.port.injective (Subtype.ext (hx.trans Q.zero.symm))
    rw [hi,Q.zero]
    exact (congrArg (project94 P.A Q.A) P.zero.symm).trans (port_left94 _ _ _)
  · simp [project94,h]

theorem int_left94 (P : Punct94 G S a b) (Q : Punct94 G (univ \ S) a b)
    (e : P.A.IntE) : project94 P.A Q.A e.val = .inl e := by
  have hi := insideEndpoints G P.A.side e
  have he := e.property
  simp only [P.side] at hi
  simp only [mem_erase] at hi
  have l : e.val ∉ cutEdges G P.A.side := by simp [cutEdges,Crosses,P.side,hi]
  have r : e.val ∉ cutEdges G Q.A.side := by simp [cutEdges,Crosses,Q.side,hi]
  simp [project94,l,r,he]

theorem int_right94 (P : Punct94 G S a b) (Q : Punct94 G (univ \ S) a b)
    (e : Q.A.IntE) : project94 P.A Q.A e.val = .inr (.inl e) := by
  have hi := insideEndpoints G Q.A.side e
  have he := e.property
  simp only [Q.side] at hi
  simp only [mem_erase,mem_sdiff,mem_univ,true_and] at hi
  have l : e.val ∉ cutEdges G P.A.side := by simp [cutEdges,Crosses,P.side,hi]
  have r : e.val ∉ cutEdges G Q.A.side := by simp [cutEdges,Crosses,Q.side,hi]
  have j : e.val ∉ insideEdges G P.A.side := by simp [insideEdges,P.side,hi]
  simp [project94,l,r,j,he]

theorem project_a94 (P : Punct94 G S a b) (Q : Punct94 G (univ \ S) a b)
    (hc : cutEdges G S = {a,b}) :
    project94 P.A Q.A a = link94 0 := by
  have h : ¬ TouchesSide G P.A.side a := P.skips
    (mem_filter.mp (show a ∈ cutEdges G S by simp [hc])).2
  have k : ¬ TouchesSide G Q.A.side a := Q.skips
    (mem_filter.mp (show a ∈ cutEdges G (univ \ S) by rw [cutEdges_complement,hc]; simp)).2
  simp only [TouchesSide,not_or] at h k
  simp [project94,cutEdges,Crosses,insideEdges,h,k]

omit [Fintype V] [DecidableEq E] in
theorem patch_ports94 (A : Patch94 G) {I : Type*} [DecidableEq I]
    (q : E → I) (l : Fin 3 → I) (hp : ∀ i, q (A.port i).val = l i) :
    (cutEdges G A.side).image q = univ.image l := by
  ext y
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨_,mem_univ (A.port.symm ⟨e,he⟩),?_⟩
    rw [← hp,Equiv.apply_symm_apply]
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,(A.port i).property,hp i⟩

omit [Fintype V] in
theorem punct_map94 (P : Punct94 G S a b) {I : Type*} [DecidableEq I]
    (q : E → I) (l : Fin 3 → I) (hp : ∀ i, q (P.A.port i).val = l i)
    (ha : q a = l 0) :
    (st93 G P.x).image q = univ.image l := by
  rw [← patch_ports94 P.A q l hp,P.bound,image_insert]
  have hb := hp 0
  rw [P.zero] at hb
  have he : a ∈ st93 G P.x := mem_filter.mpr ⟨mem_univ _,P.ha⟩
  calc
    _ = (insert a ((st93 G P.x).erase a)).image q := by rw [insert_erase he]
    _ = _ := by rw [image_insert,ha,hb]

def preRow94 (A B : Patch94 G) (W : Finset (JoinE94 A B)) :=
  univ.filter fun e => project94 A B e ∈ W

theorem old_star94 (P : Punct94 G S a b) (Q : Punct94 G (univ \ S) a b)
    (hc : cutEdges G S = {a,b}) (W : Finset (JoinE94 P.A Q.A)) (v : JoinV94 P.A Q.A) :
    ((preRow94 P.A Q.A W).filter fun e => Incident G e (Sum.elim Subtype.val Subtype.val v)).card =
    (W.filter fun e => Incident (join94 P.A Q.A) e v).card := by
  have hs (x : V) :
      ((preRow94 P.A Q.A W).filter fun e => Incident G e x).card =
        ∑ e, if Incident G e x then flag93 W (project94 P.A Q.A e) else 0 := by
    rw [← flag_sum,st93,sum_filter]
    simp [preRow94,flag93]
  rw [hs,← flag_sum,st93,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rcases v with x | y
  · rw [Sum.elim_inl,patch_inc94 P.A x (fun e => flag93 W (project94 P.A Q.A e))]
    simp [Incident,join94,jsrc94,jdst94,int_left94,port_left94,link94]
  · rw [Sum.elim_inr,patch_inc94 Q.A y (fun e => flag93 W (project94 P.A Q.A e))]
    simp [Incident,join94,jsrc94,jdst94,int_right94,port_right94 P Q hc,link94]

omit [Fintype V] in
theorem deleted_star94 (A B : Patch94 G) (W : Finset (JoinE94 A B)) (x : V)
    (hx : (st93 G x).image (project94 A B) = univ.image (link94 (A:=A) (B:=B))) :
    ((preRow94 A B W).filter fun e => Incident G e x).card =
      (W ∩ cutEdges (join94 A B) (left94 A B)).card := by
  rw [← link_cut94] at hx
  have hi := card_image_iff.mp (show ((st93 G x).image (project94 A B)).card =
    (st93 G x).card by rw [hx,link_card94,star_three])
  rw [← flag_sum,← hx]
  have hh : (W ∩ (st93 G x).image (project94 A B)).card =
      ∑ e ∈ (st93 G x).image (project94 A B), flag93 W e := by
    unfold flag93
    rw [← card_filter]
    congr 1
    ext
    simp [and_comm]
  rw [hh,sum_image hi]
  simp [flag93,preRow94]

theorem splice_lift94 (P : Punct94 G S a b) (Q : Punct94 G (univ \ S) a b)
    (hc : cutEdges G S = {a,b}) (h : AlternatingSeamCover (join94 P.A Q.A)) :
    AlternatingSeamCover G := by
  obtain ⟨M,C,hM,hC⟩ := h
  let T := preRow94 P.A Q.A
  have localize (v : V) :
      (∃ u : JoinV94 P.A Q.A, Sum.elim Subtype.val Subtype.val u = v) ∨
      (st93 G v).image (project94 P.A Q.A) = univ.image (link94 (A:=P.A) (B:=Q.A)) := by
    by_cases h : v = P.x
    · subst v
      exact Or.inr (punct_map94 P _ _ (port_left94 P.A Q.A) (project_a94 P Q hc))
    by_cases k : v = Q.x
    · subst v
      exact Or.inr (punct_map94 Q _ _ (port_right94 P Q hc) (project_a94 P Q hc))
    by_cases s : v ∈ S
    · exact Or.inl ⟨.inl ⟨v,by rw [P.side]; simp [h,s]⟩,rfl⟩
    · exact Or.inl ⟨.inr ⟨v,by rw [Q.side]; simp [k,s]⟩,rfl⟩
  have th {n : ℕ} (D : Fin n → Finset (JoinE94 P.A Q.A)) (e : E) :
      hits (T ∘ D) e = hits D (project94 P.A Q.A e) := by
    unfold hits
    congr 1
    ext
    simp [T,preRow94]
  refine ⟨T ∘ M,T ∘ C,⟨?_,fun e => (th M e).trans (hM.2 _)⟩,?_,?_⟩
  · intro i v
    change ((preRow94 P.A Q.A (M i)).filter fun e => Incident G e v).card = 1
    rcases localize v with ⟨u,rfl⟩|h
    · rw [old_star94 P Q hc]
      exact hM.1 i u
    · rw [deleted_star94 _ _ _ _ h]
      exact bfCover_threeCut_one_port _ _ M hM (link_card94 _ _) i
  · intro i v
    change ((preRow94 P.A Q.A (C i)).filter fun e => Incident G e v).card % 2 = 0
    rcases localize v with ⟨u,rfl⟩|h
    · rw [old_star94 P Q hc]
      exact hC.1 i u
    · rw [deleted_star94 _ _ _ _ h]
      exact even_cut_parity94 _ _ _ (hC.1 i)
  · intro e
    change rule (hits (T ∘ front M) e) (hits (T ∘ C) e)
    rw [th,th]
    exact hC.2 _

theorem reduce_two_cut94 (G : CubicMultiGraph V E) (S : Finset V) (hb : Bridgeless G)
    (hs : (cutEdges G S).card = 2) :
    ∃ (V' : Type u) (E' : Type v) (_ : Fintype V') (_ : Fintype E')
      (_ : DecidableEq V') (_ : DecidableEq E'), ∃ H : CubicMultiGraph V' E',
      Fintype.card V' < Fintype.card V ∧ Bridgeless H ∧
      (AlternatingSeamCover H → AlternatingSeamCover G) := by
  obtain ⟨a,b,hab,hc⟩ := card_eq_two.mp hs
  obtain ⟨P⟩ := punct_exists94 G S a b hb hab hc
  obtain ⟨Q⟩ := punct_exists94 G (univ \ S) a b hb hab (by rw [cutEdges_complement,hc])
  refine ⟨JoinV94 P.A Q.A,JoinE94 P.A Q.A,inferInstance,inferInstance,inferInstance,inferInstance,
    join94 P.A Q.A,?_,join_bridgeless94 _ _ hb,splice_lift94 P Q hc⟩
  rw [Fintype.card_sum]
  change Fintype.card ↥P.A.side + Fintype.card ↥Q.A.side < _
  rw [Fintype.card_coe,Fintype.card_coe,P.side,Q.side,card_erase_of_mem P.hx,
    card_erase_of_mem Q.hx,card_sdiff_of_subset (subset_univ _),card_univ]
  have := card_le_univ S
  have : 0 < S.card := card_pos.mpr ⟨_,P.hx⟩
  omega
end Splice94

section FourComparator94
open scoped BigOperators
open Finset

def FourCover94 (G : CubicMultiGraph V E) (A : Fin 4 → Finset E) : Prop :=
  (∀ i, IsPerfectMatching G (A i)) ∧ ∀ e, ∃ i, e ∈ A i

def firstFour94 (M : Fin 6 → Finset E) : Fin 4 → Finset E :=
  fun i => M (Fin.castLE (by decide) i)

omit [Fintype V] in
theorem four_count_total94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : BFCover G M) (e : E) :
    flag93 (M 0) e + flag93 (M 1) e + flag93 (M 2) e + flag93 (M 3) e +
      flag93 (M 4) e + flag93 (M 5) e = 2 := by
  have he := h.2 e
  rw [card_filter] at he
  simpa [-sum_boole,Fin.sum_univ_succ,add_assoc,flag93] using! he

omit [Fintype V] [Fintype E] in
theorem four_flag_le94 (A : Finset E) (e : E) : flag93 A e ≤ 1 := by
  unfold flag93
  split <;> decide

omit [Fintype V] in
theorem four_prefix_positive94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : FourCover94 G (firstFour94 M)) (e : E) :
    0 < flag93 (M 0) e + flag93 (M 1) e + flag93 (M 2) e + flag93 (M 3) e := by
  obtain ⟨i,hi⟩ := h.2 e
  fin_cases i <;> simp [firstFour94, Fin.castLE] at hi
  all_goals simp [flag93,hi]

omit [Fintype V] in
theorem four_completion_classOne94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : BFCover G M) (hh : FourCover94 G (firstFour94 M)) : ClassOne G := by
  refine ⟨M 4,M 5,h.1 4,h.1 5,Finset.disjoint_left.mpr ?_⟩
  intro e h4 h5
  have ht := four_count_total94 G M h e
  have hp := four_prefix_positive94 G M hh e
  have h4' : flag93 (M 4) e = 1 := by simp [flag93,h4]
  have h5' : flag93 (M 5) e = 1 := by simp [flag93,h5]
  rw [h4',h5'] at ht
  omega

omit [Fintype V] in
theorem four_completion_fill94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : BFCover G M) (hh : FourCover94 G (firstFour94 M)) : ParityFill G M := by
  refine ⟨fun e => ((flag93 (M 4) e : ZMod 2) + (flag93 (M 5) e : ZMod 2)),?_,?_⟩
  · intro v
    rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,flag_sum,flag_sum,h.1 4 v,h.1 5 v]
    decide
  · intro e
    have ht := four_count_total94 G M h e
    have hp := four_prefix_positive94 G M hh e
    have h0 := four_flag_le94 (M 0) e
    have h1 := four_flag_le94 (M 1) e
    have h2 := four_flag_le94 (M 2) e
    have h3 := four_flag_le94 (M 3) e
    have h4 := four_flag_le94 (M 4) e
    have h5 := four_flag_le94 (M 5) e
    have hf : hits (front M) e = flag93 (M 0) e + flag93 (M 1) e + flag93 (M 2) e := by
      rw [hit3]
      rfl
    constructor
    · intro hz
      have hx : flag93 (M 4) e + flag93 (M 5) e = 1 := by omega
      change ((flag93 (M 4) e : ZMod 2) + (flag93 (M 5) e : ZMod 2)) = _
      rw [← Nat.cast_add,hx]
      decide
    · intro hz
      have hx : flag93 (M 4) e + flag93 (M 5) e = 0 := by omega
      change ((flag93 (M 4) e : ZMod 2) + (flag93 (M 5) e : ZMod 2)) = _
      rw [← Nat.cast_add,hx]
      decide

omit [Fintype V] in
theorem four_completion_extends94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : BFCover G M) (hh : FourCover94 G (firstFour94 M)) :
    ∃ C, Extends G M C :=
  (extension_iff_parity_fill h).mpr (four_completion_fill94 G M h hh)

omit [Fintype V] in
theorem four_completion_asc94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : BFCover G M) (hh : FourCover94 G (firstFour94 M)) : AlternatingSeamCover G :=
  (alternating_seam_iff_parity G).mpr ⟨M,h,four_completion_fill94 G M h hh⟩

/- A possibly unrelated fourth matching covering all remaining edges is enough
to fill the prescribed BF triple. The fill is the mod-two sum of all four rows. -/
omit [Fintype V] in
theorem four_external_fill94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : BFCover G M) (W : Finset E) (hw : IsPerfectMatching G W)
    (hc : ∀ e, hits (front M) e = 0 → e ∈ W) : ParityFill G M := by
  refine ⟨fun e => (flag93 W e : ZMod 2) + (hits (front M) e : ZMod 2),?_,?_⟩
  · intro v
    rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, flag_sum, hw v, front_total G h v]
    decide
  · intro e
    constructor
    · intro he
      simp [flag93,hc e he,he]
    · intro he
      have no : e ∉ W := by
        intro hew
        let v := G.src e
        have hei : e ∈ st93 G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        have hem : e ∈ (st93 G v).filter (fun f => hits (front M) f = 2) :=
          Finset.mem_filter.mpr ⟨hei,he⟩
        have hp := seam_profile G h v
        dsimp only at hp
        have hz : ((st93 G v).filter fun f => hits (front M) f = 0).card = 1 := by
          rcases hp with hz|hz
          · have hpos := Finset.card_pos.mpr ⟨e,hem⟩
            omega
          · exact hz.1
        have hne : ((st93 G v).filter fun f => hits (front M) f = 0).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨f,hf⟩ := hne
        obtain ⟨hfi,hf0⟩ := Finset.mem_filter.mp hf
        have hfw := hc f hf0
        have hdiff : e ≠ f := by
          intro hEq
          rw [← hEq] at hf0
          omega
        have hi : Incident G e v := (Finset.mem_filter.mp hei).2
        have hj : Incident G f v := (Finset.mem_filter.mp hfi).2
        have hs : ({e,f} : Finset E) ⊆ W.filter (fun g => Incident G g v) := by
          simp [Finset.insert_subset_iff,hew,hfw,hi,hj]
        have hh := Finset.card_le_card hs
        rw [hw v] at hh
        simp [hdiff] at hh
      simp [flag93,no,he]; decide

omit [Fintype V] in
theorem four_external_extends94 (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (h : BFCover G M) (W : Finset E) (hw : IsPerfectMatching G W)
    (hc : ∀ e, hits (front M) e = 0 → e ∈ W) : ∃ C, Extends G M C :=
  (extension_iff_parity_fill h).mpr (four_external_fill94 G M h W hw hc)

def g52Four94 (i : Fin 4) : Finset (WChainE 0) :=
  Finset.univ.filter fun e => wChainBase e ∈
    (( ![{2,4,6,8,10,15,17,19,20,29,31,33,34,42,44,46,47,53,54,59,61,63,67,69,71,72},
      {2,3,7,9,12,14,18,22,24,27,30,35,37,39,40,43,48,49,51,56,60,62,66,70,74,76},
      {0,5,9,11,15,16,21,24,26,27,28,32,36,38,41,45,50,52,55,56,61,64,65,68,73,75},
      {1,3,7,12,13,16,21,23,25,26,30,35,37,39,40,44,45,50,57,58,63,65,69,71,74,77}]
      : Fin 4 → Finset (Fin 78)) i)

theorem g52Four_valid94 : FourCover94 (g52Chain 0) g52Four94 := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    fin_cases e <;> decide

theorem g52Four_no_completion94 :
    ¬ ∃ M : Fin 6 → Finset (WChainE 0), BFCover (g52Chain 0) M ∧ firstFour94 M = g52Four94 := by
  rintro ⟨M,h,he⟩
  apply g52Chain_notClassOne 0
  apply four_completion_classOne94 _ M h
  rw [he]
  exact g52Four_valid94

theorem four_cover_not_appendable94 :
    FourCover94 (g52Chain 0) g52Four94 ∧ AlternatingSeamCover (g52Chain 0) ∧
      (¬ ∃ M : Fin 6 → Finset (WChainE 0), BFCover (g52Chain 0) M ∧ firstFour94 M = g52Four94) :=
  ⟨g52Four_valid94,g52AlternatingSeam,g52Four_no_completion94⟩

def flowerFiveSrc94 : Fin 30 → Fin 20 :=
  ![0,0,0,1,1,2,2,3,3,4,4,4,5,6,7,8,8,8,9,10,11,12,12,12,13,14,15,16,16,16]
def flowerFiveTgt94 : Fin 30 → Fin 20 :=
  ![1,2,3,5,17,6,19,7,18,5,6,7,9,10,11,9,10,11,13,14,15,13,14,15,17,18,19,17,18,19]
def flowerFive94 : CubicMultiGraph (Fin 20) (Fin 30) where
  src := flowerFiveSrc94
  tgt := flowerFiveTgt94
  loopless := by decide
  degree := by decide
def flowerFiveFour94 : Fin 4 → Finset (Fin 30) :=
  ![{1,3,8,10,14,15,19,21,26,27},
    {2,3,6,10,14,15,19,23,24,28},
    {1,4,7,9,13,17,18,23,25,29},
    {0,5,8,11,12,16,20,22,24,29}]
def flowerFiveShore94 : Finset (Fin 20) := {0,1,3,4,5,7,9,12,13,14,16,17,18}

theorem flowerFiveFour_valid94 : FourCover94 flowerFive94 flowerFiveFour94 := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    fin_cases e <;> decide

theorem flowerFiveCut94 :
    cutEdges flowerFive94 flowerFiveShore94 = {1,10,14,15,19,23,29} := by decide

theorem flowerFiveCutSaturated94 (e : Fin 30)
    (he : e ∈ cutEdges flowerFive94 flowerFiveShore94) (hne : e ≠ 29) :
    flag93 (flowerFiveFour94 0) e + flag93 (flowerFiveFour94 1) e +
      flag93 (flowerFiveFour94 2) e = 2 := by
  revert he hne
  fin_cases e <;> decide

theorem flowerFiveTriple_noBF94 :
    ¬ ∃ M : Fin 6 → Finset (Fin 30), BFCover flowerFive94 M ∧
      ∀ i : Fin 3, front M i = flowerFiveFour94 (Fin.castLE (by decide) i) := by
  rintro ⟨M,h,hfront⟩
  have h0 : M 0 = flowerFiveFour94 0 := hfront 0
  have h1 : M 1 = flowerFiveFour94 1 := hfront 1
  have h2 : M 2 = flowerFiveFour94 2 := hfront 2
  have hlast (j : Fin 6) (hj : 3 ≤ j.val) : 29 ∈ M j := by
    by_contra hn
    have hcut : M j ∩ cutEdges flowerFive94 flowerFiveShore94 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heM,hecut⟩ := Finset.mem_inter.mp he
      have hne : e ≠ 29 := fun heq => hn (heq ▸ heM)
      have hs := flowerFiveCutSaturated94 e hecut hne
      rw [← h0,← h1,← h2] at hs
      have ha := four_count_total94 flowerFive94 M h e
      have hb : flag93 (M j) e = 1 := by simp [flag93,heM]
      fin_cases j <;> simp_all <;> omega
    have hr := perfectMatching_cut_parity flowerFive94 flowerFiveShore94 (M j) (h.1 j)
    have hc : (cutEdges flowerFive94 flowerFiveShore94).card % 2 = 1 := by decide
    rw [hcut,hc] at hr
    norm_num at hr
  have ha := four_count_total94 flowerFive94 M h 29
  have h3 : flag93 (M 3) 29 = 1 := by simp [flag93,hlast 3 (by decide)]
  have h4 : flag93 (M 4) 29 = 1 := by simp [flag93,hlast 4 (by decide)]
  have h5 : flag93 (M 5) 29 = 1 := by simp [flag93,hlast 5 (by decide)]
  omega

end FourComparator94

/-- It suffices to test non-Tait simple connected cubic graphs with no small
nonempty cut of size one or two. No claim about cyclic connectivity four. -/
def ReducedSeam94 : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → SeamConnected G → SeamSimple G →
      (∀ S : Finset V, 0 < (cutEdges G S).card → 3 ≤ (cutEdges G S).card) →
      ¬ ClassOne G → AlternatingSeamCover G

theorem seamLaw_reduced_iff94 : SeamLaw.{u,v} ↔ ReducedSeam94.{u,v} := by
  constructor
  · intro h V E _ _ _ _ G hb _ _ _ _
    exact h V E G hb
  · intro h
    apply seamLaw_simple_threeCut.{u,v}
    · intro V E _ _ _ _ G S
      exact reduce_two_cut94 G S
    · intro V E _ _ _ _ G hb hc hs hk
      by_cases ht : ClassOne G
      · exact classOne_implies_asc93 G ht
      exact h V E G hb hc hs hk ht

section Eight94
/-- A BF completion of a four-cover can fail for a DIFFERENT front triple. -/
def eightGraph94 : CubicMultiGraph (Fin 8) (Fin 12) where
  src := ![0,1,2,3,1,3,5,0,3,0,1,4]
  tgt := ![4,5,6,7,7,4,6,2,5,7,2,6]
  loopless := by decide
  degree := by decide

def eightRows94 : Fin 6 → Finset (Fin 12) :=
  ![{0,2,4,8},{1,2,5,9},{0,3,6,10},{1,3,7,11},{4,5,6,7},{8,9,10,11}]

theorem eight_four94 : FourCover94 eightGraph94 (firstFour94 eightRows94) := by
  unfold FourCover94 IsPerfectMatching
  decide

theorem eight_bf94 : BFCover eightGraph94 eightRows94 := by
  unfold BFCover IsPerfectMatching
  decide

def eightTwist94 := eightRows94 ∘ Equiv.swap (2 : Fin 6) 4

theorem eight_twisted94 : BFCover eightGraph94 eightTwist94 := by
  unfold BFCover IsPerfectMatching
  decide

theorem eight_completion_boundary94 :
    Bridgeless eightGraph94 ∧ ClassOne eightGraph94 ∧
    ParityFill eightGraph94 eightRows94 ∧ ¬ ParityFill eightGraph94 eightTwist94 := by
  refine ⟨bfCover_bridgeless _ _ eight_bf94, four_completion_classOne94 _ _ eight_bf94 eight_four94,
    four_completion_fill94 _ _ eight_bf94 eight_four94,?_⟩
  intro h
  let S : Finset (Fin 8) := {0,2,4,7}
  have hc : D1Closed eightGraph94 eightTwist94 S := by
    unfold D1Closed S
    decide
  have hn : (markedCut94 eightGraph94 eightTwist94 S 0).card % 2 ≠ 0 := by
    unfold S
    decide
  exact hn (parity_fill_closed_shore_forward94 _ eight_twisted94 h S hc)

end Eight94
end NextRiemannChallenge.CampaignXXXIIPhaseTwo
