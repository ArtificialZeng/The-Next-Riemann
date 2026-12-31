module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXVIIIPhaseOne
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Crosses (G : CubicMultiGraph V E) (S : Finset V) (e : E) : Prop :=
  (G.src e∈S ∧ G.tgt e∉S) ∨ (G.tgt e∈S ∧ G.src e∉S)

instance (G : CubicMultiGraph V E) (S : Finset V) (e : E) :
    Decidable (Crosses G S e) := by unfold Crosses; infer_instance

def cutEdges (G : CubicMultiGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (Crosses G S)

def insideEdges (G : CubicMultiGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e=>G.src e∈S ∧ G.tgt e∈S)

def outward (G : CubicMultiGraph V E) (S : Finset V) (f : E→ZMod 5) (e : E) : ZMod 5 :=
  (if G.src e∈S then f e else 0) - (if G.tgt e∈S then f e else 0)

omit [Fintype V] [DecidableEq E] in
theorem outward_zero_off_cut (G : CubicMultiGraph V E) (S : Finset V) (f : E→ZMod 5)
    (e : E) (h : e∉cutEdges G S) : outward G S f e=0 := by
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ,true_and,Crosses] at h
  by_cases hs : G.src e∈S <;> by_cases ht : G.tgt e∈S <;> simp_all [outward]

omit [Fintype V] [DecidableEq E] in
theorem cut_signed_balance (G : CubicMultiGraph V E) (S : Finset V) (f : E→ZMod 5)
    (h : Flow G f) : ∑ e∈cutEdges G S, outward G S f e=0 := by
  calc
    _ = ∑ e, outward G S f e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      exact fun e _ he=>outward_zero_off_cut G S f e he
    _ = 0 := flow_cut_balance G f h S

omit [Fintype V] [DecidableEq E] in
theorem twoCut_signed_opposite (G : CubicMultiGraph V E) (S : Finset V)
    (f : E→ZMod 5) (hf : Flow G f) {a b : E} [DecidableEq E]
    (hab : a≠b) (hcut : cutEdges G S={a,b}) :
    outward G S f a = -outward G S f b := by
  have h := cut_signed_balance G S f hf
  rw [hcut,Finset.sum_insert (by simpa using hab),Finset.sum_singleton] at h
  exact eq_neg_of_add_eq_zero_left h

omit [Fintype V] in
theorem threeCut_signed_balance (G : CubicMultiGraph V E) (S : Finset V)
    (f : E→ZMod 5) (hf : Flow G f) {a b c : E} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (hcut:cutEdges G S={a,b,c}) :
    outward G S f a+outward G S f b+outward G S f c=0 := by
  have h := cut_signed_balance G S f hf
  rw [hcut,Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simpa using hbc),Finset.sum_singleton] at h
  simpa [add_assoc] using h

omit [Fintype V] [DecidableEq E] in
theorem incident_in_side (G : CubicMultiGraph V E) (S : Finset V) (e : E) :
    S.filter (fun v=>Incident G e v) = S ∩ {G.src e,G.tgt e} := by
  ext v
  simp [Incident,eq_comm]

omit [Fintype V] in
theorem incident_in_side_card (G : CubicMultiGraph V E) (S : Finset V) (e : E) :
    (S.filter fun v=>Incident G e v).card =
      (if e∈insideEdges G S then 2 else 0)+(if e∈cutEdges G S then 1 else 0) := by
  rw [incident_in_side]
  by_cases hs : G.src e∈S <;> by_cases ht : G.tgt e∈S
  · have he : S ∩ {G.src e,G.tgt e} = {G.src e,G.tgt e} := by
      ext v; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl|rfl)
        · exact ⟨hs,Or.inl rfl⟩
        · exact ⟨ht,Or.inr rfl⟩
    simp [he,insideEdges,cutEdges,Crosses,hs,ht,G.loopless e]
  · have he : S ∩ {G.src e,G.tgt e} = {G.src e} := by
      ext v; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hv,rfl|rfl⟩
        · rfl
        · exact (ht hv).elim
      · rintro rfl; exact ⟨hs,Or.inl rfl⟩
    simp [he,insideEdges,cutEdges,Crosses,hs,ht]
  · have he : S ∩ {G.src e,G.tgt e} = {G.tgt e} := by
      ext v; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hv,rfl|rfl⟩
        · exact (hs hv).elim
        · rfl
      · rintro rfl; exact ⟨ht,Or.inr rfl⟩
    simp [he,insideEdges,cutEdges,Crosses,hs,ht]
  · have he : S ∩ {G.src e,G.tgt e} = ∅ := by
      ext v; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨hv,rfl|rfl⟩
      · exact hs hv
      · exact ht hv
    simp [he,insideEdges,cutEdges,Crosses,hs,ht]

omit [Fintype V] in
theorem incidence_cut_count (G : CubicMultiGraph V E) (S : Finset V) (M : Finset E) :
    (∑ v∈S,(M.filter fun e=>Incident G e v).card) =
      2*(M ∩ insideEdges G S).card+(M ∩ cutEdges G S).card := by
  rw [incidence_double_count]
  simp_rw [incident_in_side_card]
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  have hI : M.filter (fun e=>e∈insideEdges G S) = M ∩ insideEdges G S := by ext; simp
  have hC : M.filter (fun e=>e∈cutEdges G S) = M ∩ cutEdges G S := by ext; simp
  rw [hI,hC]
  simp [Nat.mul_comm]

omit [Fintype V] in
theorem perfectMatching_cut_count (G : CubicMultiGraph V E) (S : Finset V) (M : Finset E)
    (hM : IsPerfectMatching G M) :
    S.card=2*(M∩insideEdges G S).card+(M∩cutEdges G S).card := by
  have h := incidence_cut_count G S M
  have hM' (v:V) : (M.filter fun e=>Incident G e v).card=1 := hM v
  simpa [hM'] using h

omit [Fintype V] in
theorem cubic_cut_count (G : CubicMultiGraph V E) (S : Finset V) :
    3*S.card=2*(insideEdges G S).card+(cutEdges G S).card := by
  have h := incidence_cut_count G S Finset.univ
  have hd (v:V) : (Finset.univ.filter fun e=>Incident G e v).card=3 := G.degree v
  simpa [hd,Nat.mul_comm] using h

omit [Fintype V] in
theorem perfectMatching_cut_parity (G : CubicMultiGraph V E) (S : Finset V) (M : Finset E)
    (hm : IsPerfectMatching G M) :
    (M∩cutEdges G S).card%2=(cutEdges G S).card%2 := by
  have h1:=perfectMatching_cut_count G S M hm
  have h2:=cubic_cut_count G S
  omega

omit [Fintype V] in
theorem matching_twoCut_both_or_neither (G : CubicMultiGraph V E) (S : Finset V)
    (M : Finset E) (hm : IsPerfectMatching G M) {a b : E} (hab:a≠b)
    (hcut:cutEdges G S={a,b}) :
    a∈M ↔ b∈M := by
  have hp := perfectMatching_cut_parity G S M hm
  rw [hcut] at hp
  by_cases ha : a∈M <;> by_cases hb:b∈M
  · simp [ha,hb]
  · have he : M∩{a,b}={a} := by
      ext e; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨he,rfl|rfl⟩
        · rfl
        · exact (hb he).elim
      · rintro rfl; exact ⟨ha,Or.inl rfl⟩
    simp [he,hab] at hp
  · have he : M∩{a,b}={b} := by
      ext e; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨he,rfl|rfl⟩
        · exact (ha he).elim
        · rfl
      · rintro rfl; exact ⟨hb,Or.inr rfl⟩
    simp [he,hab] at hp
  · simp [ha,hb]

omit [Fintype V] in
theorem bfCover_cut_total (G : CubicMultiGraph V E) (S : Finset V)
    (Ms : Fin 6→Finset E) (h : BFCover G Ms) :
    (∑ i : Fin 6,(Ms i∩cutEdges G S).card)=2*(cutEdges G S).card := by
  have he (i:Fin 6) : Ms i ∩ cutEdges G S = (cutEdges G S).filter (fun e=>e∈Ms i) := by
    ext; simp [and_comm]
  simp_rw [he,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _e∈cutEdges G S, (2:ℕ) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [←Finset.card_filter]
      exact h.2 e
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] in
theorem bfCover_threeCut_one_port (G : CubicMultiGraph V E) (S : Finset V)
    (Ms : Fin 6→Finset E) (h : BFCover G Ms) (hc : (cutEdges G S).card=3) (i:Fin 6) :
    (Ms i∩cutEdges G S).card=1 := by
  have hpos (j:Fin 6) : 1≤(Ms j∩cutEdges G S).card := by
    have hh := perfectMatching_cut_parity G S (Ms j) (h.1 j)
    rw [hc] at hh
    omega
  have ht := bfCover_cut_total G S Ms h
  rw [hc] at ht
  let U : Finset (Fin 6) := Finset.univ.erase i
  have hU : U.card=5 := by simp [U]
  have hsum : (∑ j∈U, (1:ℕ)) ≤ ∑ j∈U,(Ms j∩cutEdges G S).card :=
    Finset.sum_le_sum (fun j _ => hpos j)
  simp only [Finset.sum_const,smul_eq_mul,mul_one,hU] at hsum
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun j=>(Ms j∩cutEdges G S).card) (Finset.mem_univ i)
  change (∑ j∈U,(Ms j∩cutEdges G S).card)+(Ms i∩cutEdges G S).card = _ at hsplit
  have hi := hpos i
  omega

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def TouchesSide (G : CubicMultiGraph V E) (S : Finset V) (e : E) : Prop :=
  G.src e∈S ∨ G.tgt e∈S

/-- Local data on the incidence half of an actual graph cut. Values on edges
not touching the side are immaterial, not additional constraints. -/
def CutSideWitness (G : CubicMultiGraph V E) (S : Finset V) (I : Finset (Fin 6))
    (Ms : Fin 6→Finset E) (fs : Fin 6→E→ZMod 5) : Prop :=
  (∀ i v, v∈S → ((Ms i).filter (fun e=>Incident G e v)).card =1) ∧
  (∀ e, TouchesSide G S e → (Finset.univ.filter fun i=>e∈Ms i).card=2) ∧
  (∀ i v, v∈S → ∑ e, ((if G.src e=v then fs i e else 0)-(if G.tgt e=v then fs i e else 0))=0) ∧
  (∀ i e, TouchesSide G S e → e∈Ms i → fs i e=0) ∧
  (∀ i e, i∉I → TouchesSide G S e → fs i e=0) ∧
  (∀ e, TouchesSide G S e → (∑ i,fs i e)≠0)

theorem compatible_cut_gluing (G : CubicMultiGraph V E) (S : Finset V)
    (I : Finset (Fin 6)) {k : ℕ} (hI:I.card≤k)
    (M N : Fin 6→Finset E) (f g : Fin 6→E→ZMod 5)
    (hL:CutSideWitness G S I M f) (hR:CutSideWitness G (Finset.univ\S) I N g)
    (hM : ∀ i e, Crosses G S e → (e∈M i ↔ e∈N i))
    (hf : ∀ i e, Crosses G S e → f i e=g i e) :
    ActiveComplementWitness G k := by
  classical
  let A (i:Fin 6) : Finset E := Finset.univ.filter
    (fun e=> if G.src e∈S then e∈M i else e∈N i)
  let a (i:Fin 6) (e:E) := if G.src e∈S then f i e else g i e
  have hLeftM (i:Fin 6) (e:E) (he:TouchesSide G S e) : e∈A i ↔ e∈M i := by
    by_cases hs:G.src e∈S
    · simp [A,hs]
    · have ht : G.tgt e∈S := he.resolve_left hs
      simpa [A,hs] using (hM i e (Or.inr ⟨ht,hs⟩)).symm
  have hRightM (i:Fin 6) (e:E) (he:TouchesSide G (Finset.univ\S) e) : e∈A i ↔ e∈N i := by
    by_cases hs:G.src e∈S
    · have ht:G.tgt e∉S := by
        rcases he with h|h
        · simp [hs] at h
        · simpa using h
      simpa [A,hs] using hM i e (Or.inl ⟨hs,ht⟩)
    · simp [A,hs]
  have hLeftF (i:Fin 6) (e:E) (he:TouchesSide G S e) : a i e=f i e := by
    by_cases hs:G.src e∈S
    · simp [a,hs]
    · have ht : G.tgt e∈S := he.resolve_left hs
      simpa [a,hs] using (hf i e (Or.inr ⟨ht,hs⟩)).symm
  have hRightF (i:Fin 6) (e:E) (he:TouchesSide G (Finset.univ\S) e) : a i e=g i e := by
    by_cases hs:G.src e∈S
    · have ht:G.tgt e∉S := by
        rcases he with h|h
        · simp [hs] at h
        · simpa using h
      simpa [a,hs] using hf i e (Or.inl ⟨hs,ht⟩)
    · simp [a,hs]
  have htouch (T:Finset V) (e:E) (v:V) (hv:v∈T) (he:Incident G e v) :
      TouchesSide G T e := by
    rcases he with h|h
    · exact Or.inl (h.symm ▸ hv)
    · exact Or.inr (h.symm ▸ hv)
  have hcover : BFCover G A := by
    constructor
    · intro i v
      by_cases hv:v∈S
      · have heq : (A i).filter (fun e=>Incident G e v) = (M i).filter (fun e=>Incident G e v) := by
          ext e; simp only [Finset.mem_filter]
          by_cases he:Incident G e v
          · rw [and_iff_left he,and_iff_left he]; exact hLeftM i e (htouch S e v hv he)
          · simp [he]
        rw [heq]; exact hL.1 i v hv
      · have hv' : v∈Finset.univ\S := by simp [hv]
        have heq : (A i).filter (fun e=>Incident G e v) = (N i).filter (fun e=>Incident G e v) := by
          ext e; simp only [Finset.mem_filter]
          by_cases he:Incident G e v
          · rw [and_iff_left he,and_iff_left he]; exact hRightM i e (htouch _ e v hv' he)
          · simp [he]
        rw [heq]; exact hR.1 i v hv'
    · intro e
      by_cases hs:G.src e∈S
      · simpa [A,hs] using hL.2.1 e (Or.inl hs)
      · have hs' : G.src e∈Finset.univ\S := by simp [hs]
        simpa [A,hs] using hR.2.1 e (Or.inl hs')
  have hflows : ∀ i, ComplementSupported G (A i) (a i) := by
    intro i
    constructor
    · intro v
      by_cases hv:v∈S
      · calc
          _ = ∑ e, ((if G.src e=v then f i e else 0)-(if G.tgt e=v then f i e else 0)) := by
            apply Finset.sum_congr rfl
            intro e _
            by_cases he:Incident G e v
            · rw [hLeftF i e (htouch S e v hv he)]
            · simp only [Incident,not_or] at he
              simp [he.1,he.2]
          _ = 0 := hL.2.2.1 i v hv
      · have hv' : v∈Finset.univ\S := by simp [hv]
        calc
          _ = ∑ e, ((if G.src e=v then g i e else 0)-(if G.tgt e=v then g i e else 0)) := by
            apply Finset.sum_congr rfl
            intro e _
            by_cases he:Incident G e v
            · rw [hRightF i e (htouch _ e v hv' he)]
            · simp only [Incident,not_or] at he
              simp [he.1,he.2]
          _ = 0 := hR.2.2.1 i v hv'
    · intro e he
      by_cases hs:G.src e∈S
      · exact (hLeftF i e (Or.inl hs)).trans (hL.2.2.2.1 i e (Or.inl hs)
          ((hLeftM i e (Or.inl hs)).mp he))
      · have hs':G.src e∈Finset.univ\S := by simp [hs]
        exact (hRightF i e (Or.inl hs')).trans (hR.2.2.2.1 i e (Or.inl hs')
          ((hRightM i e (Or.inl hs')).mp he))
  apply (activeComplementWitness_iff_nonvanishing G k).mpr
  refine ⟨A,a,hcover,hflows,?_,?_⟩
  · apply (Finset.card_le_card ?_).trans hI
    intro i hi
    by_contra hn
    have hz : a i = 0 := by
      funext e
      by_cases hs:G.src e∈S
      · exact (hLeftF i e (Or.inl hs)).trans (hL.2.2.2.2.1 i e hn (Or.inl hs))
      · have hs':G.src e∈Finset.univ\S := by simp [hs]
        exact (hRightF i e (Or.inl hs')).trans (hR.2.2.2.2.1 i e hn (Or.inl hs'))
    exact (Finset.mem_filter.mp hi).2 hz
  · intro e
    by_cases hs:G.src e∈S
    · simpa [a,hs] using hL.2.2.2.2.2 e (Or.inl hs)
    · have hs':G.src e∈Finset.univ\S := by simp [hs]
      simpa [a,hs] using hR.2.2.2.2.2 e (Or.inl hs')

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem cut_port_compatibility_iff (G : CubicMultiGraph V E) (S : Finset V)
    (f g : E→ZMod 5) (e:E) (he:Crosses G S e) :
    outward G S f e = -outward G (Finset.univ\S) g e ↔ f e=g e := by
  rcases he with ⟨hs,ht⟩|⟨ht,hs⟩
  · simp [outward,hs,ht]
  · simp [outward,hs,ht]

theorem compatible_signed_cut_gluing (G : CubicMultiGraph V E) (S : Finset V)
    (I : Finset (Fin 6)) {k : ℕ} (hI:I.card≤k)
    (M N : Fin 6→Finset E) (f g : Fin 6→E→ZMod 5)
    (hL:CutSideWitness G S I M f) (hR:CutSideWitness G (Finset.univ\S) I N g)
    (hM : ∀ i e, Crosses G S e → (e∈M i ↔ e∈N i))
    (hf : ∀ i e, Crosses G S e →
      outward G S (f i) e = -outward G (Finset.univ\S) (g i) e) :
    ActiveComplementWitness G k :=
  compatible_cut_gluing G S I hI M N f g hL hR hM
    (fun i e h=> (cut_port_compatibility_iff G S (f i) (g i) e h).mp (hf i e h))

theorem activeComplementWitness_restrict (G : CubicMultiGraph V E) (S : Finset V)
    {k:ℕ} (h:ActiveComplementWitness G k) :
    ∃ (I:Finset (Fin 6)) (M:Fin 6→Finset E) (f:Fin 6→E→ZMod 5),
      I.card≤k ∧ CutSideWitness G S I M f ∧ CutSideWitness G (Finset.univ\S) I M f := by
  classical
  obtain ⟨M,f,hM,hf,hk,hz⟩ := h
  let I : Finset (Fin 6) := Finset.univ.filter fun i=>f i≠0
  have hs (T:Finset V) : CutSideWitness G T I M f := by
    refine ⟨fun i v _=>hM.1 i v,fun e _=>hM.2 e,
      fun i v _=>(hf i).1 v,fun i e _ he=>(hf i).2 e he,?_,fun e _=>hz.2 e⟩
    intro i e hn _
    have he : f i=0 := by simpa [I] using hn
    simp [he]
  exact ⟨I,M,f,hk,hs S,hs _⟩

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

theorem filter_card_perm {A : Type*} [Fintype A] [DecidableEq A]
    (π : Equiv.Perm A) (p : A→Prop) [DecidablePred p] :
    (Finset.univ.filter fun i=>p (π i)).card=(Finset.univ.filter p).card := by
  rw [Finset.card_filter,Finset.card_filter]
  exact Equiv.sum_comp π (fun i=>if p i then (1:ℕ) else 0)

theorem cover_index_permutation (G : CubicMultiGraph V E) (Ms : Fin 6→Finset E)
    (π : Equiv.Perm (Fin 6)) (h:BFCover G Ms) : BFCover G (Ms∘π) := by
  refine ⟨fun i=>h.1 (π i),?_⟩
  intro e
  change (Finset.univ.filter fun i=>e∈Ms (π i)).card=2
  exact (filter_card_perm π (fun i=>e∈Ms i)).trans (h.2 e)

theorem witness_index_permutation (G : CubicMultiGraph V E) (Ms : Fin 6→Finset E)
    (fs : Fin 6→E→ZMod 5) (π : Equiv.Perm (Fin 6)) {k:ℕ}
    (h:BFCover G Ms) (hf:∀ i,ComplementSupported G (Ms i) (fs i))
    (hk:(Finset.univ.filter fun i=>fs i≠0).card≤k)
    (hn:∀ e,(∑ i,fs i e)≠0) :
    BFCover G (Ms∘π) ∧ (∀ i, ComplementSupported G ((Ms∘π) i) ((fs∘π) i)) ∧
    (Finset.univ.filter fun i=>(fs∘π) i≠0).card≤k ∧
    NowhereZeroFlow G (fun e=>∑ i,(fs∘π) i e) := by
  refine ⟨cover_index_permutation G Ms π h,fun i=>hf (π i),?_,?_,?_⟩
  · change (Finset.univ.filter fun i=>fs (π i)≠0).card ≤ k
    rw [filter_card_perm π (fun i=>fs i≠0)]
    exact hk
  · exact flow_finset_sum G Finset.univ (fs∘π) (fun i _=>(hf (π i)).1)
  · intro e
    change (∑ i,fs (π i) e)≠0
    rw [Equiv.sum_comp π (fun i=>fs i e)]
    exact hn e

theorem witness_common_scale (G : CubicMultiGraph V E) (Ms : Fin 6→Finset E)
    (fs : Fin 6→E→ZMod 5) (a:ZMod 5) (ha:a≠0) {k:ℕ}
    (h:BFCover G Ms) (hf:∀ i,ComplementSupported G (Ms i) (fs i))
    (hk:(Finset.univ.filter fun i=>fs i≠0).card≤k)
    (hn:∀ e,(∑ i,fs i e)≠0) :
    BFCover G Ms ∧ (∀ i, ComplementSupported G (Ms i) (fun e=>a*fs i e)) ∧
    (Finset.univ.filter fun i=>(fun e=>a*fs i e)≠0).card≤k ∧
    NowhereZeroFlow G (fun e=>∑ i,a*fs i e) := by
  have hnonzero : ∀ x y : ZMod 5, x≠0 → y≠0 → x*y≠0 := by decide
  have hflow : ∀ i, ComplementSupported G (Ms i) (fun e=>a*fs i e) := by
    intro i
    exact ⟨flow_scale G _ (hf i).1 _,fun e he=>by change a*fs i e=0; rw [(hf i).2 e he,mul_zero]⟩
  refine ⟨h,hflow,?_,?_,?_⟩
  · have he : (Finset.univ.filter fun i : Fin 6=>(fun e=>a*fs i e)≠0) =
        (Finset.univ.filter fun i=>fs i≠0) := by
      ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      apply not_congr
      constructor
      · intro hg
        funext e
        have hge : a*fs i e=0 := congrFun hg e
        by_contra he
        exact hnonzero a (fs i e) ha he hge
      · intro hg
        funext e
        simp [hg]
    rw [he]; exact hk
  · exact flow_finset_sum G Finset.univ (fun i e=>a*fs i e) (fun i _=>(hflow i).1)
  · intro e
    change (∑ i,a*fs i e)≠0
    rw [←Finset.mul_sum]
    exact hnonzero _ _ ha (hn e)

universe u' v'
variable {V' : Type u'} {E' : Type v'} [Fintype E'] [DecidableEq V'] [DecidableEq E']

/-- Orientation-preserving equivalence of native endpoint carriers. Arbitrary
orientation changes are separately covered by the frozen reorientation law. -/
structure OrientedGraphIso (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E') where
  vertices : V ≃ V'
  edges : E ≃ E'
  src : ∀ e, H.src (edges e)=vertices (G.src e)
  tgt : ∀ e, H.tgt (edges e)=vertices (G.tgt e)

omit [DecidableEq E] [DecidableEq E'] in
def OrientedGraphIso.symm {G : CubicMultiGraph V E} {H : CubicMultiGraph V' E'}
    (i : OrientedGraphIso G H) : OrientedGraphIso H G where
  vertices := i.vertices.symm
  edges := i.edges.symm
  src := fun e=>by
    have h := congrArg i.vertices.symm (i.src (i.edges.symm e))
    simpa using h.symm
  tgt := fun e=>by
    have h := congrArg i.vertices.symm (i.tgt (i.edges.symm e))
    simpa using h.symm

theorem orientedIso_witness_forward {G : CubicMultiGraph V E} {H : CubicMultiGraph V' E'}
    (i : OrientedGraphIso G H) {k:ℕ} (h:ActiveComplementWitness G k) :
    ActiveComplementWitness H k := by
  classical
  obtain ⟨Ms,fs,hM,hF,hk,hNZ⟩ := h
  let N (j:Fin 6) := (Ms j).map i.edges.toEmbedding
  let gs (j:Fin 6) (e:E') := fs j (i.edges.symm e)
  have hInc (e:E) (v:V) : Incident H (i.edges e) (i.vertices v) ↔ Incident G e v := by
    simp [Incident,i.src,i.tgt]
  have hMem (j:Fin 6) (e:E) : i.edges e∈N j ↔ e∈Ms j := by simp [N]
  have hcover : BFCover H N := by
    constructor
    · intro j v
      obtain ⟨w,rfl⟩ := i.vertices.surjective v
      have he : (N j).filter (fun e=>Incident H e (i.vertices w)) =
          ((Ms j).filter (fun e=>Incident G e w)).map i.edges.toEmbedding := by
        ext e
        obtain ⟨a,rfl⟩ := i.edges.surjective e
        simp [Finset.mem_filter,hInc,hMem]
      rw [he,Finset.card_map]; exact hM.1 j w
    · intro e
      obtain ⟨a,rfl⟩ := i.edges.surjective e
      simpa [hMem] using hM.2 a
  have hflow (j:Fin 6) : Flow H (gs j) := by
    intro v
    obtain ⟨w,rfl⟩ := i.vertices.surjective v
    rw [← Equiv.sum_comp i.edges]
    simpa [gs,i.src,i.tgt] using (hF j).1 w
  apply (activeComplementWitness_iff_nonvanishing H k).mpr
  refine ⟨N,gs,hcover,?_,?_,?_⟩
  · intro j
    refine ⟨hflow j,?_⟩
    intro e he
    obtain ⟨a,rfl⟩ := i.edges.surjective e
    simpa [gs] using (hF j).2 a ((hMem j a).mp he)
  · have he (j:Fin 6) : gs j=0 ↔ fs j=0 := by
      constructor
      · intro h
        funext e
        simpa [gs] using congrFun h (i.edges e)
      · intro h; funext e; simp [gs,h]
    simpa [he] using hk
  · intro e
    exact hNZ.2 (i.edges.symm e)

theorem orientedIso_witness_iff {G : CubicMultiGraph V E} {H : CubicMultiGraph V' E'}
    (i : OrientedGraphIso G H) (k:ℕ) :
    ActiveComplementWitness G k ↔ ActiveComplementWitness H k :=
  ⟨orientedIso_witness_forward i, orientedIso_witness_forward i.symm⟩

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

instance (G : CubicMultiGraph V E) (S:Finset V) (e:E) : Decidable (TouchesSide G S e) := by
  unfold TouchesSide; infer_instance

abbrev CapVertex (S:Finset V) := Option {v:V // v∈S}
abbrev CapEdge (G:CubicMultiGraph V E) (S:Finset V) := {e:E // TouchesSide G S e}

def capEndpoint (S:Finset V) (v:V) : CapVertex S :=
  if h:v∈S then some ⟨v,h⟩ else none

omit [Fintype V] in
theorem capEndpoint_none_iff (S:Finset V) (v:V) : capEndpoint S v=none ↔ v∉S := by
  by_cases h:v∈S <;> simp [capEndpoint,h]

omit [Fintype V] in
theorem capEndpoint_some_iff (S:Finset V) (x:V) (v:{v:V // v∈S}) :
    capEndpoint S x=some v ↔ x=v.val := by
  by_cases h:x∈S
  · simp only [capEndpoint,h,dite_true,Option.some.injEq]
    exact Subtype.ext_iff
  · simp [capEndpoint,h]
    intro he; exact h (he.symm ▸ v.property)

def capEdgeEmbedding (G:CubicMultiGraph V E) (S:Finset V) : CapEdge G S ↪ E :=
  ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype V] [DecidableEq E] in
theorem capSide_filter_map (G:CubicMultiGraph V E) (S:Finset V)
    (p:E→Prop) [DecidablePred p] :
    ((Finset.univ : Finset (CapEdge G S)).filter fun e=>p e.val).map (capEdgeEmbedding G S) =
      Finset.univ.filter (fun e=>TouchesSide G S e ∧ p e) := by
  ext e
  simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property,ha⟩
  · rintro ⟨h,hp⟩
    exact ⟨⟨e,h⟩,hp,rfl⟩

/-- Genuine cubic cap of one side of a 3-edge cut. Each internal edge
retains its occurrence; each crossing edge receives the single fresh
cap vertex as its missing endpoint, preserving its original orientation. -/
def threeCutCap (G:CubicMultiGraph V E) (S:Finset V) (hc:(cutEdges G S).card=3) :
    CubicMultiGraph (CapVertex S) (CapEdge G S) where
  src e := capEndpoint S (G.src e.val)
  tgt e := capEndpoint S (G.tgt e.val)
  loopless e := by
    intro he
    rcases e.property with hs|ht
    · have h : capEndpoint S (G.src e.val)=some ⟨G.src e.val,hs⟩ := by simp [capEndpoint,hs]
      have ht' := (capEndpoint_some_iff S _ ⟨G.src e.val,hs⟩).mp (he.symm.trans h)
      exact G.loopless e.val ht'.symm
    · have h : capEndpoint S (G.tgt e.val)=some ⟨G.tgt e.val,ht⟩ := by simp [capEndpoint,ht]
      have hs' := (capEndpoint_some_iff S _ ⟨G.tgt e.val,ht⟩).mp (he.trans h)
      exact G.loopless e.val hs'
  degree w := by
    cases w with
    | none =>
      have he : (Finset.univ.filter (fun e : CapEdge G S=>
          capEndpoint S (G.src e.val)=none ∨ capEndpoint S (G.tgt e.val)=none)).map (capEdgeEmbedding G S)
          = cutEdges G S := by
        rw [capSide_filter_map G S (fun e=>capEndpoint S (G.src e)=none ∨ capEndpoint S (G.tgt e)=none)]
        ext e
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,capEndpoint_none_iff,
          TouchesSide,cutEdges,Crosses]
        tauto
      rw [← Finset.card_map (f:=capEdgeEmbedding G S),he,hc]
    | some w =>
      have he : (Finset.univ.filter (fun e : CapEdge G S=>
          capEndpoint S (G.src e.val)=some w ∨ capEndpoint S (G.tgt e.val)=some w)).map (capEdgeEmbedding G S)
          = Finset.univ.filter (fun e=>G.src e=w.val ∨ G.tgt e=w.val) := by
        rw [capSide_filter_map G S (fun e=>capEndpoint S (G.src e)=some w ∨ capEndpoint S (G.tgt e)=some w)]
        ext e
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,capEndpoint_some_iff,TouchesSide]
        constructor
        · exact And.right
        · intro h
          refine ⟨?_,h⟩
          rcases h with h|h
          · exact Or.inl (h.symm ▸ w.property)
          · exact Or.inr (h.symm ▸ w.property)
      rw [←Finset.card_map (f:=capEdgeEmbedding G S),he]
      exact G.degree w.val

def capExtendMatching (G:CubicMultiGraph V E) (S:Finset V) (M:Finset (CapEdge G S)) : Finset E :=
  M.map (capEdgeEmbedding G S)

def capExtendCurrent (G:CubicMultiGraph V E) (S:Finset V) (f:CapEdge G S→ZMod 5) : E→ZMod 5 :=
  fun e=>if h:TouchesSide G S e then f ⟨e,h⟩ else 0

omit [Fintype V] [DecidableEq E] in
theorem capExtendMatching_mem (G:CubicMultiGraph V E) (S:Finset V)
    (M:Finset (CapEdge G S)) (e:CapEdge G S) :
    e.val∈capExtendMatching G S M ↔ e∈M := by
  change capEdgeEmbedding G S e ∈ M.map (capEdgeEmbedding G S) ↔ e∈M
  simp

omit [Fintype V] [DecidableEq E] in
theorem capExtendCurrent_apply (G:CubicMultiGraph V E) (S:Finset V)
    (f:CapEdge G S→ZMod 5) (e:CapEdge G S) :
    capExtendCurrent G S f e.val=f e := by
  simp [capExtendCurrent,e.property]

omit [Fintype V] in
theorem capWitness_to_side (G:CubicMultiGraph V E) (S:Finset V) (hc:(cutEdges G S).card=3)
    (I:Finset (Fin 6)) (Ms:Fin 6→Finset (CapEdge G S)) (fs:Fin 6→CapEdge G S→ZMod 5)
    (hm:BFCover (threeCutCap G S hc) Ms)
    (hf:∀i, ComplementSupported (threeCutCap G S hc) (Ms i) (fs i))
    (hi:∀i, i∉I → fs i=0)
    (hn:∀e,(∑i,fs i e)≠0) :
    CutSideWitness G S I (fun i=>capExtendMatching G S (Ms i))
      (fun i=>capExtendCurrent G S (fs i)) := by
  classical
  let H := threeCutCap G S hc
  have he (e:CapEdge G S) (v:{v:V // v∈S}) :
      Incident H e (some v) ↔ Incident G e.val v.val := by
    change (capEndpoint S (G.src e.val)=some v ∨ capEndpoint S (G.tgt e.val)=some v) ↔ _
    simp only [capEndpoint_some_iff,Incident]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i v hv
    let w : {v:V // v∈S} := ⟨v,hv⟩
    have heq : (capExtendMatching G S (Ms i)).filter (fun e=>Incident G e v) =
        ((Ms i).filter (fun e=>Incident H e (some w))).map (capEdgeEmbedding G S) := by
      unfold capExtendMatching
      rw [Finset.filter_map]
      congr 1
      ext e
      simp [Finset.mem_filter,Function.comp_def,capEdgeEmbedding,he,w]
      exact Finset.mem_filter
    rw [heq,Finset.card_map]
    exact hm.1 i (some w)
  · intro e ht
    let a : CapEdge G S := ⟨e,ht⟩
    simpa only [←capExtendMatching_mem G S] using hm.2 a
  · intro i v hv
    let w : {v:V // v∈S} := ⟨v,hv⟩
    let t (e:E) := ((if G.src e=v then capExtendCurrent G S (fs i) e else 0) -
      (if G.tgt e=v then capExtendCurrent G S (fs i) e else 0))
    change (∑ e,t e)=0
    let A : Finset E := Finset.univ.map (capEdgeEmbedding G S)
    have hA : ∀ e, e∉A → ¬TouchesSide G S e := by
      intro e hn ht
      exact hn (Finset.mem_map.mpr ⟨⟨e,ht⟩,Finset.mem_univ _,rfl⟩)
    calc
      _ = ∑ e∈A,t e := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ he
        simp [t,capExtendCurrent,hA e he]
      _ = ∑ e : CapEdge G S, t e.val := by
        rw [Finset.sum_map]
        rfl
      _ = ∑ e : CapEdge G S, ((if H.src e=some w then fs i e else 0)-
          (if H.tgt e=some w then fs i e else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        change t e.val = ((if capEndpoint S (G.src e.val)=some w then fs i e else 0)-
          (if capEndpoint S (G.tgt e.val)=some w then fs i e else 0))
        simp [t,capEndpoint_some_iff,capExtendCurrent_apply,w]
      _ = 0 := (hf i).1 (some w)
  · intro i e ht heM
    let a : CapEdge G S := ⟨e,ht⟩
    have h' : a∈Ms i := (capExtendMatching_mem G S (Ms i) a).mp heM
    simpa only [←capExtendCurrent_apply G S] using (hf i).2 a h'
  · intro i e hi' ht
    simp [capExtendCurrent,ht,hi i hi']
  · intro e ht
    let a : CapEdge G S := ⟨e,ht⟩
    simpa only [←capExtendCurrent_apply G S] using hn a

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem cutEdges_complement (G:CubicMultiGraph V E) (S:Finset V) :
    cutEdges G (Finset.univ\S)=cutEdges G S := by
  ext e
  simp [cutEdges,Crosses]
  tauto

omit [Fintype V] [DecidableEq E] in
theorem crosses_left_touch (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) : TouchesSide G S e := by
  rcases he with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

omit [DecidableEq E] in
theorem crosses_right_touch (G:CubicMultiGraph V E) (S:Finset V) (e:E)
    (he:Crosses G S e) : TouchesSide G (Finset.univ\S) e := by
  rcases he with h|h
  · exact Or.inr (by simpa using h.2)
  · exact Or.inl (by simpa using h.2)

/-- If two actual capped cubic graphs have compatible six matching signatures
and current values at their three ports (in the inherited original edge
orientation), the original graph has the corresponding active-current witness.
No assumption of universal existence or alignment of capped solutions is made. -/
theorem threeCutCaps_glue (G:CubicMultiGraph V E) (S:Finset V) (hc:(cutEdges G S).card=3)
    (I:Finset (Fin 6)) {k:ℕ} (hI:I.card≤k)
    (M : Fin 6→Finset (CapEdge G S)) (f : Fin 6→CapEdge G S→ZMod 5)
    (N : Fin 6→Finset (CapEdge G (Finset.univ\S))) (g : Fin 6→CapEdge G (Finset.univ\S)→ZMod 5)
    (hM : BFCover (threeCutCap G S hc) M)
    (hN : BFCover (threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])) N)
    (hf : ∀ i, ComplementSupported (threeCutCap G S hc) (M i) (f i))
    (hg : ∀ i, ComplementSupported (threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])) (N i) (g i))
    (hfi : ∀ i, i∉I → f i=0) (hgi : ∀ i, i∉I → g i=0)
    (hnf : ∀ e,(∑ i,f i e)≠0) (hng : ∀ e,(∑ i,g i e)≠0)
    (hmatch : ∀ i e (he:Crosses G S e),
      (⟨e,crosses_left_touch G S e he⟩:CapEdge G S)∈M i ↔
      (⟨e,crosses_right_touch G S e he⟩:CapEdge G (Finset.univ\S))∈N i)
    (hcur : ∀ i e (he:Crosses G S e),
      f i ⟨e,crosses_left_touch G S e he⟩=g i ⟨e,crosses_right_touch G S e he⟩) :
    ActiveComplementWitness G k := by
  have hc' : (cutEdges G (Finset.univ\S)).card=3 := by rwa [cutEdges_complement]
  apply compatible_cut_gluing G S I hI
    (fun i=>capExtendMatching G S (M i))
    (fun i=>capExtendMatching G (Finset.univ\S) (N i))
    (fun i=>capExtendCurrent G S (f i))
    (fun i=>capExtendCurrent G (Finset.univ\S) (g i))
    (capWitness_to_side G S hc I M f hM hf hfi hnf)
    (capWitness_to_side G (Finset.univ\S) hc' I N g hN hg hgi hng)
  · intro i e he
    let l : CapEdge G S := ⟨e,crosses_left_touch G S e he⟩
    let r : CapEdge G (Finset.univ\S) := ⟨e,crosses_right_touch G S e he⟩
    exact (capExtendMatching_mem G S (M i) l).trans
      ((hmatch i e he).trans (capExtendMatching_mem G _ (N i) r).symm)
  · intro i e he
    let l : CapEdge G S := ⟨e,crosses_left_touch G S e he⟩
    let r : CapEdge G (Finset.univ\S) := ⟨e,crosses_right_touch G S e he⟩
    exact (capExtendCurrent_apply G S (f i) l).trans
      ((hcur i e he).trans (capExtendCurrent_apply G _ (g i) r).symm)

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem threeCutCap_bridgeless (G:CubicMultiGraph V E) (S:Finset V)
    (hc:(cutEdges G S).card=3) (hb:Bridgeless G) : Bridgeless (threeCutCap G S hc) := by
  intro e
  let H := threeCutCap G S hc
  let R (x y : V) := ∃ g:E, g≠e.val ∧ ((G.src g=x ∧ G.tgt g=y)∨(G.tgt g=x ∧ G.src g=y))
  let R' (x y:CapVertex S) := ∃ g:CapEdge G S, g≠e ∧ ((H.src g=x ∧ H.tgt g=y)∨(H.tgt g=x ∧ H.src g=y))
  have step (x y:V) (h:R x y) : Relation.ReflTransGen R' (capEndpoint S x) (capEndpoint S y) := by
    obtain ⟨g,hne,hends⟩ := h
    by_cases hg:TouchesSide G S g
    · apply Relation.ReflTransGen.single
      refine ⟨⟨g,hg⟩,fun he=>hne (congrArg Subtype.val he),?_⟩
      rcases hends with ⟨hs,ht⟩|⟨ht,hs⟩
      · exact Or.inl ⟨congrArg (capEndpoint S) hs,congrArg (capEndpoint S) ht⟩
      · exact Or.inr ⟨congrArg (capEndpoint S) ht,congrArg (capEndpoint S) hs⟩
    · have hs:G.src g∉S := fun h=>hg (Or.inl h)
      have ht:G.tgt g∉S := fun h=>hg (Or.inr h)
      have hsrc := (capEndpoint_none_iff S _).mpr hs
      have htgt := (capEndpoint_none_iff S _).mpr ht
      have heq : capEndpoint S x=capEndpoint S y := by
        rcases hends with ⟨h1,h2⟩|⟨h1,h2⟩
        · rw [←h1,←h2,hsrc,htgt]
        · rw [←h1,←h2,hsrc,htgt]
      rw [heq]
  have lift {x y:V} (h:Relation.ReflTransGen R x y) :
      Relation.ReflTransGen R' (capEndpoint S x) (capEndpoint S y) := by
    induction h with
    | refl => exact .refl
    | tail _ hlast ih => exact ih.trans (step _ _ hlast)
  exact lift (hb e.val)

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
universe u v

theorem equalFiberCounts_align {A B : Type*} [Fintype A] [DecidableEq B]
    (p q : A→B) (h : ∀ b, (Finset.univ.filter fun a=>p a=b).card =
      (Finset.univ.filter fun a=>q a=b).card) :
    ∃ π : Equiv.Perm A, ∀ a, q (π a)=p a := by
  classical
  have hc (b:B) : Fintype.card {a:A // p a=b}=Fintype.card {a:A // q a=b} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h b
  let e (b:B) : {a:A // p a=b} ≃ {a:A // q a=b} :=
    Fintype.equivOfCardEq (hc b)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem threePort_pairPartitions_align (p q:Fin 6→Fin 3)
    (hp:∀ b,(Finset.univ.filter fun i=>p i=b).card=2)
    (hq:∀ b,(Finset.univ.filter fun i=>q i=b).card=2) :
    ∃ π : Equiv.Perm (Fin 6), ∀ i,q (π i)=p i :=
  equalFiberCounts_align p q (fun b=>(hp b).trans (hq b).symm)

/-- Row-label alignment depends only on the incidence partition of the three
ports, without any assumption about current values. -/
theorem portMatchingSignatures_align {E:Type v} [DecidableEq E]
    (P:Finset E) (M N:Fin 6→Finset E)
    (hM:∀ i,(M i∩P).card=1) (hN:∀ i,(N i∩P).card=1)
    (hMc:∀ e∈P,(Finset.univ.filter fun i=>e∈M i).card=2)
    (hNc:∀ e∈P,(Finset.univ.filter fun i=>e∈N i).card=2) :
    ∃ π:Equiv.Perm (Fin 6), ∀ i e, e∈P → (e∈M i ↔ e∈N (π i)) := by
  classical
  choose p hp using fun i=>(Finset.card_eq_one.mp (hM i))
  choose q hq using fun i=>(Finset.card_eq_one.mp (hN i))
  have hpe (i:Fin 6) (e:E) : p i=e ↔ e∈M i ∧ e∈P := by
    have he := congrArg (fun s:Finset E=> e∈s) (hp i)
    simpa [eq_comm] using he.symm.to_iff
  have hqe (i:Fin 6) (e:E) : q i=e ↔ e∈N i ∧ e∈P := by
    have he := congrArg (fun s:Finset E=> e∈s) (hq i)
    simpa [eq_comm] using he.symm.to_iff
  have hc (e:E) : (Finset.univ.filter fun i=>p i=e).card =
      (Finset.univ.filter fun i=>q i=e).card := by
    by_cases he:e∈P
    · have hm : (Finset.univ.filter fun i=>p i=e) = Finset.univ.filter (fun i=>e∈M i) := by
        ext i; simp [hpe,he]
      have hn : (Finset.univ.filter fun i=>q i=e) = Finset.univ.filter (fun i=>e∈N i) := by
        ext i; simp [hqe,he]
      rw [hm,hn,hMc e he,hNc e he]
    · have hm : (Finset.univ.filter fun i=>p i=e) = ∅ := by ext; simp [hpe,he]
      have hn : (Finset.univ.filter fun i=>q i=e) = ∅ := by ext; simp [hqe,he]
      rw [hm,hn]
  obtain ⟨π,hπ⟩ := equalFiberCounts_align p q hc
  refine ⟨π,fun i e he=>?_⟩
  have h1 := hpe i e
  have h2 := hqe (π i) e
  rw [hπ i] at h2
  simpa [he] using h1.symm.trans h2

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
universe u v

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The linear space of all six labelled currents with prescribed allowed layers. -/
def CurrentSpace (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E) (I : Finset (Fin 6)) :
    Submodule (ZMod 5) (Fin 6 → E → ZMod 5) where
  carrier := {fs | (∀ i, ComplementSupported G (Ms i) (fs i)) ∧ ∀ i ∉ I, fs i = 0}
  zero_mem' := by
    constructor
    · intro i
      constructor
      · intro v
        simp
      · intro e _
        rfl
    · intro i _
      rfl
  add_mem' := by
    rintro f g ⟨hf,hfI⟩ ⟨hg,hgI⟩
    refine ⟨?_,?_⟩
    · intro i
      exact ⟨flow_add G (hf i).1 (hg i).1, fun e he => by
        change f i e + g i e = 0
        simp [(hf i).2 e he,(hg i).2 e he]⟩
    · intro i hi
      change f i + g i = 0
      simp [hfI i hi,hgI i hi]
  smul_mem' := by
    rintro a f ⟨hf,hfI⟩
    refine ⟨?_,?_⟩
    · intro i
      exact ⟨flow_scale G (f i) (hf i).1 a, fun e he => by
        change a * f i e = 0
        simp [(hf i).2 e he]⟩
    · intro i hi
      change a • f i = 0
      simp [hfI i hi]

omit [DecidableEq E] in
theorem currentSpace_mem (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E)
    (I : Finset (Fin 6)) (fs : Fin 6 → E → ZMod 5) :
    fs ∈ CurrentSpace G Ms I ↔
      (∀ i, ComplementSupported G (Ms i) (fs i)) ∧ ∀ i ∉ I, fs i = 0 := Iff.rfl

/-- The actual edge evaluation of the sum on the constrained current space. -/
def edgeEvaluation (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E)
    (I : Finset (Fin 6)) (e : E) :
    CurrentSpace G Ms I →ₗ[ZMod 5] ZMod 5 where
  toFun fs := ∑ i, fs.val i e
  map_add' f g := by
    change (∑ i : Fin 6, (f.val i e + g.val i e)) = _
    exact Finset.sum_add_distrib
  map_smul' a f := by
    change (∑ i : Fin 6, a * f.val i e) = a * _
    rw [Finset.mul_sum]

def edgeHyperplane (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E)
    (I : Finset (Fin 6)) (e : E) :
    Submodule (ZMod 5) (CurrentSpace G Ms I) :=
  LinearMap.ker (edgeEvaluation G Ms I e)

def HyperplanesDoNotCover (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E)
    (I : Finset (Fin 6)) : Prop :=
  ∃ x : CurrentSpace G Ms I, ∀ e, x ∉ edgeHyperplane G Ms I e

omit [DecidableEq E] in
theorem hyperplane_noncover_iff (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E)
    (I : Finset (Fin 6)) :
    HyperplanesDoNotCover G Ms I ↔
      ∃ fs : Fin 6 → E → ZMod 5, fs ∈ CurrentSpace G Ms I ∧ ∀ e, (∑ i, fs i e) ≠ 0 := by
  constructor
  · rintro ⟨⟨fs,hfs⟩,h⟩
    exact ⟨fs,hfs,fun e => h e⟩
  · rintro ⟨fs,hfs,h⟩
    exact ⟨⟨fs,hfs⟩,fun e => h e⟩

theorem active_iff_hyperplanes (G : CubicMultiGraph V E) (k : ℕ) :
    ActiveComplementWitness G k ↔
      ∃ (Ms : Fin 6 → Finset E) (I : Finset (Fin 6)),
        BFCover G Ms ∧ I.card ≤ k ∧ HyperplanesDoNotCover G Ms I := by
  classical
  rw [activeComplementWitness_iff_nonvanishing]
  constructor
  · rintro ⟨Ms,fs,hM,hf,hk,hn⟩
    let I := Finset.univ.filter (fun i => fs i ≠ 0)
    refine ⟨Ms,I,hM,hk,(hyperplane_noncover_iff G Ms I).mpr ⟨fs,?_,hn⟩⟩
    apply (currentSpace_mem G Ms I fs).mpr
    refine ⟨hf,fun i hi => ?_⟩
    simpa [I] using hi
  · rintro ⟨Ms,I,hm,hI,h⟩
    obtain ⟨fs,hf,hn⟩ := (hyperplane_noncover_iff G Ms I).mp h
    obtain ⟨hf0,hfI⟩ := (currentSpace_mem G Ms I fs).mp hf
    refine ⟨Ms,fs,hm,hf0,?_,hn⟩
    exact (Finset.card_le_card (by
      intro i hi
      by_contra hni
      exact (Finset.mem_filter.mp hi).2 (hfI i hni))).trans hI

/-- A single edge evaluation is nontrivial exactly when some allowed complement contains it.
This is a pointwise test, not the simultaneous feasibility of all edge constraints. -/
theorem edgeEvaluation_nonzero_iff [Fintype V] (G : CubicMultiGraph V E)
    (Ms : Fin 6 → Finset E) (hm : BFCover G Ms) (I : Finset (Fin 6)) (e : E) :
    (∃ x : CurrentSpace G Ms I, edgeEvaluation G Ms I e x ≠ 0) ↔
      ∃ i ∈ I, e ∉ Ms i := by
  classical
  constructor
  · rintro ⟨⟨fs,hfs⟩,hn⟩
    obtain ⟨hf,hI⟩ := (currentSpace_mem G Ms I fs).mp hfs
    by_contra! hall
    apply hn
    change (∑ i, fs i e)=0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ I
    · exact (hf i).2 e (hall i hi)
    · simp [hI i hi]
  · rintro ⟨i,hi,he⟩
    obtain ⟨f,hf,hfull⟩ := perfectMatching_complement_signedFlow G (Ms i) (hm.1 i)
    let fs : Fin 6 → E → ZMod 5 := fun j => if j=i then f else 0
    have hfs : fs ∈ CurrentSpace G Ms I := by
      apply (currentSpace_mem G Ms I fs).mpr
      constructor
      · intro j
        by_cases hj : j=i
        · subst j
          simpa [fs] using hf
        · simp only [fs,ite_eq_right hj]
          exact ⟨by intro v; simp,fun _ _ => rfl⟩
      · intro j hj
        have hji : j≠i := fun h => hj (h ▸ hi)
        simp [fs,hji]
    refine ⟨⟨fs,hfs⟩,?_⟩
    have hsum : (∑ j, fs j e) = f e := by
      rw [Finset.sum_eq_single i]
      · simp [fs]
      · intro j _ hj
        simp [fs,hj]
      · simp
    change (∑ j, fs j e) ≠ 0
    rw [hsum]
    rcases hfull e he with h1|h1 <;> rw [h1] <;> decide

theorem three_active_every_edge_complement (G : CubicMultiGraph V E)
    (Ms : Fin 6 → Finset E) (hm : BFCover G Ms) (I : Finset (Fin 6))
    (hI : 3 ≤ I.card) (e : E) : ∃ i ∈ I, e ∉ Ms i := by
  classical
  by_contra! h
  have hsub : I ⊆ Finset.univ.filter (fun i => e∈Ms i) := by
    intro i hi
    simp [h i hi]
  have hc := Finset.card_le_card hsub
  rw [hm.2 e] at hc
  omega

theorem three_edgeHyperplane_proper [Fintype V] (G : CubicMultiGraph V E)
    (Ms : Fin 6 → Finset E) (hm : BFCover G Ms) (I : Finset (Fin 6))
    (hI : 3 ≤ I.card) (e : E) : edgeHyperplane G Ms I e ≠ ⊤ := by
  obtain ⟨x,hx⟩ := (edgeEvaluation_nonzero_iff G Ms hm I e).mpr
    (three_active_every_edge_complement G Ms hm I hI e)
  intro he
  apply hx
  have hx' : x ∈ edgeHyperplane G Ms I e := by rw [he]; exact Submodule.mem_top
  exact hx'

/-- Six genuine linear hyperplanes can cover the entire two-dimensional F5 space.
The vertical line is indexed by 5, and the other five are slopes 0,...,4. -/
def pencilFunctional (i : Fin 6) : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 where
  toFun x := if i.val=5 then x 0 else x 1 - (i.val : ZMod 5)*x 0
  map_add' x y := by
    split_ifs
    · rfl
    · simp; ring
  map_smul' a x := by
    split_ifs
    · rfl
    · simp; ring

theorem pencil_each_proper (i : Fin 6) : LinearMap.ker (pencilFunctional i) ≠ ⊤ := by
  have h : ∀ i : Fin 6, ∃ x : Fin 2 → ZMod 5, pencilFunctional i x ≠ 0 := by decide
  obtain ⟨x,hx⟩ := h i
  intro he
  apply hx
  have hm : x ∈ LinearMap.ker (pencilFunctional i) := by rw [he]; exact Submodule.mem_top
  exact hm

theorem pencil_covers : ∀ x : Fin 2 → ZMod 5, ∃ i : Fin 6, pencilFunctional i x=0 := by
  decide

theorem flower_proper_hyperplanes_cover :
    (∀ e, edgeHyperplane flowerJ5 flowerJ5Matchings {0,2,3} e ≠ ⊤) ∧
      ¬ HyperplanesDoNotCover flowerJ5 flowerJ5Matchings {0,2,3} := by
  constructor
  · intro e
    exact three_edgeHyperplane_proper flowerJ5 flowerJ5Matchings flowerJ5BF {0,2,3} (by decide) e
  · intro h
    obtain ⟨fs,hm,hn⟩ := (hyperplane_noncover_iff flowerJ5 flowerJ5Matchings {0,2,3}).mp h
    obtain ⟨hf,hI⟩ := (currentSpace_mem flowerJ5 flowerJ5Matchings {0,2,3} fs).mp hm
    have h1 := hI 1 (by decide)
    have h4 := hI 4 (by decide)
    have h5 := hI 5 (by decide)
    apply flowerJ5_fixedTripleObstruction (fs 0) (fs 2) (fs 3) (hf 0) (hf 2) (hf 3)
    intro e
    simpa [Fin.sum_univ_succ,h1,h4,h5,add_assoc] using hn e

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open scoped BigOperators
universe w t

def projectiveEval (a b : ZMod 5) (j : Fin 6) : ZMod 5 :=
  if j.val=5 then b else a+(j.val : ZMod 5)*b

theorem projectiveEval_root_unique :
    ∀ (a b : ZMod 5) (i j : Fin 6), (a≠0 ∨ b≠0) →
      projectiveEval a b i=0 → projectiveEval a b j=0 → i=j := by
  decide

theorem projectiveLine_avoid {M : Type w} [AddCommGroup M] [Module (ZMod 5) M]
    {I : Type t} [DecidableEq I] (S : Finset I) (f : I → M →ₗ[ZMod 5] ZMod 5)
    (hS : S.card ≤ 5) (x y : M) (hxy : ∀ i∈S, f i x ≠ 0 ∨ f i y ≠ 0) :
    ∃ z : M, ∀ i∈S, f i z ≠ 0 := by
  classical
  let bad : I → Fin 6 := fun i =>
    if h : ∃ j : Fin 6, projectiveEval (f i x) (f i y) j=0 then Classical.choose h else 0
  have hbad (i : I) (hi : i∈S) (j : Fin 6)
      (hj : projectiveEval (f i x) (f i y) j=0) : bad i=j := by
    have he : ∃ j : Fin 6, projectiveEval (f i x) (f i y) j=0 := ⟨j,hj⟩
    unfold bad
    rw [dite_eq_left he]
    exact projectiveEval_root_unique _ _ _ _ (hxy i hi) (Classical.choose_spec he) hj
  have hsize : (S.image bad).card < Fintype.card (Fin 6) := by
    have hh := Finset.card_image_le (s:=S) (f:=bad)
    simp only [Fintype.card_fin]
    omega
  have hex : ∃ j : Fin 6, j ∉ S.image bad := by
    by_contra! hh
    have hc := Finset.card_le_card (show (Finset.univ : Finset (Fin 6)) ⊆ S.image bad from
      fun j _ => hh j)
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨j,hj⟩ := hex
  let z := if j.val=5 then y else x+(j.val : ZMod 5) • y
  refine ⟨z,?_⟩
  intro i hi hzero
  have hz : f i z = projectiveEval (f i x) (f i y) j := by
    simp only [z,projectiveEval]
    split_ifs <;> simp
  apply hj
  exact Finset.mem_image.mpr ⟨i,hi,hbad i hi j (hz ▸ hzero)⟩

/-- Sharp small-family avoidance for arbitrary vector spaces over F5. -/
theorem five_hyperplanes_do_not_cover {M : Type w} [AddCommGroup M] [Module (ZMod 5) M]
    {I : Type t} [DecidableEq I] (S : Finset I) (f : I → M →ₗ[ZMod 5] ZMod 5)
    (hS : S.card ≤ 5) (h : ∀ i∈S, ∃ x : M, f i x ≠ 0) :
    ∃ z : M, ∀ i∈S, f i z ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    have hs : s.card ≤ 5 := by rw [Finset.card_insert_of_notMem ha] at hS; omega
    obtain ⟨x,hx⟩ := ih hs (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨y,hy⟩ := h a (Finset.mem_insert_self _ _)
    apply projectiveLine_avoid (insert a s) f hS x y
    intro i hi
    rcases Finset.mem_insert.mp hi with hEq|hm
    · subst i
      exact Or.inr hy
    · exact Or.inl (hx i hm)

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open scoped BigOperators

/-- Ordered outward currents at three cut ports, with the omitted port of each
active layer prescribed by its matching. -/
def BoundaryRow (om : Fin 3) (a : ZMod 5) : Fin 3 → ZMod 5 :=
  if om=0 then ![0,a,-a] else if om=1 then ![-a,0,a] else ![a,-a,0]

theorem boundaryRow_valid (om : Fin 3) (a : ZMod 5) :
    BoundaryRow om a om = 0 ∧ ∑ j, BoundaryRow om a j = 0 := by
  fin_cases om <;> simp [BoundaryRow,Fin.sum_univ_succ]

theorem boundaryRow_complete (om : Fin 3) (f : Fin 3 → ZMod 5)
    (hzero : f om=0) (hsum : ∑ j, f j=0) : ∃ a, f = BoundaryRow om a := by
  have hs : f 0+f 1+f 2=0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hsum
  fin_cases om
  · refine ⟨f 1,?_⟩
    funext j
    fin_cases j <;> simp [BoundaryRow] at *
    · exact hzero
    · linear_combination hs - hzero
  · refine ⟨f 2,?_⟩
    funext j
    fin_cases j <;> simp [BoundaryRow] at *
    · linear_combination hs - hzero
    · exact hzero
  · refine ⟨f 0,?_⟩
    funext j
    fin_cases j <;> simp [BoundaryRow] at *
    · linear_combination hs - hzero
    · exact hzero

def boundaryA : Fin 3 → Fin 3 → ZMod 5 := fun i => BoundaryRow i (![1,2,3] i)
def boundaryB : Fin 3 → Fin 3 → ZMod 5 := fun i => BoundaryRow i (![2,3,4] i)

theorem aggregate_cut_data_insufficient :
    (∀ j, (∑ i, boundaryA i j) = (∑ i, boundaryB i j) ∧ (∑ i, boundaryA i j)≠0) ∧
      (∀ i, boundaryA i i=0 ∧ boundaryB i i=0 ∧
        (∑ j, boundaryA i j)=0 ∧ (∑ j, boundaryB i j)=0) ∧
      ¬ (∃ a : ZMod 5, a≠0 ∧ ∃ p : Equiv.Perm (Fin 3),
        (∀ i, p i=i) ∧ ∀ i j, boundaryA i j=a*boundaryB (p i) j) := by
  constructor
  · decide
  constructor
  · decide
  · rintro ⟨a,ha,p,hp,h⟩
    have h01 := h 0 1
    have h12 := h 1 2
    rw [hp 0] at h01
    rw [hp 1] at h12
    have hcontra : ∀ a : ZMod 5, boundaryA 0 1=a*boundaryB 0 1 →
        boundaryA 1 2=a*boundaryB 1 2 → False := by decide
    exact hcontra a h01 h12

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators

def multiCutCover : Fin 6 → Finset (Fin 15) := ![
  {2,4,6,8,9},{0,5,9,10,12},{1,3,8,10,13},
  {0,6,7,11,13},{1,4,5,11,14},{2,3,7,12,14}]

def multiCutA : Fin 6 → Fin 15 → ZMod 5 := ![
  ![0,0,0,0,0,0,0,0,0,0,2,3,2,3,2],
  ![0,1,4,4,1,0,4,4,1,0,0,4,0,1,4],
  ![1,0,4,0,1,3,2,3,0,3,0,4,1,0,2],
  0,0,0]

def multiCutB : Fin 6 → Fin 15 → ZMod 5 := ![
  ![0,0,0,0,0,0,0,0,0,0,4,1,4,1,4],
  ![0,4,1,4,1,0,4,1,4,0,0,1,0,1,4],
  ![3,0,2,0,3,1,4,1,0,1,0,2,3,0,4],
  0,0,0]

def MultiCutCurrent (fs : Fin 6 → Fin 15 → ZMod 5) : Prop :=
  (∀ i, ComplementSupported petersenGraph (multiCutCover i) (fs i)) ∧
  (∀ i : Fin 6, (3 : Nat) ≤ i.val → fs i=0) ∧
  NowhereZeroFlow petersenGraph (fun e => ∑ i, fs i e)

def AtCutZero (fs : Fin 6 → Fin 15 → ZMod 5) : Prop :=
  ∀ i : Fin 6, ∀ e ∈ ({0,1,2} : Finset (Fin 15)), fs i e=multiCutA i e

def AtCutTwo (fs : Fin 6 → Fin 15 → ZMod 5) : Prop :=
  ∀ i : Fin 6, ∀ e ∈ ({3,5,6} : Finset (Fin 15)), fs i e=multiCutB i e

theorem multiCutCover_valid : BFCover petersenGraph multiCutCover := by
  unfold BFCover IsPerfectMatching Incident
  decide

theorem multiCutA_valid : MultiCutCurrent multiCutA ∧ AtCutZero multiCutA := by
  unfold MultiCutCurrent AtCutZero ComplementSupported NowhereZeroFlow Flow
  decide

theorem multiCutB_valid : MultiCutCurrent multiCutB ∧ AtCutTwo multiCutB := by
  unfold MultiCutCurrent AtCutTwo ComplementSupported NowhereZeroFlow Flow
  decide

theorem petersen_multicut_joint_obstruction :
    ¬ ∃ fs, MultiCutCurrent fs ∧ AtCutZero fs ∧ AtCutTwo fs := by
  rintro ⟨fs,⟨hfs,hInactive,hNZ⟩,hA,hB⟩
  have ha0 : fs 0 1=0 := by
    exact hA 0 1 (by decide)
  have ha1 : fs 1 1=1 := by
    exact hA 1 1 (by decide)
  have hb2 : fs 2 5=1 := by
    exact hB 2 5 (by decide)
  have hz0 : fs 0 9=0 := (hfs 0).2 9 (by decide)
  have hz1 : fs 1 9=0 := (hfs 1).2 9 (by decide)
  have hz2 : fs 2 8=0 := (hfs 2).2 8 (by decide)
  have hc0 := (hfs 0).1 4
  have hc1 := (hfs 1).1 4
  have hc2 := (hfs 2).1 3
  simp [petersenGraph,Fin.sum_univ_succ] at hc0 hc1 hc2
  have hv0 : fs 0 7=0 := by linear_combination -hc0 - ha0 + hz0
  have hv1 : fs 1 7= -1 := by linear_combination -hc1 - ha1 + hz1
  have hv2 : fs 2 7=1 := by linear_combination hc2 + hb2 - hz2
  have h3 := hInactive 3 (by decide)
  have h4 := hInactive 4 (by decide)
  have h5 := hInactive 5 (by decide)
  apply hNZ.2 7
  simp [Fin.sum_univ_succ,hv0,hv1,hv2,h3,h4,h5]

theorem petersen_multicut_marginals_not_joint :
    (∃ fs, MultiCutCurrent fs ∧ AtCutZero fs) ∧
    (∃ fs, MultiCutCurrent fs ∧ AtCutTwo fs) ∧
    ¬ ∃ fs, MultiCutCurrent fs ∧ AtCutZero fs ∧ AtCutTwo fs :=
  ⟨⟨multiCutA,multiCutA_valid⟩,⟨multiCutB,multiCutB_valid⟩,petersen_multicut_joint_obstruction⟩

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators

def flowerNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def flowerPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if i.val=0 then ⟨n-1,by omega⟩ else ⟨i.val-1,by omega⟩

theorem flowerNext_prev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    flowerNext hn (flowerPrev hn i)=i := by
  apply Fin.ext
  unfold flowerNext flowerPrev
  split <;> simp_all
  all_goals first | omega | (split <;> simp_all <;> omega)

theorem flowerPrev_next {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    flowerPrev hn (flowerNext hn i)=i := by
  apply Fin.ext
  unfold flowerPrev flowerNext
  split <;> simp_all; omega

theorem flowerNext_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    flowerNext hn i ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  unfold flowerNext at hh
  split at hh <;> simp_all; omega

theorem flowerPrev_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    flowerPrev hn i ≠ i := by
  intro h
  have hh := congrArg (flowerNext hn) h
  rw [flowerNext_prev] at hh
  exact flowerNext_ne hn i hh.symm

theorem flowerSeam_prev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (flowerPrev hn i).val+1=n ↔ i.val=0 := by
  unfold flowerPrev
  split <;> simp_all <;> omega

def flowerTwist (j : Fin 4) : Fin 4 := if j=2 then 3 else if j=3 then 2 else j

def flowerFlip (j : Fin 3) : Fin 3 := if j=1 then 2 else if j=2 then 1 else j

theorem flowerFlip_inv (j : Fin 3) : flowerFlip (flowerFlip j)=j := by fin_cases j <;> decide

theorem flowerTwist_succ (j : Fin 3) : flowerTwist j.succ=(flowerFlip j).succ := by
  fin_cases j <;> decide

def flowerSpoke {n : ℕ} (i : Fin n) (j : Fin 3) : Fin n × Fin 6 := (i,⟨j.val,by omega⟩)

def flowerRail {n : ℕ} (i : Fin n) (j : Fin 3) : Fin n × Fin 6 := (i,⟨j.val+3,by omega⟩)

def flowerIncoming {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) : Fin n × Fin 6 :=
  flowerRail (flowerPrev hn i) (if i.val=0 then flowerFlip j else j)

def flowerSrc {n : ℕ} (e : Fin n × Fin 6) : Fin n × Fin 4 :=
  (e.1, if e.2.val<3 then 0 else ⟨e.2.val-2,by omega⟩)

def flowerTgt {n : ℕ} (hn : 3 ≤ n) (e : Fin n × Fin 6) : Fin n × Fin 4 :=
  if h : e.2.val<3 then (e.1,⟨e.2.val+1,by omega⟩)
  else (flowerNext hn e.1, if e.1.val+1=n then flowerTwist ⟨e.2.val-2,by omega⟩
    else ⟨e.2.val-2,by omega⟩)

theorem flowerSpoke_src {n : ℕ} (i : Fin n) (j : Fin 3) :
    flowerSrc (flowerSpoke i j) = (i,0) := by
  simp [flowerSrc,flowerSpoke,j.isLt]

theorem flowerSpoke_tgt {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    flowerTgt hn (flowerSpoke i j) = (i,j.succ) := by
  simp [flowerTgt,flowerSpoke,j.isLt]
  rfl

theorem flowerRail_src {n : ℕ} (i : Fin n) (j : Fin 3) :
    flowerSrc (flowerRail i j) = (i,j.succ) := by
  simp [flowerSrc,flowerRail]
  rfl

theorem flowerRail_tgt {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    flowerTgt hn (flowerRail i j) =
      (flowerNext hn i,(if i.val+1=n then flowerFlip j else j).succ) := by
  have h : (⟨j.val+3-2,by omega⟩ : Fin 4)=j.succ := by apply Fin.ext; simp
  have hneg : ¬ (flowerRail i j).2.val < 3 := by change ¬ j.val+3<3; omega
  unfold flowerTgt
  rw [dite_eq_right hneg]
  change (flowerNext hn i, if i.val+1=n then flowerTwist ⟨j.val+3-2,by omega⟩ else ⟨j.val+3-2,by omega⟩) = _
  rw [h]
  split <;> simp_all [flowerTwist_succ]

theorem flowerIncoming_tgt {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    flowerTgt hn (flowerIncoming hn i j)=(i,j.succ) := by
  unfold flowerIncoming
  rw [flowerRail_tgt,flowerNext_prev]
  by_cases h : i.val=0
  · simp [h,(flowerSeam_prev hn i).mpr h,flowerFlip_inv]
  · simp [h,mt (flowerSeam_prev hn i).mp h]

theorem flowerEdgeCases {n : ℕ} (e : Fin n × Fin 6) :
    (∃ j : Fin 3, e=flowerSpoke e.1 j) ∨ ∃ j : Fin 3, e=flowerRail e.1 j := by
  by_cases h : e.2.val<3
  · left; refine ⟨⟨e.2.val,h⟩,?_⟩
    apply Prod.ext <;> simp [flowerSpoke]
  · right; refine ⟨⟨e.2.val-3,by omega⟩,?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext; simp [flowerRail]; omega

theorem flowerLoopless {n : ℕ} (hn : 3 ≤ n) (e : Fin n × Fin 6) :
    flowerSrc e ≠ flowerTgt hn e := by
  rcases flowerEdgeCases e with ⟨j,h⟩|⟨j,h⟩
  · rw [h,flowerSpoke_src,flowerSpoke_tgt]
    intro h'; have hh := congrArg Prod.snd h'; exact Fin.succ_ne_zero j hh.symm
  · rw [h,flowerRail_src,flowerRail_tgt]
    intro h'; exact flowerNext_ne hn e.1 (congrArg Prod.fst h').symm


theorem flowerRail_src_val {n : ℕ} (i : Fin n) (j : Fin 3) :
    (flowerRail i j).2.val = j.val + 3 := rfl
theorem flowerSpoke_src_val {n : ℕ} (i : Fin n) (j : Fin 3) :
    (flowerSpoke i j).2.val = j.val := rfl
theorem flowerIncoming_src {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    flowerSrc (flowerIncoming hn i j) =
       (flowerPrev hn i,(if i.val=0 then flowerFlip j else j).succ) := by
  unfold flowerIncoming
  rw [flowerRail_src]

theorem flowerIncident_center_raw {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun e => flowerSrc e=(i,0) ∨ flowerTgt hn e=(i,0)) =
      Finset.univ.image (flowerSpoke i) := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro he
    rcases flowerEdgeCases e with ⟨j,hj⟩|⟨j,hj⟩
    · rw [hj,flowerSpoke_src,flowerSpoke_tgt] at he
      rcases he with he|he
      · have hi := congrArg Prod.fst he
        exact ⟨j,by rw [hj,hi]⟩
      · exact False.elim (Fin.succ_ne_zero j (congrArg Prod.snd he))
    · rw [hj,flowerRail_src,flowerRail_tgt] at he
      rcases he with he|he
      · exact False.elim (Fin.succ_ne_zero j (congrArg Prod.snd he))
      · exact False.elim (Fin.succ_ne_zero _ (congrArg Prod.snd he))
  · rintro ⟨j,rfl⟩
    exact Or.inl (flowerSpoke_src i j)

theorem flowerIncident_leaf_raw {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    (Finset.univ.filter fun e => flowerSrc e=(i,j.succ) ∨ flowerTgt hn e=(i,j.succ)) =
      {flowerSpoke i j,flowerRail i j,flowerIncoming hn i j} := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro he
    rcases flowerEdgeCases e with ⟨k,hk⟩|⟨k,hk⟩
    · rw [hk,flowerSpoke_src,flowerSpoke_tgt] at he
      rcases he with he|he
      · exact False.elim (Fin.succ_ne_zero j (congrArg Prod.snd he).symm)
      · have hi := congrArg Prod.fst he
        have hj : k=j := Fin.succ_injective _ (congrArg Prod.snd he)
        exact Or.inl (by rw [hk,hi,hj])
    · rw [hk,flowerRail_src,flowerRail_tgt] at he
      rcases he with he|he
      · have hi := congrArg Prod.fst he
        have hj : k=j := Fin.succ_injective _ (congrArg Prod.snd he)
        exact Or.inr (Or.inl (by rw [hk,hi,hj]))
      · have hi0 := congrArg Prod.fst he
        have hi : e.1=flowerPrev hn i := by
          have hh := congrArg (flowerPrev hn) hi0
          rw [flowerPrev_next] at hh
          exact hh
        have hj0 : (if e.1.val+1=n then flowerFlip k else k)=j :=
          Fin.succ_injective _ (congrArg Prod.snd he)
        simp only [hi,flowerSeam_prev hn i] at hj0
        have hj : k=(if i.val=0 then flowerFlip j else j) := by
          by_cases h : i.val=0
          · simp [h] at hj0 ⊢
            rw [← hj0,flowerFlip_inv]
          · simpa [h] using hj0
        exact Or.inr (Or.inr (by rw [hk,hi,hj]; rfl))
  · rintro (rfl|rfl|rfl)
    · exact Or.inr (flowerSpoke_tgt hn i j)
    · exact Or.inl (flowerRail_src i j)
    · exact Or.inr (flowerIncoming_tgt hn i j)

theorem flowerSpoke_injective {n : ℕ} (i : Fin n) : Function.Injective (flowerSpoke i) := by
  intro x y h
  apply Fin.ext
  have hh := congrArg (fun e : Fin n × Fin 6 => e.2.val) h
  exact hh

theorem flowerSpoke_ne_rail {n : ℕ} (i r : Fin n) (j t : Fin 3) :
    flowerSpoke i j ≠ flowerRail r t := by
  intro h
  have hh := congrArg (fun e : Fin n × Fin 6 => e.2.val) h
  change j.val=t.val+3 at hh
  omega

theorem flowerRail_ne_incoming {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    flowerRail i j ≠ flowerIncoming hn i j := by
  intro h
  exact flowerPrev_ne hn i (congrArg Prod.fst h).symm

theorem flowerDegree {n : ℕ} (hn : 3 ≤ n) (v : Fin n × Fin 4) :
    (Finset.univ.filter fun e => flowerSrc e=v ∨ flowerTgt hn e=v).card=3 := by
  obtain ⟨i,j⟩ := v
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [flowerIncident_center_raw hn i,Finset.card_image_of_injective _ (flowerSpoke_injective i)]
    simp
  · rw [flowerIncident_leaf_raw hn i j]
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    · simpa using flowerRail_ne_incoming hn i j
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨flowerSpoke_ne_rail _ _ _ _,flowerSpoke_ne_rail _ _ _ _⟩

def flowerGraph (n : ℕ) (hn : 3 ≤ n) : CubicMultiGraph (Fin n × Fin 4) (Fin n × Fin 6) where
  src := flowerSrc
  tgt := flowerTgt hn
  loopless := flowerLoopless hn
  degree := flowerDegree hn

theorem flowerIncident_center {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun e => Incident (flowerGraph n hn) e (i,0)) =
      Finset.univ.image (flowerSpoke i) := flowerIncident_center_raw hn i

theorem flowerIncident_leaf {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    (Finset.univ.filter fun e => Incident (flowerGraph n hn) e (i,j.succ)) =
      {flowerSpoke i j,flowerRail i j,flowerIncoming hn i j} :=
  flowerIncident_leaf_raw hn i j


def flowerJoin {n : ℕ} (_hn : 3 ≤ n) (i : Fin n) (j : Fin 3) : Fin 3 :=
  if i.val+1=n then flowerFlip j else j

theorem flowerJoin_injective {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Function.Injective (flowerJoin hn i) := by
  intro j k h
  unfold flowerJoin at h
  split at h
  · have hh := congrArg flowerFlip h
    simpa only [flowerFlip_inv] using hh
  · exact h

def flowerOther (j : Fin 3) : Fin 3 := if j=0 then 1 else 0

theorem flowerOther_ne (j : Fin 3) : flowerOther j ≠ j := by
  fin_cases j <;> decide

def flowerAvoid {n : ℕ} (hn : 3 ≤ n) (e : Fin n × Fin 6)
    (v w : Fin n × Fin 4) : Prop :=
  ∃ f, f ≠ e ∧ ((flowerSrc f=v ∧ flowerTgt hn f=w) ∨
         (flowerTgt hn f=v ∧ flowerSrc f=w))

theorem flowerAvoid_forward {n : ℕ} (hn : 3 ≤ n) {e f : Fin n × Fin 6} (h : f ≠ e) :
    Relation.ReflTransGen (flowerAvoid hn e) (flowerSrc f) (flowerTgt hn f) :=
  Relation.ReflTransGen.single ⟨f,h,Or.inl ⟨rfl,rfl⟩⟩

theorem flowerAvoid_backward {n : ℕ} (hn : 3 ≤ n) {e f : Fin n × Fin 6} (h : f ≠ e) :
    Relation.ReflTransGen (flowerAvoid hn e) (flowerTgt hn f) (flowerSrc f) :=
  Relation.ReflTransGen.single ⟨f,h,Or.inr ⟨rfl,rfl⟩⟩

theorem flowerAvoid_spoke {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    Relation.ReflTransGen (flowerAvoid hn (flowerSpoke i j)) (i,0) (i,j.succ) := by
  let k := flowerOther j
  have hk : k ≠ j := flowerOther_ne j
  have h0 : flowerSpoke i k ≠ flowerSpoke i j := fun h => hk (flowerSpoke_injective i h)
  have h1 : flowerRail i k ≠ flowerSpoke i j := Ne.symm (flowerSpoke_ne_rail _ _ _ _)
  have h2 : flowerSpoke (flowerNext hn i) (flowerJoin hn i k) ≠ flowerSpoke i j := by
    intro h; exact flowerNext_ne hn i (congrArg Prod.fst h)
  have h3 : flowerSpoke (flowerNext hn i) (flowerJoin hn i j) ≠ flowerSpoke i j := by
    intro h; exact flowerNext_ne hn i (congrArg Prod.fst h)
  have h4 : flowerRail i j ≠ flowerSpoke i j := Ne.symm (flowerSpoke_ne_rail _ _ _ _)
  have p0 := flowerAvoid_forward hn h0
  have p1 := flowerAvoid_forward hn h1
  have p2 := flowerAvoid_backward hn h2
  have p3 := flowerAvoid_forward hn h3
  have p4 := flowerAvoid_backward hn h4
  rw [flowerSpoke_src,flowerSpoke_tgt] at p0
  rw [flowerRail_src,flowerRail_tgt] at p1
  rw [flowerSpoke_tgt,flowerSpoke_src] at p2
  rw [flowerSpoke_src,flowerSpoke_tgt] at p3
  rw [flowerRail_tgt,flowerRail_src] at p4
  exact p0.trans (p1.trans (p2.trans (p3.trans p4)))

theorem flowerAvoid_rail {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (j : Fin 3) :
    Relation.ReflTransGen (flowerAvoid hn (flowerRail i j))
      (i,j.succ) (flowerNext hn i,(flowerJoin hn i j).succ) := by
  let k := flowerOther j
  have hk : k ≠ j := flowerOther_ne j
  have h0 : flowerSpoke i j ≠ flowerRail i j := flowerSpoke_ne_rail _ _ _ _
  have h1 : flowerSpoke i k ≠ flowerRail i j := flowerSpoke_ne_rail _ _ _ _
  have h2 : flowerRail i k ≠ flowerRail i j := by
    intro h
    have hh := congrArg (fun e : Fin n × Fin 6 => e.2.val) h
    change k.val+3=j.val+3 at hh
    exact hk (Fin.ext (by omega))
  have h3 : flowerSpoke (flowerNext hn i) (flowerJoin hn i k) ≠ flowerRail i j :=
    flowerSpoke_ne_rail _ _ _ _
  have h4 : flowerSpoke (flowerNext hn i) (flowerJoin hn i j) ≠ flowerRail i j :=
    flowerSpoke_ne_rail _ _ _ _
  have p0 := flowerAvoid_backward hn h0
  have p1 := flowerAvoid_forward hn h1
  have p2 := flowerAvoid_forward hn h2
  have p3 := flowerAvoid_backward hn h3
  have p4 := flowerAvoid_forward hn h4
  rw [flowerSpoke_tgt,flowerSpoke_src] at p0
  rw [flowerSpoke_src,flowerSpoke_tgt] at p1
  rw [flowerRail_src,flowerRail_tgt] at p2
  rw [flowerSpoke_tgt,flowerSpoke_src] at p3
  rw [flowerSpoke_src,flowerSpoke_tgt] at p4
  exact p0.trans (p1.trans (p2.trans (p3.trans p4)))

theorem flowerBridgeless {n : ℕ} (hn : 3 ≤ n) : Bridgeless (flowerGraph n hn) := by
  intro e
  change Relation.ReflTransGen (flowerAvoid hn e) (flowerSrc e) (flowerTgt hn e)
  rcases flowerEdgeCases e with ⟨j,h⟩|⟨j,h⟩
  · rw [h,flowerSpoke_src,flowerSpoke_tgt]
    exact flowerAvoid_spoke hn e.1 j
  · rw [h,flowerRail_src,flowerRail_tgt]
    exact flowerAvoid_rail hn e.1 j


/-- Exact matching count on every incidence star. -/
theorem flowerMatchingIndicatorSum {n : ℕ} (hn : 3 ≤ n)
    (M : Finset (Fin n × Fin 6)) (hM : IsPerfectMatching (flowerGraph n hn) M)
    (v : Fin n × Fin 4) :
    (∑ e ∈ (Finset.univ.filter (fun e => Incident (flowerGraph n hn) e v)),
      if e ∈ M then (1:ℕ) else 0) = 1 := by
  rw [Finset.sum_boole]
  have hh : ((Finset.univ.filter fun e => Incident (flowerGraph n hn) e v).filter
      fun e => e ∈ M) = M.filter fun e => Incident (flowerGraph n hn) e v := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  rw [hh]
  exact hM v

def flowerMark {n : ℕ} (M : Finset (Fin n × Fin 6)) (e : Fin n × Fin 6) : ℕ :=
  if e ∈ M then 1 else 0

def flowerCount {n : ℕ} (M : Finset (Fin n × Fin 6)) (i : Fin n) : ℕ :=
  ∑ j : Fin 3, flowerMark M (flowerRail i j)

theorem flowerMatchingCenter {n : ℕ} (hn : 3 ≤ n)
    (M : Finset (Fin n × Fin 6)) (hM : IsPerfectMatching (flowerGraph n hn) M)
    (i : Fin n) :
    (∑ j : Fin 3, flowerMark M (flowerSpoke i j))=1 := by
  have h := flowerMatchingIndicatorSum hn M hM (i,0)
  change (∑ e ∈ (Finset.univ.filter (fun e => Incident (flowerGraph n hn) e (i,0))), flowerMark M e)=1 at h
  rw [flowerIncident_center, Finset.sum_image] at h
  · exact h
  · intro a _ b _ he; exact flowerSpoke_injective i he

theorem flowerIncoming_sum {n : ℕ} (hn : 3 ≤ n) (M : Finset (Fin n × Fin 6)) (i : Fin n) :
    (∑ j : Fin 3, flowerMark M (flowerIncoming hn i j)) =
      flowerCount M (flowerPrev hn i) := by
  unfold flowerIncoming flowerCount
  by_cases h : i.val=0
  · simp only [h,ite_true,Fin.sum_univ_three]
    have h0 : flowerFlip 0 = 0 := by decide
    have h1 : flowerFlip 1 = 2 := by decide
    have h2 : flowerFlip 2 = 1 := by decide
    rw [h0,h1,h2]
    omega
  · simp [h]

theorem flowerMatchingLeaf {n : ℕ} (hn : 3 ≤ n)
    (M : Finset (Fin n × Fin 6)) (hM : IsPerfectMatching (flowerGraph n hn) M)
    (i : Fin n) (j : Fin 3) :
    flowerMark M (flowerSpoke i j) + flowerMark M (flowerRail i j) +
        flowerMark M (flowerIncoming hn i j)=1 := by
  have h := flowerMatchingIndicatorSum hn M hM (i,j.succ)
  change (∑ e ∈ (Finset.univ.filter (fun e => Incident (flowerGraph n hn) e (i,j.succ))), flowerMark M e)=1 at h
  rw [flowerIncident_leaf,
    Finset.sum_insert (show flowerSpoke i j ∉ {flowerRail i j,flowerIncoming hn i j} by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨flowerSpoke_ne_rail _ _ _ _,flowerSpoke_ne_rail _ _ _ _⟩),
    Finset.sum_insert (show flowerRail i j ∉ {flowerIncoming hn i j} by
      simpa using flowerRail_ne_incoming hn i j),Finset.sum_singleton] at h
  omega

theorem flowerMatchingComplement {n : ℕ} (hn : 3 ≤ n)
    (M : Finset (Fin n × Fin 6)) (hM : IsPerfectMatching (flowerGraph n hn) M)
    (i : Fin n) :
    flowerCount M i + flowerCount M (flowerPrev hn i)=2 := by
  have hc := flowerMatchingCenter hn M hM i
  have h0 := flowerMatchingLeaf hn M hM i 0
  have h1 := flowerMatchingLeaf hn M hM i 1
  have h2 := flowerMatchingLeaf hn M hM i 2
  rw [← flowerIncoming_sum hn M i]
  unfold flowerCount
  simp only [Fin.sum_univ_three] at hc ⊢
  omega

/-- Complementary counts around an odd cyclic set are necessarily one:
odd parity at the seam forces a fixed point of c ↦ 2−c. -/
theorem flowerOddComplement {n : ℕ} (hn : 3 ≤ n) (ho : n % 2=1)
    (C : Fin n → ℕ) (h : ∀ i, C i + C (flowerPrev hn i)=2) :
    ∀ i, C i=1 := by
  let o : Fin n := ⟨0,by omega⟩
  have hpar : ∀ i : Fin n, if i.val % 2 = 0 then C i = C o else C i + C o = 2 := by
    intro i
    induction hv : i.val using Nat.strong_induction_on generalizing i with
    | ind a ih =>
      rw [← hv]
      by_cases hz : i.val=0
      · have hi : i=o := Fin.ext hz
        subst i
        simp [o]
      · let p := flowerPrev hn i
        have hp : p.val=i.val-1 := by simp [p,flowerPrev,hz]
        have ht := ih p.val (by omega) p rfl
        have hc := h i
        change C i + C p=2 at hc
        by_cases he : i.val % 2=0
        · have hpo : p.val % 2 ≠ 0 := by omega
          simp only [he,ite_true]
          simp only [hpo,ite_false] at ht
          omega
        · have hpe : p.val % 2=0 := by omega
          simp only [he,ite_false]
          simp only [hpe,ite_true] at ht
          omega
  have hseam := h o
  have hprev : (flowerPrev hn o).val=n-1 := by simp [flowerPrev,o]
  have hlast := hpar (flowerPrev hn o)
  have hpe : (flowerPrev hn o).val % 2=0 := by omega
  simp only [hpe,ite_true] at hlast
  have hone : C o=1 := by omega
  intro i
  have hh := hpar i
  split at hh <;> omega

theorem flowerMatchingCountOne {n : ℕ} (hn : 3 ≤ n) (ho : n % 2=1)
    (M : Finset (Fin n × Fin 6)) (hM : IsPerfectMatching (flowerGraph n hn) M) :
    ∀ i, flowerCount M i=1 :=
  flowerOddComplement hn ho (flowerCount M) (flowerMatchingComplement hn M hM)


def flowerColourOf (a b : Bool) : Fin 3 := if a then 0 else if b then 1 else 2

/-- Local three-edge lemma, checked on the complete Boolean carrier (64
pairs): two disjoint one-mark assignments give the three distinct colours. -/
theorem flowerLocalThreeDistinct :
    ∀ a b : Fin 3 → Bool,
      (∑ j, if a j then (1:ℕ) else 0)=1 →
      (∑ j, if b j then (1:ℕ) else 0)=1 →
      (∀ j, ¬ (a j = true ∧ b j = true)) →
      Function.Injective (fun j => flowerColourOf (a j) (b j)) := by decide

def flowerColour {n : ℕ} (A B : Finset (Fin n × Fin 6)) (e : Fin n × Fin 6) : Fin 3 :=
  flowerColourOf (decide (e∈A)) (decide (e∈B))

theorem flowerColours_injective {n : ℕ} (A B : Finset (Fin n × Fin 6))
    (hdis : Disjoint A B) (g : Fin 3 → Fin n × Fin 6)
    (ha : ∑ j, flowerMark A (g j)=1) (hb : ∑ j, flowerMark B (g j)=1) :
    Function.Injective (fun j => flowerColour A B (g j)) := by
  apply flowerLocalThreeDistinct (fun j => decide (g j∈A)) (fun j => decide (g j∈B))
  · simpa [flowerMark] using ha
  · simpa [flowerMark] using hb
  · intro j h
    exact Finset.disjoint_left.mp hdis (of_decide_eq_true h.1) (of_decide_eq_true h.2)

def flowerEven (a : Fin 3 → Fin 3) : Bool := decide (a 1 = a 0 + 1)

/-- The only derangements of three colours are the two 3-cycles. -/
theorem flowerEven_derangement :
    ∀ a b : Fin 3 → Fin 3, Function.Injective a → Function.Injective b →
      (∀ j, a j ≠ b j) → flowerEven a=flowerEven b := by decide

/-- The seam swaps exactly two leaf coordinates and reverses permutation parity. -/
theorem flowerEven_flip :
    ∀ a : Fin 3 → Fin 3, Function.Injective a →
      flowerEven (fun j => a (flowerFlip j)) = ! flowerEven a := by decide

theorem flower_nonClassOne {n : ℕ} (hn : 3 ≤ n) (ho : n % 2=1) :
    ¬ ClassOne (flowerGraph n hn) := by
  rintro ⟨A,B,hA,hB,hdis⟩
  let c : Fin n → Fin 3 → Fin 3 := fun i j => flowerColour A B (flowerRail i j)
  have hc (i : Fin n) : Function.Injective (c i) :=
    flowerColours_injective A B hdis (flowerRail i)
      (flowerMatchingCountOne hn ho A hA i) (flowerMatchingCountOne hn ho B hB i)
  have hne (i : Fin n) (j : Fin 3) :
      flowerColour A B (flowerRail i j) ≠ flowerColour A B (flowerIncoming hn i j) := by
    let g : Fin 3 → Fin n × Fin 6 := ![flowerSpoke i j,flowerRail i j,flowerIncoming hn i j]
    have h1 : (∑ k, flowerMark A (g k))=1 := by
      simpa [g,Fin.sum_univ_three] using flowerMatchingLeaf hn A hA i j
    have h2 : (∑ k, flowerMark B (g k))=1 := by
      simpa [g,Fin.sum_univ_three] using flowerMatchingLeaf hn B hB i j
    have hi := flowerColours_injective A B hdis g h1 h2
    intro he
    exact (show (1:Fin 3)≠2 by decide) (hi he)
  have hlocal (i : Fin n) :
      flowerEven (c i)=flowerEven (fun j => flowerColour A B (flowerIncoming hn i j)) := by
    refine flowerEven_derangement (c i) _ (hc i) ?_ (hne i)
    intro j k he
    unfold flowerIncoming at he
    have hp : (if i.val=0 then flowerFlip j else j)=(if i.val=0 then flowerFlip k else k) := hc (flowerPrev hn i) he
    by_cases hi : i.val=0
    · simp only [hi,ite_true] at hp
      have hh := congrArg flowerFlip hp
      simpa only [flowerFlip_inv] using hh
    · simpa only [hi,ite_false] using hp
  have hrecur (i : Fin n) (hi : i.val≠0) :
      flowerEven (c i)=flowerEven (c (flowerPrev hn i)) := by
    simpa [flowerIncoming,hi,c] using hlocal i
  let o : Fin n := ⟨0,by omega⟩
  have hconst (i : Fin n) : flowerEven (c i)=flowerEven (c o) := by
    induction hv : i.val using Nat.strong_induction_on generalizing i with
    | ind a ih =>
      by_cases hz : i.val=0
      · have he : i=o := Fin.ext hz
        rw [he]
      · rw [hrecur i hz]
        apply ih _ _ _ rfl
        simp [flowerPrev,hz]
        omega
  have hseam : flowerEven (c o) = ! flowerEven (c (flowerPrev hn o)) := by
    calc
      _ = flowerEven (fun j => c (flowerPrev hn o) (flowerFlip j)) := by
        simpa [flowerIncoming,o,c] using hlocal o
      _ = ! flowerEven (c (flowerPrev hn o)) := flowerEven_flip _ (hc _)
  rw [hconst (flowerPrev hn o)] at hseam
  cases flowerEven (c o) <;> simp at hseam

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII

theorem flowerNext_next_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    flowerNext hn (flowerNext hn i) ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  unfold flowerNext at hh
  split at hh <;> simp_all
  all_goals split at hh <;> simp_all <;> omega

theorem flowerEdge_simple {n : ℕ} (hn : 3 ≤ n) (e f : Fin n × Fin 6)
    (h : (flowerSrc e=flowerSrc f ∧ flowerTgt hn e=flowerTgt hn f) ∨
         (flowerSrc e=flowerTgt hn f ∧ flowerTgt hn e=flowerSrc f)) : e=f := by
  rcases flowerEdgeCases e with ⟨j,he⟩|⟨j,he⟩ <;>
    rcases flowerEdgeCases f with ⟨k,hf⟩|⟨k,hf⟩
  · rw [he,hf,flowerSpoke_src,flowerSpoke_tgt,flowerSpoke_src,flowerSpoke_tgt] at h
    rcases h with h|h
    · have hi : e.1=f.1 := congrArg (fun x : Fin n × Fin 4 => x.1) h.1
      have hj : j=k := Fin.succ_injective _ (congrArg Prod.snd h.2)
      rw [he,hf,hi,hj]
    · exact False.elim (Fin.succ_ne_zero _ (congrArg Prod.snd h.1).symm)
  · rw [he,hf,flowerSpoke_src,flowerSpoke_tgt,flowerRail_src,flowerRail_tgt] at h
    rcases h with h|h
    · exact False.elim (Fin.succ_ne_zero _ (congrArg Prod.snd h.1).symm)
    · exact False.elim (Fin.succ_ne_zero _ (congrArg Prod.snd h.1).symm)
  · rw [he,hf,flowerRail_src,flowerRail_tgt,flowerSpoke_src,flowerSpoke_tgt] at h
    rcases h with h|h
    · exact False.elim (Fin.succ_ne_zero _ (congrArg Prod.snd h.1))
    · exact False.elim (Fin.succ_ne_zero _ (congrArg Prod.snd h.2))
  · rw [he,hf,flowerRail_src,flowerRail_tgt,flowerRail_src,flowerRail_tgt] at h
    rcases h with h|h
    · have hi : e.1=f.1 := congrArg (fun x : Fin n × Fin 4 => x.1) h.1
      have hj : j=k := Fin.succ_injective _ (congrArg Prod.snd h.1)
      rw [he,hf,hi,hj]
    · have h1 : e.1=flowerNext hn f.1 := congrArg (fun x : Fin n × Fin 4 => x.1) h.1
      have h2 : flowerNext hn e.1=f.1 := congrArg (fun x : Fin n × Fin 4 => x.1) h.2
      rw [← h2] at h1
      exact False.elim (flowerNext_next_ne hn e.1 h1.symm)

def flowerAdjacent {n : ℕ} (hn : 3 ≤ n) (v w : Fin n × Fin 4) : Prop :=
  ∃ e, (flowerSrc e=v ∧ flowerTgt hn e=w) ∨
        (flowerTgt hn e=v ∧ flowerSrc e=w)

theorem flowerAdjacent_forward {n : ℕ} (hn : 3 ≤ n) (e : Fin n × Fin 6) :
    Relation.ReflTransGen (flowerAdjacent hn) (flowerSrc e) (flowerTgt hn e) :=
  Relation.ReflTransGen.single ⟨e,Or.inl ⟨rfl,rfl⟩⟩

theorem flowerAdjacent_backward {n : ℕ} (hn : 3 ≤ n) (e : Fin n × Fin 6) :
    Relation.ReflTransGen (flowerAdjacent hn) (flowerTgt hn e) (flowerSrc e) :=
  Relation.ReflTransGen.single ⟨e,Or.inr ⟨rfl,rfl⟩⟩

theorem flowerAdjacent_reverse {n : ℕ} (hn : 3 ≤ n) {v w : Fin n × Fin 4}
    (h : Relation.ReflTransGen (flowerAdjacent hn) v w) :
    Relation.ReflTransGen (flowerAdjacent hn) w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hp ih =>
    obtain ⟨e,hq⟩ := hp
    rcases hq with hq|hq
    · exact (Relation.ReflTransGen.single ⟨e,Or.inr ⟨hq.2,hq.1⟩⟩).trans ih
    · exact (Relation.ReflTransGen.single ⟨e,Or.inl ⟨hq.2,hq.1⟩⟩).trans ih

theorem flowerAdjacent_centerNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Relation.ReflTransGen (flowerAdjacent hn) (i,0) (flowerNext hn i,0) := by
  have p0 := flowerAdjacent_forward hn (flowerSpoke i 0)
  have p1 := flowerAdjacent_forward hn (flowerRail i 0)
  have p2 := flowerAdjacent_backward hn (flowerSpoke (flowerNext hn i) 0)
  rw [flowerSpoke_src,flowerSpoke_tgt] at p0
  rw [flowerRail_src,flowerRail_tgt] at p1
  rw [flowerSpoke_src,flowerSpoke_tgt] at p2
  have hp : flowerFlip 0 = 0 := by decide
  simp only [hp,ite_self] at p1
  exact p0.trans (p1.trans p2)

theorem flowerConnected {n : ℕ} (hn : 3 ≤ n) (v w : Fin n × Fin 4) :
    Relation.ReflTransGen (flowerAdjacent hn) v w := by
  let o : Fin n := ⟨0,by omega⟩
  have hc (i : Fin n) : Relation.ReflTransGen (flowerAdjacent hn) (o,0) (i,0) := by
    induction hv : i.val using Nat.strong_induction_on generalizing i with
    | ind a ih =>
      by_cases hz : i.val=0
      · have he : i=o := Fin.ext hz
        rw [he]
      · let p := flowerPrev hn i
        have hp : p.val=i.val-1 := by simp [p,flowerPrev,hz]
        have hbase := ih p.val (by omega) p rfl
        have hnext := flowerAdjacent_centerNext hn p
        change Relation.ReflTransGen (flowerAdjacent hn) (p,0) (flowerNext hn (flowerPrev hn i),0) at hnext
        rw [flowerNext_prev] at hnext
        exact hbase.trans hnext
  have hv (x : Fin n × Fin 4) : Relation.ReflTransGen (flowerAdjacent hn) (o,0) x := by
    obtain ⟨i,j⟩ := x
    refine Fin.cases ?_ (fun t => ?_) j
    · exact hc i
    · have h := flowerAdjacent_forward hn (flowerSpoke i t)
      rw [flowerSpoke_src,flowerSpoke_tgt] at h
      exact (hc i).trans h
  exact (flowerAdjacent_reverse hn (hv v)).trans (hv w)

theorem flowerOrderSize (n : ℕ) :
    Fintype.card (Fin n × Fin 4)=4*n ∧ Fintype.card (Fin n × Fin 6)=6*n := by
  simp [Fintype.card_prod,Nat.mul_comm]

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
def flowerLocalColor : Fin 6 → Fin 9 → Finset (Fin 6) :=
  ![![{0,1},{2,3},{4,5},{3,4},{0,5},{1,2},{2,5},{1,4},{0,3}],![{1,2},{3,4},{0,5},{0,5},{1,2},{3,4},{3,4},{0,5},{1,2}],![{1,2},{3,4},{0,5},{3,4},{0,5},{1,2},{0,5},{1,2},{3,4}],![{1,4},{3,5},{0,2},{2,3},{0,4},{1,5},{0,5},{1,2},{3,4}],![{1,5},{2,3},{0,4},{0,4},{1,5},{2,3},{2,3},{0,4},{1,5}],![{1,3},{2,4},{0,5},{2,5},{0,3},{1,4},{0,4},{1,5},{2,3}]]
def flowerLocalFlow : Fin 6 → Fin 9 → Fin 6 → ZMod 5 :=
  ![![![0,0,4,0,0,0],![3,4,0,0,0,0],![2,1,1,0,0,0],![2,2,4,0,0,0],![0,4,0,0,0,0],![2,0,0,0,0,0],![2,2,0,0,0,0],![2,0,0,0,0,0],![0,4,4,0,0,0]],![![3,0,0,0,0,0],![2,1,0,0,0,0],![0,4,0,0,0,0],![0,2,4,0,0,0],![2,0,0,0,0,0],![2,4,0,0,0,0],![2,2,4,0,0,0],![0,4,0,0,0,0],![2,0,0,0,0,0]],![![2,0,0,0,0,0],![3,4,0,0,0,0],![0,1,0,0,0,0],![2,2,4,0,0,0],![0,4,0,0,0,0],![2,0,0,0,0,0],![0,2,4,0,0,0],![2,0,0,0,0,0],![2,4,0,0,0,0]],![![2,0,1,0,0,0],![3,4,4,0,0,0],![0,1,0,0,0,0],![2,2,0,0,0,0],![0,4,4,0,0,0],![2,0,0,0,0,0],![0,2,4,0,0,0],![2,0,0,0,0,0],![2,4,0,0,0,0]],![![3,0,0,0,0,0],![2,1,0,0,0,0],![0,4,0,0,0,0],![0,2,0,0,0,0],![2,0,4,0,0,0],![2,4,0,0,0,0],![2,2,0,0,0,0],![0,4,4,0,0,0],![2,0,0,0,0,0]],![![2,0,0,0,0,0],![3,4,0,0,0,0],![0,1,0,0,0,0],![2,2,0,0,0,0],![0,4,4,0,0,0],![2,0,0,0,0,0],![0,2,0,0,0,0],![2,0,4,0,0,0],![2,4,0,0,0,0]]]
def flowerLocalSpoke (j : Fin 3) : Fin 9 := ⟨j.val,by omega⟩
def flowerLocalRail (j : Fin 3) : Fin 9 := ⟨j.val+3,by omega⟩
def flowerLocalIn (j : Fin 3) : Fin 9 := ⟨j.val+6,by omega⟩

theorem flowerLocalCard : ∀ t e, (flowerLocalColor t e).card=2 := by decide
theorem flowerLocalSupport : ∀ t e k, k ∈ flowerLocalColor t e → flowerLocalFlow t e k=0 := by decide
theorem flowerLocalActive : ∀ t e k, 3 ≤ k.val → flowerLocalFlow t e k=0 := by decide
theorem flowerLocalNZ : ∀ t e, (∑ k, flowerLocalFlow t e k) ≠ 0 := by decide
theorem flowerLocalCenter : ∀ t k, (∑ j : Fin 3, if k ∈ flowerLocalColor t (flowerLocalSpoke j) then (1:ℕ) else 0)=1 := by decide
theorem flowerLocalLeaf : ∀ t j k,
  (if k ∈ flowerLocalColor t (flowerLocalSpoke j) then (1:ℕ) else 0) +
  (if k ∈ flowerLocalColor t (flowerLocalRail j) then 1 else 0) +
  (if k ∈ flowerLocalColor t (flowerLocalIn j) then 1 else 0)=1 := by decide
theorem flowerLocalCenterFlow : ∀ t k, (∑ j : Fin 3, flowerLocalFlow t (flowerLocalSpoke j) k)=0 := by decide
theorem flowerLocalLeafFlow : ∀ t j k,
  flowerLocalFlow t (flowerLocalRail j) k - flowerLocalFlow t (flowerLocalSpoke j) k -
  flowerLocalFlow t (flowerLocalIn j) k=0 := by decide

def flowerCellType (m : ℕ) (i : Fin (2*m+5)) : Fin 6 :=
  if i.val=0 then 0 else if i.val < 2*m+2 then (if i.val%2=0 then 2 else 1)
  else if i.val=2*m+2 then 3 else if i.val=2*m+3 then 4 else 5
def flowerCellData (m : ℕ) (e : Fin (2*m+5) × Fin 6) : Fin 9 :=
  ⟨e.2.val,by omega⟩

def flowerOddLabel (m : ℕ) (e : Fin (2*m+5) × Fin 6) : Finset (Fin 6) :=
  flowerLocalColor (flowerCellType m e.1) (flowerCellData m e)
def flowerOddFlow (m : ℕ) (k : Fin 6) (e : Fin (2*m+5) × Fin 6) : ZMod 5 :=
  flowerLocalFlow (flowerCellType m e.1) (flowerCellData m e) k

theorem flowerOddIncomingCases (m : ℕ) (i : Fin (2*m+5)) :
  let p := flowerCellType m (flowerPrev (by omega : 3 ≤ 2*m+5) i)
  let t := flowerCellType m i
  (i.val=0 ∧ p=5 ∧ t=0) ∨ (i.val≠0 ∧
    ((p=0 ∧ t=1) ∨ (p=2 ∧ t=1) ∨ (p=1 ∧ t=2) ∨ (p=1 ∧ t=3) ∨
     (p=3 ∧ t=4) ∨ (p=4 ∧ t=5))) := by
  dsimp only
  unfold flowerPrev flowerCellType
  by_cases h : i.val=0
  · simp [h]
  · have hz : i ≠ 0 := by intro hi; apply h; simp [hi]
    simp only [h,ite_false,Fin.val_mk]
    by_cases h1 : i.val=1
    · have hp : i.val-1=0 := by omega
      have hlt : i.val<2*m+2 := by omega
      have hm : i.val%2≠0 := by omega
      simp [hp,hlt,hm,hz]
    · have hp : i.val-1≠0 := by omega
      by_cases hlt : i.val<2*m+2
      · have hplt : i.val-1<2*m+2 := by omega
        by_cases he : i.val%2=0
        · have hpo : (i.val-1)%2≠0 := by omega
          simp [hp,hlt,hplt,he,hpo,hz]
        · have hpe : (i.val-1)%2=0 := by omega
          simp [hp,hlt,hplt,he,hpe,hz]
      · by_cases h2 : i.val=2*m+2
        · simp [h2]
        · by_cases h3 : i.val=2*m+3
          · simp [h3]
          · have hp3 : i.val-1=2*m+3 := by omega
            simp [hlt,h2,h3,hp3,hz]

theorem flowerLocalJoin : ∀ (p t : Fin 6) (b : Bool),
  ((b=true ∧ p=5 ∧ t=0) ∨ (b=false ∧
    ((p=0 ∧ t=1) ∨ (p=2 ∧ t=1) ∨ (p=1 ∧ t=2) ∨ (p=1 ∧ t=3) ∨
     (p=3 ∧ t=4) ∨ (p=4 ∧ t=5)))) →
  ∀ j : Fin 3,
  flowerLocalColor p (flowerLocalRail (if b then flowerFlip j else j)) =
      flowerLocalColor t (flowerLocalIn j) ∧
  (∀ k, flowerLocalFlow p (flowerLocalRail (if b then flowerFlip j else j)) k =
      flowerLocalFlow t (flowerLocalIn j) k) := by decide

theorem flowerOddJoin (m : ℕ) (i : Fin (2*m+5)) (j : Fin 3) :
  flowerOddLabel m (flowerIncoming (by omega) i j) = flowerLocalColor (flowerCellType m i) (flowerLocalIn j) ∧
  (∀ k, flowerOddFlow m k (flowerIncoming (by omega) i j) = flowerLocalFlow (flowerCellType m i) (flowerLocalIn j) k) := by
  let b := decide (i.val=0)
  have h := flowerOddIncomingCases m i
  have hh : (b=true ∧ flowerCellType m (flowerPrev (by omega) i)=5 ∧ flowerCellType m i=0) ∨
    (b=false ∧ ((flowerCellType m (flowerPrev (by omega) i)=0 ∧ flowerCellType m i=1) ∨
      (flowerCellType m (flowerPrev (by omega) i)=2 ∧ flowerCellType m i=1) ∨
      (flowerCellType m (flowerPrev (by omega) i)=1 ∧ flowerCellType m i=2) ∨
      (flowerCellType m (flowerPrev (by omega) i)=1 ∧ flowerCellType m i=3) ∨
      (flowerCellType m (flowerPrev (by omega) i)=3 ∧ flowerCellType m i=4) ∨
      (flowerCellType m (flowerPrev (by omega) i)=4 ∧ flowerCellType m i=5))) := by simpa [b] using h
  have hj := flowerLocalJoin _ _ b hh j
  simpa [flowerOddLabel,flowerOddFlow,flowerIncoming,flowerRail,flowerCellData,flowerLocalRail,b] using hj
end NextRiemannChallenge.CampaignXXVIIIPhaseTwo


namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def flowerOddMatchings (m : ℕ) (k : Fin 6) : Finset (Fin (2*m+5) × Fin 6) :=
  Finset.univ.filter fun e => k ∈ flowerOddLabel m e

theorem flowerOddSpokeLabel (m : ℕ) (i : Fin (2*m+5)) (j : Fin 3) :
    flowerOddLabel m (flowerSpoke i j)=flowerLocalColor (flowerCellType m i) (flowerLocalSpoke j) := rfl
theorem flowerOddRailLabel (m : ℕ) (i : Fin (2*m+5)) (j : Fin 3) :
    flowerOddLabel m (flowerRail i j)=flowerLocalColor (flowerCellType m i) (flowerLocalRail j) := rfl
theorem flowerOddSpokeFlow (m : ℕ) (k : Fin 6) (i : Fin (2*m+5)) (j : Fin 3) :
    flowerOddFlow m k (flowerSpoke i j)=flowerLocalFlow (flowerCellType m i) (flowerLocalSpoke j) k := rfl
theorem flowerOddRailFlow (m : ℕ) (k : Fin 6) (i : Fin (2*m+5)) (j : Fin 3) :
    flowerOddFlow m k (flowerRail i j)=flowerLocalFlow (flowerCellType m i) (flowerLocalRail j) k := rfl

theorem flowerOddBF (m : ℕ) : BFCover (flowerGraph (2*m+5) (by omega)) (flowerOddMatchings m) := by
  constructor
  · intro k v
    have hfilter : ((flowerOddMatchings m k).filter fun e => Incident (flowerGraph (2*m+5) (by omega)) e v) =
      ((Finset.univ.filter fun e => Incident (flowerGraph (2*m+5) (by omega)) e v).filter
        fun e => k ∈ flowerOddLabel m e) := by
      ext e
      simp [flowerOddMatchings,and_comm]
    rw [hfilter]
    have hs := Finset.sum_boole (R:=ℕ) (fun e => k ∈ flowerOddLabel m e)
      (Finset.univ.filter fun e => Incident (flowerGraph (2*m+5) (by omega)) e v)
    change (∑ e ∈ _, if k ∈ flowerOddLabel m e then (1:ℕ) else 0) = _ at hs
    simp only [Nat.cast_id] at hs
    rw [← hs]
    obtain ⟨i,j⟩ := v
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [flowerIncident_center,Finset.sum_image (fun a _ b _ h => flowerSpoke_injective i h)]
      simp only [flowerOddSpokeLabel]
      exact flowerLocalCenter _ _
    · rw [flowerIncident_leaf]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · rw [flowerOddSpokeLabel,flowerOddRailLabel,(flowerOddJoin m i j).1]
        simpa only [add_assoc] using flowerLocalLeaf (flowerCellType m i) j k
      · simpa using flowerRail_ne_incoming (by omega : 3 ≤ 2*m+5) i j
      · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨flowerSpoke_ne_rail _ _ _ _,flowerSpoke_ne_rail _ _ _ _⟩
  · intro e
    have h : (Finset.univ.filter fun i => e ∈ flowerOddMatchings m i) = flowerOddLabel m e := by
      ext k
      simp [flowerOddMatchings]
    rw [h]
    exact flowerLocalCard _ _

theorem flowerOddIsFlow (m : ℕ) (k : Fin 6) :
    Flow (flowerGraph (2*m+5) (by omega)) (flowerOddFlow m k) := by
  intro v
  let q : (Fin (2*m+5) × Fin 4) → (Fin (2*m+5) × Fin 6) → ZMod 5 := fun v e =>
    (if flowerSrc e=v then flowerOddFlow m k e else 0) -
    (if flowerTgt (by omega : 3 ≤ 2*m+5) e=v then flowerOddFlow m k e else 0)
  change (∑ e, q v e)=0
  have hrestrict : (∑ e ∈ Finset.univ.filter (fun e => Incident (flowerGraph (2*m+5) (by omega)) e v), q v e) =
      ∑ e, q v e := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hnot
    have hn : ¬(flowerSrc e=v ∨ flowerTgt (by omega : 3 ≤ 2*m+5) e=v) := by
      intro hh
      apply hnot
      exact Finset.mem_filter.mpr ⟨he,hh⟩
    simp [q,(not_or.mp hn).1,(not_or.mp hn).2]
  rw [← hrestrict]
  clear hrestrict
  obtain ⟨i,j⟩ := v
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [flowerIncident_center,Finset.sum_image (fun a _ b _ h => flowerSpoke_injective i h)]
    have he (j : Fin 3) : q (i,0) (flowerSpoke i j)=flowerLocalFlow (flowerCellType m i) (flowerLocalSpoke j) k := by
      simp [q,flowerSpoke_src,flowerSpoke_tgt,flowerOddSpokeFlow]
    simp_rw [he]
    exact flowerLocalCenterFlow _ _
  · rw [flowerIncident_leaf,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
    · have hs : q (i,j.succ) (flowerSpoke i j) = -flowerLocalFlow (flowerCellType m i) (flowerLocalSpoke j) k := by
        simp [q,flowerSpoke_src,flowerSpoke_tgt,flowerOddSpokeFlow,Ne.symm (Fin.succ_ne_zero j)]
      have hr : q (i,j.succ) (flowerRail i j) = flowerLocalFlow (flowerCellType m i) (flowerLocalRail j) k := by
        simp [q,flowerRail_src,flowerRail_tgt,flowerOddRailFlow,flowerNext_ne (by omega : 3 ≤ 2*m+5) i]
      have hi : q (i,j.succ) (flowerIncoming (by omega : 3 ≤ 2*m+5) i j) =
          -flowerLocalFlow (flowerCellType m i) (flowerLocalIn j) k := by
        simp [q,flowerIncoming_src,flowerIncoming_tgt,(flowerOddJoin m i j).2 k,
          flowerPrev_ne (by omega : 3 ≤ 2*m+5) i]
      rw [hs,hr,hi]
      linear_combination flowerLocalLeafFlow (flowerCellType m i) j k
    · simpa using flowerRail_ne_incoming (by omega : 3 ≤ 2*m+5) i j
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨flowerSpoke_ne_rail _ _ _ _,flowerSpoke_ne_rail _ _ _ _⟩

theorem flowerOddActiveThree (m : ℕ) : ActiveComplementWitness (flowerGraph (2*m+5) (by omega)) 3 := by
  refine ⟨flowerOddMatchings m,flowerOddFlow m,flowerOddBF m,?_,?_,?_⟩
  · intro k
    constructor
    · exact flowerOddIsFlow m k
    · intro e he
      have he' : k ∈ flowerOddLabel m e := by simpa [flowerOddMatchings] using he
      exact flowerLocalSupport _ _ _ he'
  · have hh : (Finset.univ.filter fun k => flowerOddFlow m k ≠ 0) ⊆ ({0,1,2}: Finset (Fin 6)) := by
      intro k hk
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk
      by_contra h
      have hval : 3 ≤ k.val := by fin_cases k <;> simp_all
      apply hk
      funext e
      exact flowerLocalActive _ _ k hval
    exact le_trans (Finset.card_le_card hh) (by decide)
  · constructor
    · exact flow_finset_sum _ Finset.univ _ (fun k _ => flowerOddIsFlow m k)
    · intro e
      exact flowerLocalNZ _ _
end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII

theorem flowerOddExactlyThree (m : ℕ) :
    ActiveComplementWitness (flowerGraph (2*m+5) (by omega)) 3 ∧
    ¬ ActiveComplementWitness (flowerGraph (2*m+5) (by omega)) 2 := by
  refine ⟨flowerOddActiveThree m,?_⟩
  intro h
  exact flower_nonClassOne (by omega : 3 ≤ 2*m+5) (by omega) (activeComplementWitness_two_classOne _ h)

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII

theorem flowerAllOddExactlyThree (n : ℕ) (h : 5 ≤ n) (ho : n % 2 = 1) :
    Bridgeless (flowerGraph n (by omega)) ∧
    ¬ ClassOne (flowerGraph n (by omega)) ∧
    ActiveComplementWitness (flowerGraph n (by omega)) 3 ∧
    ¬ ActiveComplementWitness (flowerGraph n (by omega)) 2 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n=2*m+5 := by
    exact ⟨(n-5)/2,by omega⟩
  subst n
  exact ⟨flowerBridgeless (by omega),flower_nonClassOne (by omega) (by omega),flowerOddExactlyThree m⟩

theorem flowerFamilyExactlyThree (m : ℕ) (hm : 2 ≤ m) :
    Bridgeless (flowerGraph (2*m+1) (by omega)) ∧
    ¬ ClassOne (flowerGraph (2*m+1) (by omega)) ∧
    ActiveComplementWitness (flowerGraph (2*m+1) (by omega)) 3 ∧
    ¬ ActiveComplementWitness (flowerGraph (2*m+1) (by omega)) 2 :=
  flowerAllOddExactlyThree (2*m+1) (by omega) (by omega)

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 1000000
namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators

def badFlowerGraph : CubicMultiGraph (Fin 28) (Fin 42) where
  src := ![0,0,0,1,1,2,2,3,3,4,4,4,5,6,7,8,8,8,9,10,11,12,12,12,13,14,15,16,16,16,17,18,19,20,20,20,21,22,23,24,24,24]
  tgt := ![1,2,3,5,25,6,27,7,26,5,6,7,9,10,11,9,10,11,13,14,15,13,14,15,17,18,19,17,18,19,21,22,23,21,22,23,25,26,27,25,26,27]
  loopless := by decide
  degree := by decide

def badFlowerCover : Fin 6 → Finset (Fin 42) :=
  ![{0,6,7,9,13,17,18,22,26,28,30,35,37,39},{1,3,8,10,14,15,19,21,26,27,31,33,38,39},{2,3,6,10,14,16,18,23,25,27,32,34,36,40},{1,4,7,9,13,15,20,22,24,29,31,33,38,40},{0,5,8,11,12,17,19,23,24,28,32,34,36,41},{2,4,5,11,12,16,20,21,25,29,30,35,37,41}]

theorem badFlowerBF : BFCover badFlowerGraph badFlowerCover := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    fin_cases e <;> decide

theorem badFlowerBridgeless : Bridgeless badFlowerGraph :=
  bfCover_bridgeless _ _ badFlowerBF

def badFlowerIncidence : Fin 28 → Finset (Fin 42) :=
  ![{0,1,2},{0,3,4},{1,5,6},{2,7,8},{9,10,11},{3,9,12},{5,10,13},{7,11,14},{15,16,17},{12,15,18},{13,16,19},{14,17,20},{21,22,23},{18,21,24},{19,22,25},{20,23,26},{27,28,29},{24,27,30},{25,28,31},{26,29,32},{33,34,35},{30,33,36},{31,34,37},{32,35,38},{39,40,41},{4,36,39},{8,37,40},{6,38,41}]

theorem badFlowerIncidence_eq (v : Fin 28) :
    Finset.univ.filter (fun e => Incident badFlowerGraph e v) = badFlowerIncidence v := by
  fin_cases v <;> decide

theorem badFlowerFlow_local_eq (f : Fin 42 → ZMod 5) (v : Fin 28) :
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

def badFlowerSign (i : Fin 6) (j : Fin 2) (e : Fin 42) : ZMod 5 :=
  (([[0,1,-1,0,0,1,0,0,-1,0,-1,1,0,0,1,0,0,0,0,0,1,1,0,-1,1,0,0,-1,0,1,0,0,1,0,0,0,0,0,1,0,1,-1],[0,0,0,1,-1,0,0,0,0,0,0,0,1,0,0,-1,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,-1,0,1,0,0,0,0,0],[1,0,-1,0,1,0,0,-1,0,-1,0,1,-1,0,0,0,0,0,-1,0,0,0,0,0,-1,0,0,0,0,0,-1,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,1,-1,0,0,0,0,0,0,1,0,0,-1,1,0,0,1,0,1,-1,0,1,0,0,-1,1,0,0,1,0,1,-1,0,1,0,0,-1,1],[1,-1,0,0,1,-1,0,0,0,0,0,0,0,-1,0,0,0,0,0,-1,0,-1,1,0,-1,0,0,0,0,0,-1,0,0,1,0,-1,0,0,-1,-1,0,1],[0,0,0,0,0,0,0,1,-1,1,0,-1,1,0,0,-1,0,1,0,0,1,0,0,0,0,0,1,0,1,-1,0,1,0,0,0,0,0,1,0,0,0,0],[1,0,-1,1,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,1,0,0,-1,0,1,0,0,1,0,0,0,0,0,1,0,1,-1,0,1,0,0,0,0],[0,0,0,0,0,1,-1,0,0,0,-1,1,0,0,1,0,1,-1,0,1,0,0,0,0,0,1,0,1,-1,0,1,0,0,0,0,0,1,0,0,-1,0,1],[0,1,-1,0,0,0,1,-1,0,0,0,0,0,0,-1,0,0,0,0,0,-1,0,0,0,0,0,-1,-1,0,1,-1,0,0,1,0,-1,0,0,-1,0,0,0],[0,0,0,1,-1,0,0,0,0,-1,1,0,0,1,0,1,-1,0,1,0,0,-1,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,-1,0],[1,-1,0,1,0,0,-1,0,0,-1,1,0,0,1,0,0,0,0,0,1,0,0,-1,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1,-1,0,0,0,0,0,1,1,0,-1,1,0,0,0,0,0,1,0,0,-1,1,0,0,1,0,1,-1,0,1,0,0,-1,1,0]] : List (List (ZMod 5))).getD (2*i.val+j.val) []).getD e.val 0

def badFlowerExpr (i : Fin 6) (c : Fin 2 → ZMod 5) (e : Fin 42) : ZMod 5 :=
  badFlowerSign i 0 e * c 0 + badFlowerSign i 1 e * c 1

def badFlowerRep (i : Fin 6) (j : Fin 2) : Fin 42 :=
  ([1,3,0,5,0,7,0,5,1,3,0,7] : List (Fin 42)).getD (2*i.val+j.val) 0

theorem badFlower_repr_0 (f : Fin 42 → ZMod 5)
    (h : ComplementSupported badFlowerGraph (badFlowerCover 0) f) :
    ∀ e, f e = badFlowerExpr 0 (fun j => f (badFlowerRep 0 j)) e := by
  have z0 := h.2 (0 : Fin 42) (by decide)
  have z6 := h.2 (6 : Fin 42) (by decide)
  have z7 := h.2 (7 : Fin 42) (by decide)
  have z9 := h.2 (9 : Fin 42) (by decide)
  have z13 := h.2 (13 : Fin 42) (by decide)
  have z17 := h.2 (17 : Fin 42) (by decide)
  have z18 := h.2 (18 : Fin 42) (by decide)
  have z22 := h.2 (22 : Fin 42) (by decide)
  have z26 := h.2 (26 : Fin 42) (by decide)
  have z28 := h.2 (28 : Fin 42) (by decide)
  have z30 := h.2 (30 : Fin 42) (by decide)
  have z35 := h.2 (35 : Fin 42) (by decide)
  have z37 := h.2 (37 : Fin 42) (by decide)
  have z39 := h.2 (39 : Fin 42) (by decide)
  have hv2 := h.1 (2 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv2
  simp [badFlowerIncidence,badFlowerGraph,z6] at hv2
  have he5 : f 5 = f 1 := by
    linear_combination (1) * hv2
  have hv6 := h.1 (6 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv6
  simp [badFlowerIncidence,badFlowerGraph,z13] at hv6
  have he10 : f 10 = -f 1 := by
    linear_combination (-1) * hv6 + (-1) * he5
  have hv4 := h.1 (4 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv4
  simp [badFlowerIncidence,badFlowerGraph,z9] at hv4
  have he11 : f 11 = f 1 := by
    linear_combination (1) * hv4 + (-1) * he10
  have hv7 := h.1 (7 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv7
  simp [badFlowerIncidence,badFlowerGraph,z7] at hv7
  have he14 : f 14 = f 1 := by
    linear_combination (1) * hv7 + (1) * he11
  have hv11 := h.1 (11 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv11
  simp [badFlowerIncidence,badFlowerGraph,z17] at hv11
  have he20 : f 20 = f 1 := by
    linear_combination (1) * hv11 + (1) * he14
  have hv15 := h.1 (15 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv15
  simp [badFlowerIncidence,badFlowerGraph,z26] at hv15
  have he23 : f 23 = -f 1 := by
    linear_combination (-1) * hv15 + (-1) * he20
  have hv12 := h.1 (12 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv12
  simp [badFlowerIncidence,badFlowerGraph,z22] at hv12
  have he21 : f 21 = f 1 := by
    linear_combination (1) * hv12 + (-1) * he23
  have hv13 := h.1 (13 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv13
  simp [badFlowerIncidence,badFlowerGraph,z18] at hv13
  have he24 : f 24 = f 1 := by
    linear_combination (1) * hv13 + (1) * he21
  have hv17 := h.1 (17 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv17
  simp [badFlowerIncidence,badFlowerGraph,z30] at hv17
  have he27 : f 27 = -f 1 := by
    linear_combination (-1) * hv17 + (-1) * he24
  have hv16 := h.1 (16 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv16
  simp [badFlowerIncidence,badFlowerGraph,z28] at hv16
  have he29 : f 29 = f 1 := by
    linear_combination (1) * hv16 + (-1) * he27
  have hv19 := h.1 (19 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv19
  simp [badFlowerIncidence,badFlowerGraph,z26] at hv19
  have he32 : f 32 = f 1 := by
    linear_combination (1) * hv19 + (1) * he29
  have hv23 := h.1 (23 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv23
  simp [badFlowerIncidence,badFlowerGraph,z35] at hv23
  have he38 : f 38 = f 1 := by
    linear_combination (1) * hv23 + (1) * he32
  have hv27 := h.1 (27 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv27
  simp [badFlowerIncidence,badFlowerGraph,z6] at hv27
  have he41 : f 41 = -f 1 := by
    linear_combination (-1) * hv27 + (-1) * he38
  have hv24 := h.1 (24 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv24
  simp [badFlowerIncidence,badFlowerGraph,z39] at hv24
  have he40 : f 40 = f 1 := by
    linear_combination (1) * hv24 + (-1) * he41
  have hv26 := h.1 (26 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv26
  simp [badFlowerIncidence,badFlowerGraph,z37] at hv26
  have he8 : f 8 = -f 1 := by
    linear_combination (-1) * hv26 + (-1) * he40
  have hv3 := h.1 (3 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv3
  simp [badFlowerIncidence,badFlowerGraph,z7] at hv3
  have he2 : f 2 = -f 1 := by
    linear_combination (-1) * hv3 + (1) * he8
  have hv5 := h.1 (5 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv5
  simp [badFlowerIncidence,badFlowerGraph,z9] at hv5
  have he12 : f 12 = f 3 := by
    linear_combination (1) * hv5
  have hv9 := h.1 (9 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv9
  simp [badFlowerIncidence,badFlowerGraph,z18] at hv9
  have he15 : f 15 = -f 3 := by
    linear_combination (-1) * hv9 + (-1) * he12
  have hv8 := h.1 (8 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv8
  simp [badFlowerIncidence,badFlowerGraph,z17] at hv8
  have he16 : f 16 = f 3 := by
    linear_combination (1) * hv8 + (-1) * he15
  have hv10 := h.1 (10 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv10
  simp [badFlowerIncidence,badFlowerGraph,z13] at hv10
  have he19 : f 19 = f 3 := by
    linear_combination (1) * hv10 + (1) * he16
  have hv14 := h.1 (14 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv14
  simp [badFlowerIncidence,badFlowerGraph,z22] at hv14
  have he25 : f 25 = f 3 := by
    linear_combination (1) * hv14 + (1) * he19
  have hv18 := h.1 (18 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv18
  simp [badFlowerIncidence,badFlowerGraph,z28] at hv18
  have he31 : f 31 = f 3 := by
    linear_combination (1) * hv18 + (1) * he25
  have hv22 := h.1 (22 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv22
  simp [badFlowerIncidence,badFlowerGraph,z37] at hv22
  have he34 : f 34 = -f 3 := by
    linear_combination (-1) * hv22 + (-1) * he31
  have hv20 := h.1 (20 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv20
  simp [badFlowerIncidence,badFlowerGraph,z35] at hv20
  have he33 : f 33 = f 3 := by
    linear_combination (1) * hv20 + (-1) * he34
  have hv21 := h.1 (21 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv21
  simp [badFlowerIncidence,badFlowerGraph,z30] at hv21
  have he36 : f 36 = f 3 := by
    linear_combination (1) * hv21 + (1) * he33
  have hv25 := h.1 (25 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv25
  simp [badFlowerIncidence,badFlowerGraph,z39] at hv25
  have he4 : f 4 = -f 3 := by
    linear_combination (-1) * hv25 + (-1) * he36
  intro e
  fin_cases e
  · change f 0 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z0]
  · change f 1 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp
  · change f 2 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he2]
  · change f 3 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp
  · change f 4 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he4]
  · change f 5 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he5]
  · change f 6 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z6]
  · change f 7 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z7]
  · change f 8 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he8]
  · change f 9 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z9]
  · change f 10 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he10]
  · change f 11 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he11]
  · change f 12 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he12]
  · change f 13 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z13]
  · change f 14 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he14]
  · change f 15 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he15]
  · change f 16 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he16]
  · change f 17 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z17]
  · change f 18 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z18]
  · change f 19 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he19]
  · change f 20 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he20]
  · change f 21 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he21]
  · change f 22 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z22]
  · change f 23 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he23]
  · change f 24 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he24]
  · change f 25 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he25]
  · change f 26 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z26]
  · change f 27 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he27]
  · change f 28 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z28]
  · change f 29 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he29]
  · change f 30 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z30]
  · change f 31 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he31]
  · change f 32 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he32]
  · change f 33 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he33]
  · change f 34 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he34]
  · change f 35 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z35]
  · change f 36 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he36]
  · change f 37 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z37]
  · change f 38 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he38]
  · change f 39 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z39]
  · change f 40 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he40]
  · change f 41 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he41]

theorem badFlower_repr_1 (f : Fin 42 → ZMod 5)
    (h : ComplementSupported badFlowerGraph (badFlowerCover 1) f) :
    ∀ e, f e = badFlowerExpr 1 (fun j => f (badFlowerRep 1 j)) e := by
  have z1 := h.2 (1 : Fin 42) (by decide)
  have z3 := h.2 (3 : Fin 42) (by decide)
  have z8 := h.2 (8 : Fin 42) (by decide)
  have z10 := h.2 (10 : Fin 42) (by decide)
  have z14 := h.2 (14 : Fin 42) (by decide)
  have z15 := h.2 (15 : Fin 42) (by decide)
  have z19 := h.2 (19 : Fin 42) (by decide)
  have z21 := h.2 (21 : Fin 42) (by decide)
  have z26 := h.2 (26 : Fin 42) (by decide)
  have z27 := h.2 (27 : Fin 42) (by decide)
  have z31 := h.2 (31 : Fin 42) (by decide)
  have z33 := h.2 (33 : Fin 42) (by decide)
  have z38 := h.2 (38 : Fin 42) (by decide)
  have z39 := h.2 (39 : Fin 42) (by decide)
  have hv1 := h.1 (1 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv1
  simp [badFlowerIncidence,badFlowerGraph,z3] at hv1
  have he4 : f 4 = f 0 := by
    linear_combination (1) * hv1
  have hv25 := h.1 (25 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv25
  simp [badFlowerIncidence,badFlowerGraph,z39] at hv25
  have he36 : f 36 = -f 0 := by
    linear_combination (-1) * hv25 + (-1) * he4
  have hv21 := h.1 (21 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv21
  simp [badFlowerIncidence,badFlowerGraph,z33] at hv21
  have he30 : f 30 = -f 0 := by
    linear_combination (-1) * hv21 + (1) * he36
  have hv17 := h.1 (17 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv17
  simp [badFlowerIncidence,badFlowerGraph,z27] at hv17
  have he24 : f 24 = -f 0 := by
    linear_combination (-1) * hv17 + (1) * he30
  have hv13 := h.1 (13 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv13
  simp [badFlowerIncidence,badFlowerGraph,z21] at hv13
  have he18 : f 18 = -f 0 := by
    linear_combination (-1) * hv13 + (1) * he24
  have hv9 := h.1 (9 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv9
  simp [badFlowerIncidence,badFlowerGraph,z15] at hv9
  have he12 : f 12 = -f 0 := by
    linear_combination (-1) * hv9 + (1) * he18
  have hv5 := h.1 (5 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv5
  simp [badFlowerIncidence,badFlowerGraph,z3] at hv5
  have he9 : f 9 = -f 0 := by
    linear_combination (-1) * hv5 + (1) * he12
  have hv4 := h.1 (4 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv4
  simp [badFlowerIncidence,badFlowerGraph,z10] at hv4
  have he11 : f 11 = f 0 := by
    linear_combination (1) * hv4 + (-1) * he9
  have hv7 := h.1 (7 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv7
  simp [badFlowerIncidence,badFlowerGraph,z14] at hv7
  have he7 : f 7 = -f 0 := by
    linear_combination (-1) * hv7 + (-1) * he11
  have hv3 := h.1 (3 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv3
  simp [badFlowerIncidence,badFlowerGraph,z8] at hv3
  have he2 : f 2 = -f 0 := by
    linear_combination (-1) * hv3 + (1) * he7
  have hv6 := h.1 (6 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv6
  simp [badFlowerIncidence,badFlowerGraph,z10] at hv6
  have he13 : f 13 = f 5 := by
    linear_combination (1) * hv6
  have hv10 := h.1 (10 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv10
  simp [badFlowerIncidence,badFlowerGraph,z19] at hv10
  have he16 : f 16 = -f 5 := by
    linear_combination (-1) * hv10 + (-1) * he13
  have hv8 := h.1 (8 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv8
  simp [badFlowerIncidence,badFlowerGraph,z15] at hv8
  have he17 : f 17 = f 5 := by
    linear_combination (1) * hv8 + (-1) * he16
  have hv11 := h.1 (11 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv11
  simp [badFlowerIncidence,badFlowerGraph,z14] at hv11
  have he20 : f 20 = f 5 := by
    linear_combination (1) * hv11 + (1) * he17
  have hv15 := h.1 (15 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv15
  simp [badFlowerIncidence,badFlowerGraph,z26] at hv15
  have he23 : f 23 = -f 5 := by
    linear_combination (-1) * hv15 + (-1) * he20
  have hv12 := h.1 (12 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv12
  simp [badFlowerIncidence,badFlowerGraph,z21] at hv12
  have he22 : f 22 = f 5 := by
    linear_combination (1) * hv12 + (-1) * he23
  have hv14 := h.1 (14 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv14
  simp [badFlowerIncidence,badFlowerGraph,z19] at hv14
  have he25 : f 25 = f 5 := by
    linear_combination (1) * hv14 + (1) * he22
  have hv18 := h.1 (18 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv18
  simp [badFlowerIncidence,badFlowerGraph,z31] at hv18
  have he28 : f 28 = -f 5 := by
    linear_combination (-1) * hv18 + (-1) * he25
  have hv16 := h.1 (16 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv16
  simp [badFlowerIncidence,badFlowerGraph,z27] at hv16
  have he29 : f 29 = f 5 := by
    linear_combination (1) * hv16 + (-1) * he28
  have hv19 := h.1 (19 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv19
  simp [badFlowerIncidence,badFlowerGraph,z26] at hv19
  have he32 : f 32 = f 5 := by
    linear_combination (1) * hv19 + (1) * he29
  have hv23 := h.1 (23 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv23
  simp [badFlowerIncidence,badFlowerGraph,z38] at hv23
  have he35 : f 35 = -f 5 := by
    linear_combination (-1) * hv23 + (-1) * he32
  have hv20 := h.1 (20 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv20
  simp [badFlowerIncidence,badFlowerGraph,z33] at hv20
  have he34 : f 34 = f 5 := by
    linear_combination (1) * hv20 + (-1) * he35
  have hv22 := h.1 (22 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv22
  simp [badFlowerIncidence,badFlowerGraph,z31] at hv22
  have he37 : f 37 = f 5 := by
    linear_combination (1) * hv22 + (1) * he34
  have hv26 := h.1 (26 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv26
  simp [badFlowerIncidence,badFlowerGraph,z8] at hv26
  have he40 : f 40 = -f 5 := by
    linear_combination (-1) * hv26 + (-1) * he37
  have hv24 := h.1 (24 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv24
  simp [badFlowerIncidence,badFlowerGraph,z39] at hv24
  have he41 : f 41 = f 5 := by
    linear_combination (1) * hv24 + (-1) * he40
  have hv27 := h.1 (27 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv27
  simp [badFlowerIncidence,badFlowerGraph,z38] at hv27
  have he6 : f 6 = -f 5 := by
    linear_combination (-1) * hv27 + (-1) * he41
  intro e
  fin_cases e
  · change f 0 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp
  · change f 1 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z1]
  · change f 2 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he2]
  · change f 3 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z3]
  · change f 4 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he4]
  · change f 5 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp
  · change f 6 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he6]
  · change f 7 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he7]
  · change f 8 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z8]
  · change f 9 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he9]
  · change f 10 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z10]
  · change f 11 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he11]
  · change f 12 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he12]
  · change f 13 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he13]
  · change f 14 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z14]
  · change f 15 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z15]
  · change f 16 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he16]
  · change f 17 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he17]
  · change f 18 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he18]
  · change f 19 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z19]
  · change f 20 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he20]
  · change f 21 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z21]
  · change f 22 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he22]
  · change f 23 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he23]
  · change f 24 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he24]
  · change f 25 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he25]
  · change f 26 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z26]
  · change f 27 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z27]
  · change f 28 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he28]
  · change f 29 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he29]
  · change f 30 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he30]
  · change f 31 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z31]
  · change f 32 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he32]
  · change f 33 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z33]
  · change f 34 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he34]
  · change f 35 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he35]
  · change f 36 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he36]
  · change f 37 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he37]
  · change f 38 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z38]
  · change f 39 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z39]
  · change f 40 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he40]
  · change f 41 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he41]

theorem badFlower_repr_2 (f : Fin 42 → ZMod 5)
    (h : ComplementSupported badFlowerGraph (badFlowerCover 2) f) :
    ∀ e, f e = badFlowerExpr 2 (fun j => f (badFlowerRep 2 j)) e := by
  have z2 := h.2 (2 : Fin 42) (by decide)
  have z3 := h.2 (3 : Fin 42) (by decide)
  have z6 := h.2 (6 : Fin 42) (by decide)
  have z10 := h.2 (10 : Fin 42) (by decide)
  have z14 := h.2 (14 : Fin 42) (by decide)
  have z16 := h.2 (16 : Fin 42) (by decide)
  have z18 := h.2 (18 : Fin 42) (by decide)
  have z23 := h.2 (23 : Fin 42) (by decide)
  have z25 := h.2 (25 : Fin 42) (by decide)
  have z27 := h.2 (27 : Fin 42) (by decide)
  have z32 := h.2 (32 : Fin 42) (by decide)
  have z34 := h.2 (34 : Fin 42) (by decide)
  have z36 := h.2 (36 : Fin 42) (by decide)
  have z40 := h.2 (40 : Fin 42) (by decide)
  have hv1 := h.1 (1 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv1
  simp [badFlowerIncidence,badFlowerGraph,z3] at hv1
  have he4 : f 4 = f 0 := by
    linear_combination (1) * hv1
  have hv25 := h.1 (25 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv25
  simp [badFlowerIncidence,badFlowerGraph,z36] at hv25
  have he39 : f 39 = -f 0 := by
    linear_combination (-1) * hv25 + (-1) * he4
  have hv24 := h.1 (24 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv24
  simp [badFlowerIncidence,badFlowerGraph,z40] at hv24
  have he41 : f 41 = f 0 := by
    linear_combination (1) * hv24 + (-1) * he39
  have hv27 := h.1 (27 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv27
  simp [badFlowerIncidence,badFlowerGraph,z6] at hv27
  have he38 : f 38 = -f 0 := by
    linear_combination (-1) * hv27 + (-1) * he41
  have hv23 := h.1 (23 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv23
  simp [badFlowerIncidence,badFlowerGraph,z32] at hv23
  have he35 : f 35 = -f 0 := by
    linear_combination (-1) * hv23 + (1) * he38
  have hv20 := h.1 (20 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv20
  simp [badFlowerIncidence,badFlowerGraph,z34] at hv20
  have he33 : f 33 = f 0 := by
    linear_combination (1) * hv20 + (-1) * he35
  have hv21 := h.1 (21 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv21
  simp [badFlowerIncidence,badFlowerGraph,z36] at hv21
  have he30 : f 30 = -f 0 := by
    linear_combination (-1) * hv21 + (-1) * he33
  have hv17 := h.1 (17 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv17
  simp [badFlowerIncidence,badFlowerGraph,z27] at hv17
  have he24 : f 24 = -f 0 := by
    linear_combination (-1) * hv17 + (1) * he30
  have hv13 := h.1 (13 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv13
  simp [badFlowerIncidence,badFlowerGraph,z18] at hv13
  have he21 : f 21 = -f 0 := by
    linear_combination (-1) * hv13 + (1) * he24
  have hv12 := h.1 (12 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv12
  simp [badFlowerIncidence,badFlowerGraph,z23] at hv12
  have he22 : f 22 = f 0 := by
    linear_combination (1) * hv12 + (-1) * he21
  have hv14 := h.1 (14 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv14
  simp [badFlowerIncidence,badFlowerGraph,z25] at hv14
  have he19 : f 19 = -f 0 := by
    linear_combination (-1) * hv14 + (-1) * he22
  have hv10 := h.1 (10 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv10
  simp [badFlowerIncidence,badFlowerGraph,z16] at hv10
  have he13 : f 13 = -f 0 := by
    linear_combination (-1) * hv10 + (1) * he19
  have hv6 := h.1 (6 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv6
  simp [badFlowerIncidence,badFlowerGraph,z10] at hv6
  have he5 : f 5 = -f 0 := by
    linear_combination (-1) * hv6 + (1) * he13
  have hv2 := h.1 (2 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv2
  simp [badFlowerIncidence,badFlowerGraph,z6] at hv2
  have he1 : f 1 = -f 0 := by
    linear_combination (-1) * hv2 + (1) * he5
  have hv7 := h.1 (7 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv7
  simp [badFlowerIncidence,badFlowerGraph,z14] at hv7
  have he11 : f 11 = -f 7 := by
    linear_combination (-1) * hv7
  have hv4 := h.1 (4 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv4
  simp [badFlowerIncidence,badFlowerGraph,z10] at hv4
  have he9 : f 9 = f 7 := by
    linear_combination (1) * hv4 + (-1) * he11
  have hv5 := h.1 (5 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv5
  simp [badFlowerIncidence,badFlowerGraph,z3] at hv5
  have he12 : f 12 = f 7 := by
    linear_combination (1) * hv5 + (1) * he9
  have hv9 := h.1 (9 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv9
  simp [badFlowerIncidence,badFlowerGraph,z18] at hv9
  have he15 : f 15 = -f 7 := by
    linear_combination (-1) * hv9 + (-1) * he12
  have hv8 := h.1 (8 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv8
  simp [badFlowerIncidence,badFlowerGraph,z16] at hv8
  have he17 : f 17 = f 7 := by
    linear_combination (1) * hv8 + (-1) * he15
  have hv11 := h.1 (11 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv11
  simp [badFlowerIncidence,badFlowerGraph,z14] at hv11
  have he20 : f 20 = f 7 := by
    linear_combination (1) * hv11 + (1) * he17
  have hv15 := h.1 (15 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv15
  simp [badFlowerIncidence,badFlowerGraph,z23] at hv15
  have he26 : f 26 = f 7 := by
    linear_combination (1) * hv15 + (1) * he20
  have hv19 := h.1 (19 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv19
  simp [badFlowerIncidence,badFlowerGraph,z32] at hv19
  have he29 : f 29 = -f 7 := by
    linear_combination (-1) * hv19 + (-1) * he26
  have hv16 := h.1 (16 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv16
  simp [badFlowerIncidence,badFlowerGraph,z27] at hv16
  have he28 : f 28 = f 7 := by
    linear_combination (1) * hv16 + (-1) * he29
  have hv18 := h.1 (18 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv18
  simp [badFlowerIncidence,badFlowerGraph,z25] at hv18
  have he31 : f 31 = f 7 := by
    linear_combination (1) * hv18 + (1) * he28
  have hv22 := h.1 (22 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv22
  simp [badFlowerIncidence,badFlowerGraph,z34] at hv22
  have he37 : f 37 = f 7 := by
    linear_combination (1) * hv22 + (1) * he31
  have hv26 := h.1 (26 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv26
  simp [badFlowerIncidence,badFlowerGraph,z40] at hv26
  have he8 : f 8 = -f 7 := by
    linear_combination (-1) * hv26 + (-1) * he37
  intro e
  fin_cases e
  · change f 0 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp
  · change f 1 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he1]
  · change f 2 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z2]
  · change f 3 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z3]
  · change f 4 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he4]
  · change f 5 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he5]
  · change f 6 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z6]
  · change f 7 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp
  · change f 8 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he8]
  · change f 9 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he9]
  · change f 10 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z10]
  · change f 11 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he11]
  · change f 12 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he12]
  · change f 13 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he13]
  · change f 14 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z14]
  · change f 15 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he15]
  · change f 16 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z16]
  · change f 17 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he17]
  · change f 18 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z18]
  · change f 19 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he19]
  · change f 20 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he20]
  · change f 21 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he21]
  · change f 22 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he22]
  · change f 23 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z23]
  · change f 24 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he24]
  · change f 25 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z25]
  · change f 26 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he26]
  · change f 27 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z27]
  · change f 28 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he28]
  · change f 29 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he29]
  · change f 30 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he30]
  · change f 31 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he31]
  · change f 32 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z32]
  · change f 33 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he33]
  · change f 34 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z34]
  · change f 35 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he35]
  · change f 36 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z36]
  · change f 37 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he37]
  · change f 38 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he38]
  · change f 39 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he39]
  · change f 40 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z40]
  · change f 41 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he41]

theorem badFlower_repr_3 (f : Fin 42 → ZMod 5)
    (h : ComplementSupported badFlowerGraph (badFlowerCover 3) f) :
    ∀ e, f e = badFlowerExpr 3 (fun j => f (badFlowerRep 3 j)) e := by
  have z1 := h.2 (1 : Fin 42) (by decide)
  have z4 := h.2 (4 : Fin 42) (by decide)
  have z7 := h.2 (7 : Fin 42) (by decide)
  have z9 := h.2 (9 : Fin 42) (by decide)
  have z13 := h.2 (13 : Fin 42) (by decide)
  have z15 := h.2 (15 : Fin 42) (by decide)
  have z20 := h.2 (20 : Fin 42) (by decide)
  have z22 := h.2 (22 : Fin 42) (by decide)
  have z24 := h.2 (24 : Fin 42) (by decide)
  have z29 := h.2 (29 : Fin 42) (by decide)
  have z31 := h.2 (31 : Fin 42) (by decide)
  have z33 := h.2 (33 : Fin 42) (by decide)
  have z38 := h.2 (38 : Fin 42) (by decide)
  have z40 := h.2 (40 : Fin 42) (by decide)
  have hv1 := h.1 (1 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv1
  simp [badFlowerIncidence,badFlowerGraph,z4] at hv1
  have he3 : f 3 = f 0 := by
    linear_combination (1) * hv1
  have hv5 := h.1 (5 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv5
  simp [badFlowerIncidence,badFlowerGraph,z9] at hv5
  have he12 : f 12 = f 0 := by
    linear_combination (1) * hv5 + (1) * he3
  have hv9 := h.1 (9 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv9
  simp [badFlowerIncidence,badFlowerGraph,z15] at hv9
  have he18 : f 18 = f 0 := by
    linear_combination (1) * hv9 + (1) * he12
  have hv13 := h.1 (13 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv13
  simp [badFlowerIncidence,badFlowerGraph,z24] at hv13
  have he21 : f 21 = -f 0 := by
    linear_combination (-1) * hv13 + (-1) * he18
  have hv12 := h.1 (12 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv12
  simp [badFlowerIncidence,badFlowerGraph,z22] at hv12
  have he23 : f 23 = f 0 := by
    linear_combination (1) * hv12 + (-1) * he21
  have hv15 := h.1 (15 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv15
  simp [badFlowerIncidence,badFlowerGraph,z20] at hv15
  have he26 : f 26 = f 0 := by
    linear_combination (1) * hv15 + (1) * he23
  have hv19 := h.1 (19 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv19
  simp [badFlowerIncidence,badFlowerGraph,z29] at hv19
  have he32 : f 32 = f 0 := by
    linear_combination (1) * hv19 + (1) * he26
  have hv23 := h.1 (23 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv23
  simp [badFlowerIncidence,badFlowerGraph,z38] at hv23
  have he35 : f 35 = -f 0 := by
    linear_combination (-1) * hv23 + (-1) * he32
  have hv20 := h.1 (20 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv20
  simp [badFlowerIncidence,badFlowerGraph,z33] at hv20
  have he34 : f 34 = f 0 := by
    linear_combination (1) * hv20 + (-1) * he35
  have hv22 := h.1 (22 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv22
  simp [badFlowerIncidence,badFlowerGraph,z31] at hv22
  have he37 : f 37 = f 0 := by
    linear_combination (1) * hv22 + (1) * he34
  have hv26 := h.1 (26 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv26
  simp [badFlowerIncidence,badFlowerGraph,z40] at hv26
  have he8 : f 8 = -f 0 := by
    linear_combination (-1) * hv26 + (-1) * he37
  have hv3 := h.1 (3 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv3
  simp [badFlowerIncidence,badFlowerGraph,z7] at hv3
  have he2 : f 2 = -f 0 := by
    linear_combination (-1) * hv3 + (1) * he8
  have hv6 := h.1 (6 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv6
  simp [badFlowerIncidence,badFlowerGraph,z13] at hv6
  have he10 : f 10 = -f 5 := by
    linear_combination (-1) * hv6
  have hv4 := h.1 (4 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv4
  simp [badFlowerIncidence,badFlowerGraph,z9] at hv4
  have he11 : f 11 = f 5 := by
    linear_combination (1) * hv4 + (-1) * he10
  have hv7 := h.1 (7 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv7
  simp [badFlowerIncidence,badFlowerGraph,z7] at hv7
  have he14 : f 14 = f 5 := by
    linear_combination (1) * hv7 + (1) * he11
  have hv11 := h.1 (11 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv11
  simp [badFlowerIncidence,badFlowerGraph,z20] at hv11
  have he17 : f 17 = -f 5 := by
    linear_combination (-1) * hv11 + (-1) * he14
  have hv8 := h.1 (8 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv8
  simp [badFlowerIncidence,badFlowerGraph,z15] at hv8
  have he16 : f 16 = f 5 := by
    linear_combination (1) * hv8 + (-1) * he17
  have hv10 := h.1 (10 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv10
  simp [badFlowerIncidence,badFlowerGraph,z13] at hv10
  have he19 : f 19 = f 5 := by
    linear_combination (1) * hv10 + (1) * he16
  have hv14 := h.1 (14 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv14
  simp [badFlowerIncidence,badFlowerGraph,z22] at hv14
  have he25 : f 25 = f 5 := by
    linear_combination (1) * hv14 + (1) * he19
  have hv18 := h.1 (18 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv18
  simp [badFlowerIncidence,badFlowerGraph,z31] at hv18
  have he28 : f 28 = -f 5 := by
    linear_combination (-1) * hv18 + (-1) * he25
  have hv16 := h.1 (16 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv16
  simp [badFlowerIncidence,badFlowerGraph,z29] at hv16
  have he27 : f 27 = f 5 := by
    linear_combination (1) * hv16 + (-1) * he28
  have hv17 := h.1 (17 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv17
  simp [badFlowerIncidence,badFlowerGraph,z24] at hv17
  have he30 : f 30 = f 5 := by
    linear_combination (1) * hv17 + (1) * he27
  have hv21 := h.1 (21 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv21
  simp [badFlowerIncidence,badFlowerGraph,z33] at hv21
  have he36 : f 36 = f 5 := by
    linear_combination (1) * hv21 + (1) * he30
  have hv25 := h.1 (25 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv25
  simp [badFlowerIncidence,badFlowerGraph,z4] at hv25
  have he39 : f 39 = -f 5 := by
    linear_combination (-1) * hv25 + (-1) * he36
  have hv24 := h.1 (24 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv24
  simp [badFlowerIncidence,badFlowerGraph,z40] at hv24
  have he41 : f 41 = f 5 := by
    linear_combination (1) * hv24 + (-1) * he39
  have hv27 := h.1 (27 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv27
  simp [badFlowerIncidence,badFlowerGraph,z38] at hv27
  have he6 : f 6 = -f 5 := by
    linear_combination (-1) * hv27 + (-1) * he41
  intro e
  fin_cases e
  · change f 0 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp
  · change f 1 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z1]
  · change f 2 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he2]
  · change f 3 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he3]
  · change f 4 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z4]
  · change f 5 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp
  · change f 6 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he6]
  · change f 7 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z7]
  · change f 8 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he8]
  · change f 9 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z9]
  · change f 10 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he10]
  · change f 11 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he11]
  · change f 12 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he12]
  · change f 13 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z13]
  · change f 14 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he14]
  · change f 15 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z15]
  · change f 16 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he16]
  · change f 17 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he17]
  · change f 18 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he18]
  · change f 19 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he19]
  · change f 20 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z20]
  · change f 21 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he21]
  · change f 22 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z22]
  · change f 23 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he23]
  · change f 24 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z24]
  · change f 25 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he25]
  · change f 26 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he26]
  · change f 27 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he27]
  · change f 28 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he28]
  · change f 29 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z29]
  · change f 30 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he30]
  · change f 31 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z31]
  · change f 32 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he32]
  · change f 33 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z33]
  · change f 34 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he34]
  · change f 35 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he35]
  · change f 36 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he36]
  · change f 37 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [he37]
  · change f 38 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z38]
  · change f 39 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 5
    simp [he39]
  · change f 40 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 5
    simp [z40]
  · change f 41 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 5
    simp [he41]

theorem badFlower_repr_4 (f : Fin 42 → ZMod 5)
    (h : ComplementSupported badFlowerGraph (badFlowerCover 4) f) :
    ∀ e, f e = badFlowerExpr 4 (fun j => f (badFlowerRep 4 j)) e := by
  have z0 := h.2 (0 : Fin 42) (by decide)
  have z5 := h.2 (5 : Fin 42) (by decide)
  have z8 := h.2 (8 : Fin 42) (by decide)
  have z11 := h.2 (11 : Fin 42) (by decide)
  have z12 := h.2 (12 : Fin 42) (by decide)
  have z17 := h.2 (17 : Fin 42) (by decide)
  have z19 := h.2 (19 : Fin 42) (by decide)
  have z23 := h.2 (23 : Fin 42) (by decide)
  have z24 := h.2 (24 : Fin 42) (by decide)
  have z28 := h.2 (28 : Fin 42) (by decide)
  have z32 := h.2 (32 : Fin 42) (by decide)
  have z34 := h.2 (34 : Fin 42) (by decide)
  have z36 := h.2 (36 : Fin 42) (by decide)
  have z41 := h.2 (41 : Fin 42) (by decide)
  have hv2 := h.1 (2 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv2
  simp [badFlowerIncidence,badFlowerGraph,z5] at hv2
  have he6 : f 6 = f 1 := by
    linear_combination (1) * hv2
  have hv27 := h.1 (27 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv27
  simp [badFlowerIncidence,badFlowerGraph,z41] at hv27
  have he38 : f 38 = -f 1 := by
    linear_combination (-1) * hv27 + (-1) * he6
  have hv23 := h.1 (23 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv23
  simp [badFlowerIncidence,badFlowerGraph,z32] at hv23
  have he35 : f 35 = -f 1 := by
    linear_combination (-1) * hv23 + (1) * he38
  have hv20 := h.1 (20 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv20
  simp [badFlowerIncidence,badFlowerGraph,z34] at hv20
  have he33 : f 33 = f 1 := by
    linear_combination (1) * hv20 + (-1) * he35
  have hv21 := h.1 (21 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv21
  simp [badFlowerIncidence,badFlowerGraph,z36] at hv21
  have he30 : f 30 = -f 1 := by
    linear_combination (-1) * hv21 + (-1) * he33
  have hv17 := h.1 (17 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv17
  simp [badFlowerIncidence,badFlowerGraph,z24] at hv17
  have he27 : f 27 = -f 1 := by
    linear_combination (-1) * hv17 + (1) * he30
  have hv16 := h.1 (16 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv16
  simp [badFlowerIncidence,badFlowerGraph,z28] at hv16
  have he29 : f 29 = f 1 := by
    linear_combination (1) * hv16 + (-1) * he27
  have hv19 := h.1 (19 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv19
  simp [badFlowerIncidence,badFlowerGraph,z32] at hv19
  have he26 : f 26 = -f 1 := by
    linear_combination (-1) * hv19 + (-1) * he29
  have hv15 := h.1 (15 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv15
  simp [badFlowerIncidence,badFlowerGraph,z23] at hv15
  have he20 : f 20 = -f 1 := by
    linear_combination (-1) * hv15 + (1) * he26
  have hv11 := h.1 (11 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv11
  simp [badFlowerIncidence,badFlowerGraph,z17] at hv11
  have he14 : f 14 = -f 1 := by
    linear_combination (-1) * hv11 + (1) * he20
  have hv7 := h.1 (7 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv7
  simp [badFlowerIncidence,badFlowerGraph,z11] at hv7
  have he7 : f 7 = -f 1 := by
    linear_combination (-1) * hv7 + (1) * he14
  have hv3 := h.1 (3 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv3
  simp [badFlowerIncidence,badFlowerGraph,z8] at hv3
  have he2 : f 2 = -f 1 := by
    linear_combination (-1) * hv3 + (1) * he7
  have hv5 := h.1 (5 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv5
  simp [badFlowerIncidence,badFlowerGraph,z12] at hv5
  have he9 : f 9 = -f 3 := by
    linear_combination (-1) * hv5
  have hv4 := h.1 (4 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv4
  simp [badFlowerIncidence,badFlowerGraph,z11] at hv4
  have he10 : f 10 = f 3 := by
    linear_combination (1) * hv4 + (-1) * he9
  have hv6 := h.1 (6 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv6
  simp [badFlowerIncidence,badFlowerGraph,z5] at hv6
  have he13 : f 13 = f 3 := by
    linear_combination (1) * hv6 + (1) * he10
  have hv10 := h.1 (10 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv10
  simp [badFlowerIncidence,badFlowerGraph,z19] at hv10
  have he16 : f 16 = -f 3 := by
    linear_combination (-1) * hv10 + (-1) * he13
  have hv8 := h.1 (8 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv8
  simp [badFlowerIncidence,badFlowerGraph,z17] at hv8
  have he15 : f 15 = f 3 := by
    linear_combination (1) * hv8 + (-1) * he16
  have hv9 := h.1 (9 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv9
  simp [badFlowerIncidence,badFlowerGraph,z12] at hv9
  have he18 : f 18 = f 3 := by
    linear_combination (1) * hv9 + (1) * he15
  have hv13 := h.1 (13 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv13
  simp [badFlowerIncidence,badFlowerGraph,z24] at hv13
  have he21 : f 21 = -f 3 := by
    linear_combination (-1) * hv13 + (-1) * he18
  have hv12 := h.1 (12 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv12
  simp [badFlowerIncidence,badFlowerGraph,z23] at hv12
  have he22 : f 22 = f 3 := by
    linear_combination (1) * hv12 + (-1) * he21
  have hv14 := h.1 (14 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv14
  simp [badFlowerIncidence,badFlowerGraph,z19] at hv14
  have he25 : f 25 = f 3 := by
    linear_combination (1) * hv14 + (1) * he22
  have hv18 := h.1 (18 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv18
  simp [badFlowerIncidence,badFlowerGraph,z28] at hv18
  have he31 : f 31 = f 3 := by
    linear_combination (1) * hv18 + (1) * he25
  have hv22 := h.1 (22 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv22
  simp [badFlowerIncidence,badFlowerGraph,z34] at hv22
  have he37 : f 37 = f 3 := by
    linear_combination (1) * hv22 + (1) * he31
  have hv26 := h.1 (26 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv26
  simp [badFlowerIncidence,badFlowerGraph,z8] at hv26
  have he40 : f 40 = -f 3 := by
    linear_combination (-1) * hv26 + (-1) * he37
  have hv24 := h.1 (24 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv24
  simp [badFlowerIncidence,badFlowerGraph,z41] at hv24
  have he39 : f 39 = f 3 := by
    linear_combination (1) * hv24 + (-1) * he40
  have hv25 := h.1 (25 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv25
  simp [badFlowerIncidence,badFlowerGraph,z36] at hv25
  have he4 : f 4 = -f 3 := by
    linear_combination (-1) * hv25 + (-1) * he39
  intro e
  fin_cases e
  · change f 0 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z0]
  · change f 1 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp
  · change f 2 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he2]
  · change f 3 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp
  · change f 4 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he4]
  · change f 5 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z5]
  · change f 6 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he6]
  · change f 7 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he7]
  · change f 8 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z8]
  · change f 9 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he9]
  · change f 10 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he10]
  · change f 11 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z11]
  · change f 12 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z12]
  · change f 13 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he13]
  · change f 14 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he14]
  · change f 15 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he15]
  · change f 16 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he16]
  · change f 17 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z17]
  · change f 18 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he18]
  · change f 19 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z19]
  · change f 20 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he20]
  · change f 21 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he21]
  · change f 22 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he22]
  · change f 23 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z23]
  · change f 24 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z24]
  · change f 25 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he25]
  · change f 26 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he26]
  · change f 27 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he27]
  · change f 28 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z28]
  · change f 29 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he29]
  · change f 30 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he30]
  · change f 31 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he31]
  · change f 32 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z32]
  · change f 33 = (1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he33]
  · change f 34 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z34]
  · change f 35 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he35]
  · change f 36 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z36]
  · change f 37 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he37]
  · change f 38 = (-1 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [he38]
  · change f 39 = (0 : ZMod 5)*f 1 + (1 : ZMod 5)*f 3
    simp [he39]
  · change f 40 = (0 : ZMod 5)*f 1 + (-1 : ZMod 5)*f 3
    simp [he40]
  · change f 41 = (0 : ZMod 5)*f 1 + (0 : ZMod 5)*f 3
    simp [z41]

theorem badFlower_repr_5 (f : Fin 42 → ZMod 5)
    (h : ComplementSupported badFlowerGraph (badFlowerCover 5) f) :
    ∀ e, f e = badFlowerExpr 5 (fun j => f (badFlowerRep 5 j)) e := by
  have z2 := h.2 (2 : Fin 42) (by decide)
  have z4 := h.2 (4 : Fin 42) (by decide)
  have z5 := h.2 (5 : Fin 42) (by decide)
  have z11 := h.2 (11 : Fin 42) (by decide)
  have z12 := h.2 (12 : Fin 42) (by decide)
  have z16 := h.2 (16 : Fin 42) (by decide)
  have z20 := h.2 (20 : Fin 42) (by decide)
  have z21 := h.2 (21 : Fin 42) (by decide)
  have z25 := h.2 (25 : Fin 42) (by decide)
  have z29 := h.2 (29 : Fin 42) (by decide)
  have z30 := h.2 (30 : Fin 42) (by decide)
  have z35 := h.2 (35 : Fin 42) (by decide)
  have z37 := h.2 (37 : Fin 42) (by decide)
  have z41 := h.2 (41 : Fin 42) (by decide)
  have hv1 := h.1 (1 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv1
  simp [badFlowerIncidence,badFlowerGraph,z4] at hv1
  have he3 : f 3 = f 0 := by
    linear_combination (1) * hv1
  have hv5 := h.1 (5 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv5
  simp [badFlowerIncidence,badFlowerGraph,z12] at hv5
  have he9 : f 9 = -f 0 := by
    linear_combination (-1) * hv5 + (-1) * he3
  have hv4 := h.1 (4 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv4
  simp [badFlowerIncidence,badFlowerGraph,z11] at hv4
  have he10 : f 10 = f 0 := by
    linear_combination (1) * hv4 + (-1) * he9
  have hv6 := h.1 (6 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv6
  simp [badFlowerIncidence,badFlowerGraph,z5] at hv6
  have he13 : f 13 = f 0 := by
    linear_combination (1) * hv6 + (1) * he10
  have hv10 := h.1 (10 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv10
  simp [badFlowerIncidence,badFlowerGraph,z16] at hv10
  have he19 : f 19 = f 0 := by
    linear_combination (1) * hv10 + (1) * he13
  have hv14 := h.1 (14 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv14
  simp [badFlowerIncidence,badFlowerGraph,z25] at hv14
  have he22 : f 22 = -f 0 := by
    linear_combination (-1) * hv14 + (-1) * he19
  have hv12 := h.1 (12 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv12
  simp [badFlowerIncidence,badFlowerGraph,z21] at hv12
  have he23 : f 23 = f 0 := by
    linear_combination (1) * hv12 + (-1) * he22
  have hv15 := h.1 (15 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv15
  simp [badFlowerIncidence,badFlowerGraph,z20] at hv15
  have he26 : f 26 = f 0 := by
    linear_combination (1) * hv15 + (1) * he23
  have hv19 := h.1 (19 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv19
  simp [badFlowerIncidence,badFlowerGraph,z29] at hv19
  have he32 : f 32 = f 0 := by
    linear_combination (1) * hv19 + (1) * he26
  have hv23 := h.1 (23 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv23
  simp [badFlowerIncidence,badFlowerGraph,z35] at hv23
  have he38 : f 38 = f 0 := by
    linear_combination (1) * hv23 + (1) * he32
  have hv27 := h.1 (27 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv27
  simp [badFlowerIncidence,badFlowerGraph,z41] at hv27
  have he6 : f 6 = -f 0 := by
    linear_combination (-1) * hv27 + (-1) * he38
  have hv2 := h.1 (2 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv2
  simp [badFlowerIncidence,badFlowerGraph,z5] at hv2
  have he1 : f 1 = -f 0 := by
    linear_combination (-1) * hv2 + (1) * he6
  have hv7 := h.1 (7 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv7
  simp [badFlowerIncidence,badFlowerGraph,z11] at hv7
  have he14 : f 14 = f 7 := by
    linear_combination (1) * hv7
  have hv11 := h.1 (11 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv11
  simp [badFlowerIncidence,badFlowerGraph,z20] at hv11
  have he17 : f 17 = -f 7 := by
    linear_combination (-1) * hv11 + (-1) * he14
  have hv8 := h.1 (8 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv8
  simp [badFlowerIncidence,badFlowerGraph,z16] at hv8
  have he15 : f 15 = f 7 := by
    linear_combination (1) * hv8 + (-1) * he17
  have hv9 := h.1 (9 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv9
  simp [badFlowerIncidence,badFlowerGraph,z12] at hv9
  have he18 : f 18 = f 7 := by
    linear_combination (1) * hv9 + (1) * he15
  have hv13 := h.1 (13 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv13
  simp [badFlowerIncidence,badFlowerGraph,z21] at hv13
  have he24 : f 24 = f 7 := by
    linear_combination (1) * hv13 + (1) * he18
  have hv17 := h.1 (17 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv17
  simp [badFlowerIncidence,badFlowerGraph,z30] at hv17
  have he27 : f 27 = -f 7 := by
    linear_combination (-1) * hv17 + (-1) * he24
  have hv16 := h.1 (16 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv16
  simp [badFlowerIncidence,badFlowerGraph,z29] at hv16
  have he28 : f 28 = f 7 := by
    linear_combination (1) * hv16 + (-1) * he27
  have hv18 := h.1 (18 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv18
  simp [badFlowerIncidence,badFlowerGraph,z25] at hv18
  have he31 : f 31 = f 7 := by
    linear_combination (1) * hv18 + (1) * he28
  have hv22 := h.1 (22 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv22
  simp [badFlowerIncidence,badFlowerGraph,z37] at hv22
  have he34 : f 34 = -f 7 := by
    linear_combination (-1) * hv22 + (-1) * he31
  have hv20 := h.1 (20 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv20
  simp [badFlowerIncidence,badFlowerGraph,z35] at hv20
  have he33 : f 33 = f 7 := by
    linear_combination (1) * hv20 + (-1) * he34
  have hv21 := h.1 (21 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv21
  simp [badFlowerIncidence,badFlowerGraph,z30] at hv21
  have he36 : f 36 = f 7 := by
    linear_combination (1) * hv21 + (1) * he33
  have hv25 := h.1 (25 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv25
  simp [badFlowerIncidence,badFlowerGraph,z4] at hv25
  have he39 : f 39 = -f 7 := by
    linear_combination (-1) * hv25 + (-1) * he36
  have hv24 := h.1 (24 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv24
  simp [badFlowerIncidence,badFlowerGraph,z41] at hv24
  have he40 : f 40 = f 7 := by
    linear_combination (1) * hv24 + (-1) * he39
  have hv26 := h.1 (26 : Fin 28)
  rw [← badFlowerFlow_local_eq] at hv26
  simp [badFlowerIncidence,badFlowerGraph,z37] at hv26
  have he8 : f 8 = -f 7 := by
    linear_combination (-1) * hv26 + (-1) * he40
  intro e
  fin_cases e
  · change f 0 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp
  · change f 1 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he1]
  · change f 2 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z2]
  · change f 3 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he3]
  · change f 4 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z4]
  · change f 5 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z5]
  · change f 6 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he6]
  · change f 7 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp
  · change f 8 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he8]
  · change f 9 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he9]
  · change f 10 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he10]
  · change f 11 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z11]
  · change f 12 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z12]
  · change f 13 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he13]
  · change f 14 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he14]
  · change f 15 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he15]
  · change f 16 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z16]
  · change f 17 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he17]
  · change f 18 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he18]
  · change f 19 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he19]
  · change f 20 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z20]
  · change f 21 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z21]
  · change f 22 = (-1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he22]
  · change f 23 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he23]
  · change f 24 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he24]
  · change f 25 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z25]
  · change f 26 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he26]
  · change f 27 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he27]
  · change f 28 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he28]
  · change f 29 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z29]
  · change f 30 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z30]
  · change f 31 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he31]
  · change f 32 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he32]
  · change f 33 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he33]
  · change f 34 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he34]
  · change f 35 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z35]
  · change f 36 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he36]
  · change f 37 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z37]
  · change f 38 = (1 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [he38]
  · change f 39 = (0 : ZMod 5)*f 0 + (-1 : ZMod 5)*f 7
    simp [he39]
  · change f 40 = (0 : ZMod 5)*f 0 + (1 : ZMod 5)*f 7
    simp [he40]
  · change f 41 = (0 : ZMod 5)*f 0 + (0 : ZMod 5)*f 7
    simp [z41]

theorem badFlower_repr (i : Fin 6) (f : Fin 42 → ZMod 5)
    (h : ComplementSupported badFlowerGraph (badFlowerCover i) f) :
    ∀ e, f e = badFlowerExpr i (fun j => f (badFlowerRep i j)) e := by
  fin_cases i
  · exact badFlower_repr_0 f h
  · exact badFlower_repr_1 f h
  · exact badFlower_repr_2 f h
  · exact badFlower_repr_3 f h
  · exact badFlower_repr_4 f h
  · exact badFlower_repr_5 f h

def badFlowerFourFlow (i : Fin 6) : Fin 42 → ZMod 5 := fun e =>
  (([[0,0,0,4,1,0,0,0,0,0,0,0,4,0,0,1,4,0,0,4,0,0,0,0,0,4,0,0,0,0,0,4,0,4,1,0,4,0,0,0,0,0],[4,0,1,0,4,1,4,1,0,1,0,4,1,1,0,0,4,1,1,0,1,0,1,4,1,1,0,0,4,1,1,0,1,0,1,4,1,1,0,0,4,1],[3,2,0,0,3,2,0,3,2,3,0,2,3,2,0,2,0,3,0,2,3,2,3,0,2,0,3,0,3,2,2,3,0,3,0,2,0,3,2,2,0,3],[0,0,0,0,0,3,2,0,0,0,2,3,0,0,3,0,3,2,0,3,0,0,0,0,0,3,0,3,2,0,3,0,0,0,0,0,3,0,0,2,0,3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]] : List (List (ZMod 5))).getD i.val []).getD e.val 0

theorem badFlowerFourSupport (i : Fin 6) :
    ComplementSupported badFlowerGraph (badFlowerCover i) (badFlowerFourFlow i) := by
  constructor
  · intro v
    rw [← badFlowerFlow_local_eq]
    fin_cases i <;> fin_cases v <;> decide
  · fin_cases i <;> decide

theorem badFlowerFour_nz : ∀ e : Fin 42, (∑ i : Fin 6, badFlowerFourFlow i e) ≠ 0 := by
  intro e; fin_cases e <;> decide

theorem badFlowerFourActive : (Finset.univ.filter (fun i => badFlowerFourFlow i ≠ 0)).card ≤ 4 := by
  have hs : Finset.univ.filter (fun i => badFlowerFourFlow i ≠ 0) ⊆ ({0,1,2,3} : Finset (Fin 6)) := by
    intro i hi
    fin_cases i <;> simp_all
    all_goals apply hi; funext e; fin_cases e <;> decide
  exact (Finset.card_le_card hs).trans (by decide)

theorem badFlower_core_012 : ∀ a b c : ZMod 5,
  (a+-c) ≠ 0 →
  (a+b+-c) ≠ 0 →
  (b) ≠ 0 →
  (a) ≠ 0 →
  (b+-c) ≠ 0 →
  (b+c) ≠ 0 →
  (a+b) ≠ 0 →
  (c) ≠ 0 →
  (a+-b) ≠ 0 →
  (a+-b+-c) ≠ 0 →
  False := by decide
theorem badFlower_core_013 : ∀ a b c : ZMod 5,
  (a) ≠ 0 →
  (b+c) ≠ 0 →
  (a+c) ≠ 0 →
  (b) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+b) ≠ 0 →
  (a+-c) ≠ 0 →
  (c) ≠ 0 →
  (a+-b) ≠ 0 →
  False := by decide
theorem badFlower_core_014 : ∀ a b c : ZMod 5,
  (a+c) ≠ 0 →
  (a+b) ≠ 0 →
  (b+-c) ≠ 0 →
  (a) ≠ 0 →
  (a+-c) ≠ 0 →
  (b) ≠ 0 →
  (c) ≠ 0 →
  (b+c) ≠ 0 →
  (a+-b) ≠ 0 →
  False := by decide
theorem badFlower_core_015 : ∀ a b c : ZMod 5,
  (a+-c) ≠ 0 →
  (a+b) ≠ 0 →
  (b+c) ≠ 0 →
  (a) ≠ 0 →
  (b+-c) ≠ 0 →
  (c) ≠ 0 →
  (b) ≠ 0 →
  (a+c) ≠ 0 →
  (a+-b) ≠ 0 →
  False := by decide
theorem badFlower_core_023 : ∀ a b c : ZMod 5,
  (a+-b) ≠ 0 →
  (a+-b+c) ≠ 0 →
  (c) ≠ 0 →
  (a+c) ≠ 0 →
  (b) ≠ 0 →
  (a+-c) ≠ 0 →
  (b+-c) ≠ 0 →
  (b+c) ≠ 0 →
  (a) ≠ 0 →
  (a+-b+-c) ≠ 0 →
  False := by decide
theorem badFlower_core_024 : ∀ a b c : ZMod 5,
  (a+c) ≠ 0 →
  (c) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+b) ≠ 0 →
  (a+-b) ≠ 0 →
  (a+-c) ≠ 0 →
  (b) ≠ 0 →
  (a+b+-c) ≠ 0 →
  (a) ≠ 0 →
  (a+-b+c) ≠ 0 →
  False := by decide
theorem badFlower_core_025 : ∀ a b c : ZMod 5,
  (b+c) ≠ 0 →
  (a+-b+-c) ≠ 0 →
  (a) ≠ 0 →
  (a+-b) ≠ 0 →
  (c) ≠ 0 →
  (a+-c) ≠ 0 →
  (b+-c) ≠ 0 →
  (b) ≠ 0 →
  (a+c) ≠ 0 →
  (a+-b+c) ≠ 0 →
  False := by decide
theorem badFlower_core_034 : ∀ a b c : ZMod 5,
  (b) ≠ 0 →
  (a+c) ≠ 0 →
  (c) ≠ 0 →
  (a+b) ≠ 0 →
  (a+-c) ≠ 0 →
  (a+-b) ≠ 0 →
  (a) ≠ 0 →
  (b+-c) ≠ 0 →
  (b+c) ≠ 0 →
  False := by decide
theorem badFlower_core_035 : ∀ a b c : ZMod 5,
  (b+c) ≠ 0 →
  (a+-c) ≠ 0 →
  (a+b) ≠ 0 →
  (c) ≠ 0 →
  (a) ≠ 0 →
  (a+-b) ≠ 0 →
  (a+-b+-c) ≠ 0 →
  (a+b+c) ≠ 0 →
  (b) ≠ 0 →
  (a+c) ≠ 0 →
  False := by decide
theorem badFlower_core_045 : ∀ a b c : ZMod 5,
  (c) ≠ 0 →
  (a+b+-c) ≠ 0 →
  (a+b) ≠ 0 →
  (a) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+-b) ≠ 0 →
  (a+-c) ≠ 0 →
  (b) ≠ 0 →
  (a+c) ≠ 0 →
  (a+-b+c) ≠ 0 →
  False := by decide
theorem badFlower_core_123 : ∀ a b c : ZMod 5,
  (b) ≠ 0 →
  (a+c) ≠ 0 →
  (c) ≠ 0 →
  (a+-b) ≠ 0 →
  (a+-c) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+b) ≠ 0 →
  (b+c) ≠ 0 →
  (a) ≠ 0 →
  False := by decide
theorem badFlower_core_124 : ∀ a b c : ZMod 5,
  (c) ≠ 0 →
  (a+-b) ≠ 0 →
  (a+-b+c) ≠ 0 →
  (a+c) ≠ 0 →
  (b) ≠ 0 →
  (b+c) ≠ 0 →
  (a+b+c) ≠ 0 →
  (a) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+b) ≠ 0 →
  False := by decide
theorem badFlower_core_125 : ∀ a b c : ZMod 5,
  (c) ≠ 0 →
  (a+-b) ≠ 0 →
  (a+c) ≠ 0 →
  (a+-b+c) ≠ 0 →
  (a) ≠ 0 →
  (b+-c) ≠ 0 →
  (b) ≠ 0 →
  (a+b+-c) ≠ 0 →
  (a+-c) ≠ 0 →
  (a+b) ≠ 0 →
  False := by decide
theorem badFlower_core_134 : ∀ a b c d e : ZMod 5,
  (d) ≠ 0 →
  (a+-e) ≠ 0 →
  (b+c) ≠ 0 →
  (b+c+-d) ≠ 0 →
  (a+e) ≠ 0 →
  (c+-e) ≠ 0 →
  (a+c) ≠ 0 →
  (c+-d) ≠ 0 →
  (e) ≠ 0 →
  (b+-c+e) ≠ 0 →
  (b+-c) ≠ 0 →
  (c) ≠ 0 →
  (b+-d) ≠ 0 →
  (a) ≠ 0 →
  (b+c+e) ≠ 0 →
  (b+d) ≠ 0 →
  (a+-c) ≠ 0 →
  False := by decide
theorem badFlower_core_135 : ∀ a b c d : ZMod 5,
  (a+c+d) ≠ 0 →
  (d) ≠ 0 →
  (a+c) ≠ 0 →
  (c+d) ≠ 0 →
  (a) ≠ 0 →
  (a+d) ≠ 0 →
  (a+-c) ≠ 0 →
  (b+d) ≠ 0 →
  (b) ≠ 0 →
  (c) ≠ 0 →
  (b+-d) ≠ 0 →
  (b+-c+-d) ≠ 0 →
  (b+c+d) ≠ 0 →
  False := by decide
theorem badFlower_core_145 : ∀ a b c d : ZMod 5,
  (a) ≠ 0 →
  (d) ≠ 0 →
  (a+b+c) ≠ 0 →
  (b+d) ≠ 0 →
  (a+b) ≠ 0 →
  (a+-d) ≠ 0 →
  (c) ≠ 0 →
  (b) ≠ 0 →
  (a+b+-c) ≠ 0 →
  (a+-c) ≠ 0 →
  (a+c) ≠ 0 →
  (b+-d) ≠ 0 →
  (a+b+-d) ≠ 0 →
  False := by decide
theorem badFlower_core_234 : ∀ a b c : ZMod 5,
  (a+-c) ≠ 0 →
  (a+-b) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+c) ≠ 0 →
  (a) ≠ 0 →
  (b+c) ≠ 0 →
  (b) ≠ 0 →
  (c) ≠ 0 →
  (a+b) ≠ 0 →
  False := by decide
theorem badFlower_core_235 : ∀ a b c : ZMod 5,
  (a) ≠ 0 →
  (a+-b) ≠ 0 →
  (b+c) ≠ 0 →
  (b) ≠ 0 →
  (a+-c) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+c) ≠ 0 →
  (c) ≠ 0 →
  (a+b) ≠ 0 →
  False := by decide
theorem badFlower_core_245 : ∀ a b c d : ZMod 5,
  (a+-b+d) ≠ 0 →
  (b) ≠ 0 →
  (a+-c) ≠ 0 →
  (a) ≠ 0 →
  (b+-d) ≠ 0 →
  (a+-c+-d) ≠ 0 →
  (c) ≠ 0 →
  (a+-d) ≠ 0 →
  (a+c) ≠ 0 →
  (a+c+-d) ≠ 0 →
  (d) ≠ 0 →
  (a+b) ≠ 0 →
  (a+b+-d) ≠ 0 →
  False := by decide
theorem badFlower_core_345 : ∀ a b c : ZMod 5,
  (a) ≠ 0 →
  (b+-c) ≠ 0 →
  (a+-b+c) ≠ 0 →
  (a+c) ≠ 0 →
  (b) ≠ 0 →
  (c) ≠ 0 →
  (a+-b+-c) ≠ 0 →
  (a+-c) ≠ 0 →
  (a+-b) ≠ 0 →
  (b+c) ≠ 0 →
  False := by decide

def badFlowerTriples : Fin 20 → Finset (Fin 6) :=
  ![{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},{1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}]

theorem badFlower_chooseTriple : ∀ A : Finset (Fin 6), A.card ≤ 3 →
    ∃ t : Fin 20, A ⊆ badFlowerTriples t := by decide

theorem badFlower_allTriples (t : Fin 20) (c : Fin 6 → Fin 2 → ZMod 5)
    (h : ∀ e : Fin 42, (∑ i : Fin 6, if i ∈ badFlowerTriples t then badFlowerExpr i (c i) e else 0) ≠ 0) :
    False := by
  fin_cases t
  · apply badFlower_core_012 (c 0 0) (c 1 1) (c 2 0)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (10 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (39 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (40 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (41 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_013 (c 0 0) (c 1 1) (c 3 1)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (10 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (17 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (27 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (39 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (40 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_014 (c 0 0) (c 1 1) (c 4 0)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (8 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (14 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (17 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (26 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (35 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (41 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_015 (c 0 0) (c 1 1) (c 5 0)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (21 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (26 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (35 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (38 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (41 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_023 (c 0 0) (c 2 0) (c 3 1)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (10 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (27 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (30 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (39 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (40 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (41 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_024 (c 0 0) (c 2 1) (c 4 0)
    · have he := h (2 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (7 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (1 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (8 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (-1 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (11 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (-1 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (14 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (17 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (1 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (1 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (29 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (-1 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_025 (c 0 0) (c 2 0) (c 5 0)
    · have he := h (0 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (2 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (10 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (30 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (32 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (38 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_034 (c 0 0) (c 3 0) (c 4 0)
    · have he := h (0 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (7 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (8 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (24 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (26 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (35 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_035 (c 0 0) (c 3 0) (c 5 0)
    · have he := h (0 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (2 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (9 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (21 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (32 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (35 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (38 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_045 (c 0 0) (c 4 0) (c 5 0)
    · have he := h (0 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (2 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((-1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (30 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((0 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (32 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (38 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change (((1 : ZMod 5)*c 0 0 + (0 : ZMod 5)*c 0 1)+((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_123 (c 1 1) (c 2 0) (c 3 1)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (10 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (16 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (19 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (39 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (40 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_124 (c 1 1) (c 2 0) (c 4 1)
    · have he := h (3 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (16 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (19 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (21 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (39 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (41 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_125 (c 1 1) (c 2 0) (c 5 0)
    · have he := h (3 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (16 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (19 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (21 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (35 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_134 (c 1 0) (c 1 1) (c 3 1) (c 4 0) (c 4 1)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (4 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (9 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((-1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (10 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (11 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (14 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (15 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (16 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (17 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (19 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (24 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((-1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (25 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (29 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (36 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((-1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_135 (c 1 0) (c 1 1) (c 3 0) (c 5 0)
    · have he := h (0 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (2 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((-1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (3 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (4 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (9 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((-1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (12 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((-1 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (21 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (32 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_145 (c 1 1) (c 4 1) (c 5 0) (c 5 1)
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (8 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (-1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (15 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (16 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (17 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (-1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (19 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (21 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (32 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (39 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (0 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (-1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (40 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+(((0 : ZMod 5)*c 1 0 + (-1 : ZMod 5)*c 1 1)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_234 (c 2 0) (c 3 1) (c 4 1)
    · have he := h (4 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (10 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (24 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (25 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (36 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (40 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (41 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+((0 : ZMod 5)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_235 (c 2 0) (c 3 1) (c 5 1)
    · have he := h (4 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (14 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (16 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (24 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (27 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (-1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (33 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (40 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (41 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
  · apply badFlower_core_245 (c 2 0) (c 4 0) (c 4 1) (c 5 0)
    · have he := h (1 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (2 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (4 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (6 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (13 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (16 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (19 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (21 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (-1 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (22 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (1 : ZMod 5)*c 4 1)+(((-1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (23 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (30 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (38 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 2 0 + (0 : ZMod 5)*c 2 1)+((0 : ZMod 5)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((1 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
  · apply badFlower_core_345 (c 3 1) (c 4 0) (c 5 1)
    · have he := h (5 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (7 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (14 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (17 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (-1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (20 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (24 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (27 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (-1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (28 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (-1 : ZMod 5)*c 3 1)+(((0 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      have hh := neg_ne_zero.mpr he
      convert hh using 1; ring
    · have he := h (30 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (1 : ZMod 5)*c 3 1)+(((-1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (0 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring
    · have he := h (33 : Fin 42)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at he
      change ((0 : ZMod 5)+((0 : ZMod 5)+((0 : ZMod 5)+(((0 : ZMod 5)*c 3 0 + (0 : ZMod 5)*c 3 1)+(((1 : ZMod 5)*c 4 0 + (0 : ZMod 5)*c 4 1)+(((0 : ZMod 5)*c 5 0 + (1 : ZMod 5)*c 5 1)+(0 : ZMod 5))))))) ≠ 0 at he
      convert he using 1; ring

theorem badFlower_fixedCover_noThree (fs : Fin 6 → Fin 42 → ZMod 5)
    (hf : ∀ i, ComplementSupported badFlowerGraph (badFlowerCover i) (fs i))
    (ha : (Finset.univ.filter (fun i => fs i ≠ 0)).card ≤ 3)
    (hn : ∀ e, (∑ i, fs i e) ≠ 0) : False := by
  classical
  obtain ⟨t,ht⟩ := badFlower_chooseTriple _ ha
  apply badFlower_allTriples t (fun i j => fs i (badFlowerRep i j))
  intro e
  have eEq : (∑ i : Fin 6, if i ∈ badFlowerTriples t then
        badFlowerExpr i (fun j => fs i (badFlowerRep i j)) e else 0) =
      ∑ i : Fin 6, fs i e := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ badFlowerTriples t
    · rw [ite_eq_left hi, ← badFlower_repr i (fs i) (hf i) e]
    · rw [ite_eq_right hi]
      have hz : fs i = 0 := by
        by_contra hz
        exact hi (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
      simp [hz]
  rw [eEq]
  exact hn e

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
open scoped BigOperators

theorem badFlowerFour_exact :
    (Finset.univ.filter (fun i => badFlowerFourFlow i ≠ 0)).card = 4 := by
  have hle := badFlowerFourActive
  by_contra hn
  have h3 : (Finset.univ.filter (fun i => badFlowerFourFlow i ≠ 0)).card ≤ 3 := by omega
  exact badFlower_fixedCover_noThree badFlowerFourFlow badFlowerFourSupport h3 badFlowerFour_nz

theorem badFlowerFixedCover_exactSeparation :
    Bridgeless badFlowerGraph ∧ BFCover badFlowerGraph badFlowerCover ∧
      (∃ fs : Fin 6 → Fin 42 → ZMod 5,
        (∀ i, ComplementSupported badFlowerGraph (badFlowerCover i) (fs i)) ∧
        (Finset.univ.filter (fun i => fs i ≠ 0)).card = 4 ∧
        NowhereZeroFlow badFlowerGraph (fun e => ∑ i, fs i e)) ∧
      (¬ ∃ fs : Fin 6 → Fin 42 → ZMod 5,
        (∀ i, ComplementSupported badFlowerGraph (badFlowerCover i) (fs i)) ∧
        (Finset.univ.filter (fun i => fs i ≠ 0)).card ≤ 3 ∧
        NowhereZeroFlow badFlowerGraph (fun e => ∑ i, fs i e)) := by
  refine ⟨badFlowerBridgeless,badFlowerBF,⟨badFlowerFourFlow,badFlowerFourSupport,badFlowerFour_exact,?_,badFlowerFour_nz⟩,?_⟩
  · exact flow_finset_sum _ Finset.univ _ fun i _ => (badFlowerFourSupport i).1
  · rintro ⟨fs,hf,ha,hn⟩
    exact badFlower_fixedCover_noThree fs hf ha hn.2

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo

end

namespace NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open CampaignXXVIII
universe u v
variable {V:Type u} {E:Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem threeCutCap_port_incident (G:CubicMultiGraph V E) (S:Finset V)
    (hc:(cutEdges G S).card=3) (e:CapEdge G S) :
    Incident (threeCutCap G S hc) e none ↔ e.val∈cutEdges G S := by
  change (capEndpoint S (G.src e.val)=none ∨ capEndpoint S (G.tgt e.val)=none) ↔ _
  simp only [capEndpoint_none_iff,cutEdges,Finset.mem_filter,Finset.mem_univ,true_and,Crosses]
  have ht : G.src e.val∈S ∨ G.tgt e.val∈S := e.property
  tauto

omit [Fintype V] in
theorem capCover_port_signature (G:CubicMultiGraph V E) (S:Finset V)
    (hc:(cutEdges G S).card=3) (M:Fin 6→Finset (CapEdge G S))
    (hM:BFCover (threeCutCap G S hc) M) :
    (∀ i,(capExtendMatching G S (M i)∩cutEdges G S).card=1) ∧
    (∀ e∈cutEdges G S,(Finset.univ.filter fun i=>e∈capExtendMatching G S (M i)).card=2) := by
  constructor
  · intro i
    have he : capExtendMatching G S (M i)∩cutEdges G S =
        ((M i).filter (fun e=>Incident (threeCutCap G S hc) e none)).map (capEdgeEmbedding G S) := by
      ext e
      simp only [capExtendMatching,Finset.mem_inter,Finset.mem_map,Finset.mem_filter]
      constructor
      · rintro ⟨⟨x,hx,hxe⟩,he⟩
        refine ⟨x,⟨hx,?_⟩,hxe⟩
        have hxe' : x.val=e := hxe
        exact (threeCutCap_port_incident G S hc x).mpr (hxe'.symm ▸ he)
      · rintro ⟨x,⟨hx,hp⟩,hxe⟩
        refine ⟨⟨x,hx,hxe⟩,?_⟩
        have hxe' : x.val=e := hxe
        exact hxe' ▸ (threeCutCap_port_incident G S hc x).mp hp
    rw [he,Finset.card_map]
    exact hM.1 i none
  · intro e he
    have hc' : Crosses G S e := (Finset.mem_filter.mp he).2
    let a : CapEdge G S := ⟨e,crosses_left_touch G S e hc'⟩
    simpa only [←capExtendMatching_mem G S] using hM.2 a

theorem threeCutCaps_matching_align (G:CubicMultiGraph V E) (S:Finset V)
    (hc:(cutEdges G S).card=3)
    (M:Fin 6→Finset (CapEdge G S))
    (N:Fin 6→Finset (CapEdge G (Finset.univ\S)))
    (hM:BFCover (threeCutCap G S hc) M)
    (hN:BFCover (threeCutCap G (Finset.univ\S) (by rwa [cutEdges_complement])) N) :
    ∃ π:Equiv.Perm (Fin 6), ∀ i e (he:Crosses G S e),
      (⟨e,crosses_left_touch G S e he⟩:CapEdge G S)∈M i ↔
      (⟨e,crosses_right_touch G S e he⟩:CapEdge G (Finset.univ\S))∈N (π i) := by
  have hc' : (cutEdges G (Finset.univ\S)).card=3 := by rwa [cutEdges_complement]
  obtain ⟨hMr,hMc⟩ := capCover_port_signature G S hc M hM
  obtain ⟨hNr,hNc⟩ := capCover_port_signature G (Finset.univ\S) hc' N hN
  rw [cutEdges_complement] at hNr hNc
  obtain ⟨π,hπ⟩ := portMatchingSignatures_align (cutEdges G S)
    (fun i=>capExtendMatching G S (M i))
    (fun i=>capExtendMatching G (Finset.univ\S) (N i)) hMr hNr hMc hNc
  refine ⟨π,fun i e he=>?_⟩
  let l : CapEdge G S := ⟨e,crosses_left_touch G S e he⟩
  let r : CapEdge G (Finset.univ\S) := ⟨e,crosses_right_touch G S e he⟩
  exact (capExtendMatching_mem G S (M i) l).symm.trans
    ((hπ i e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)).trans
      (capExtendMatching_mem G _ (N (π i)) r))

end NextRiemannChallenge.CampaignXXVIIIPhaseTwo
