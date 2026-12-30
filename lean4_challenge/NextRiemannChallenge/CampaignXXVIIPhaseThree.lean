module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXVIIPhaseTwo
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators

/-- A reachability path contains a finite set of edge indices with the exact
endpoint flow. If a specified edge belongs to it, its prefix can also be
chosen within that set, avoiding the specified edge itself. Parallel edges
remain distinct indices, and no length bound is assumed. -/
theorem latin_path_subset_marked_prefix {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (f g : ι → α) (d : ι) {x y : α}
    (h : Relation.ReflTransGen (latinDirectedEdge f g) x y) :
    ∃ S : Finset ι, (∀ z, latinSubsetFlow f g S z =
      latinIndicator x z-latinIndicator y z) ∧
      (d∈S → ∃ P : Finset ι, P ⊆ S ∧ d∉P ∧
        ∀ z, latinSubsetFlow f g P z = latinIndicator x z-latinIndicator (f d) z) := by
  classical
  have H : ∃ R : Finset α, x∈R ∧ y∈R ∧
      ∀ v∈R, ∃ S : Finset ι,
        (∀ i∈S, f i∈R ∧ g i∈R) ∧
        (∀ z, latinSubsetFlow f g S z = latinIndicator x z-latinIndicator v z) ∧
        (d∈S → ∃ P : Finset ι, P ⊆ S ∧ d∉P ∧
          ∀ z, latinSubsetFlow f g P z =
            latinIndicator x z-latinIndicator (f d) z) := by
    induction h with
    | refl =>
      refine ⟨{x},by simp,by simp,?_⟩
      intro v hv
      have hvx : v=x := Finset.mem_singleton.mp hv
      subst v
      exact ⟨∅,by simp,by simp [latinSubsetFlow],by simp⟩
    | @tail v w _ hw ih =>
      obtain ⟨R,hxR,hvR,hR⟩ := ih
      obtain ⟨i,hi,hj⟩ := hw
      by_cases hwR : w∈R
      · exact ⟨R,hxR,hwR,hR⟩
      · refine ⟨insert w R,Finset.mem_insert_of_mem hxR,Finset.mem_insert_self _ _,?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · obtain ⟨S,hS,hflow,hprefix⟩ := hR v hvR
          have hnot : i∉S := by
            intro hm
            exact hwR (hj ▸ (hS i hm).2)
          refine ⟨insert i S,?_,?_,?_⟩
          · intro j hj'
            rcases Finset.mem_insert.mp hj' with rfl | hj'
            · rw [hi,hj]
              exact ⟨Finset.mem_insert_of_mem hvR,Finset.mem_insert_self _ _⟩
            · exact ⟨Finset.mem_insert_of_mem (hS j hj').1,
                Finset.mem_insert_of_mem (hS j hj').2⟩
          · intro z
            rw [latinSubsetFlow,Finset.sum_insert hnot,hi,hj,← latinSubsetFlow,hflow]
            ring
          · intro hd
            rcases Finset.mem_insert.mp hd with hdi | hd
            · subst d
              exact ⟨S,Finset.subset_insert _ _,hnot,fun z => by rw [hi,hflow]⟩
            · obtain ⟨P,hPS,hdP,hP⟩ := hprefix hd
              exact ⟨P,hPS.trans (Finset.subset_insert _ _),hdP,hP⟩
        · obtain ⟨S,hS,hflow,hprefix⟩ := hR u hu
          exact ⟨S,fun i hi' => ⟨Finset.mem_insert_of_mem (hS i hi').1,
            Finset.mem_insert_of_mem (hS i hi').2⟩,hflow,hprefix⟩
  obtain ⟨R,_,hyR,hR⟩ := H
  obtain ⟨S,_,hS,hP⟩ := hR y hyR
  exact ⟨S,hS,hP⟩

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators

def LatinProper {n : ℕ} (p : PackState n n) : Prop :=
  ∀ r z, latinRowCount p r z=1

def LatinPairProfile {n : ℕ} (p : PackState n n) (r s a b : Fin n) : Prop :=
  r≠s ∧ a≠b ∧
  (∀ z, latinRowCount p r z=if z=a then 0 else if z=b then 2 else 1) ∧
  (∀ z, latinRowCount p s z=if z=b then 0 else if z=a then 2 else 1) ∧
  (∀ t, t≠r → t≠s → ∀ z, latinRowCount p t z=1)

def LatinPairSigned {n : ℕ} (p : PackState n n) (r s a b : Fin n) : Prop :=
  r≠s ∧
  (∀ z, (latinRowCount p r z : ℤ)=1-latinIndicator a z+latinIndicator b z) ∧
  (∀ z, (latinRowCount p s z : ℤ)=1+latinIndicator a z-latinIndicator b z) ∧
  (∀ t, t≠r → t≠s → ∀ z, latinRowCount p t z=1)

theorem latinPair_signed {n : ℕ} {p : PackState n n} {r s a b : Fin n}
    (h : LatinPairProfile p r s a b) : LatinPairSigned p r s a b := by
  obtain ⟨hrs,hab,hr,hs,ho⟩ := h
  refine ⟨hrs,?_,?_,ho⟩
  · intro z
    rw [hr]
    by_cases ha : z=a
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *
    by_cases hb : z=b
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *
    · simp [latinIndicator,ha,hb,Ne.symm ha,Ne.symm hb] at *
  · intro z
    rw [hs]
    by_cases ha : z=a
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *
    by_cases hb : z=b
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *
    · simp [latinIndicator,ha,hb,Ne.symm ha,Ne.symm hb] at *

theorem latinProper_signed {n : ℕ} {p : PackState n n} {r s a : Fin n}
    (h : LatinProper p) (hrs : r≠s) : LatinPairSigned p r s a a := by
  refine ⟨hrs,?_,?_,fun t _ _ z => h t z⟩ <;> intro z <;> rw [h] <;> ring

theorem latinPairSigned_profile {n : ℕ} {p : PackState n n} {r s a b : Fin n}
    (h : LatinPairSigned p r s a b) (hab : a≠b) : LatinPairProfile p r s a b := by
  obtain ⟨hrs,hr,hs,ho⟩ := h
  refine ⟨hrs,hab,?_,?_,ho⟩
  · intro z
    have hz := hr z
    by_cases ha : z=a
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *; omega
    by_cases hb : z=b
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *; omega
    · simp [latinIndicator,ha,hb,Ne.symm ha,Ne.symm hb] at *; omega
  · intro z
    have hz := hs z
    by_cases ha : z=a
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *; omega
    by_cases hb : z=b
    · subst z
      simp [latinIndicator,hab,Ne.symm hab] at *; omega
    · simp [latinIndicator,ha,hb,Ne.symm ha,Ne.symm hb] at *; omega

theorem latinPairSigned_proper {n : ℕ} {p : PackState n n} {r s a : Fin n}
    (h : LatinPairSigned p r s a a) : LatinProper p := by
  obtain ⟨hrs,hr,hs,ho⟩ := h
  intro t z
  by_cases ht : t=r
  · subst t; have hz := hr z; omega
  by_cases ht' : t=s
  · subst t; have hz := hs z; omega
  · exact ho t ht ht' z

theorem latinPairSigned_defect {n : ℕ} {p : PackState n n} {r s a b : Fin n}
    (h : LatinPairSigned p r s a b) : packDefect p ≤ 2 := by
  classical
  by_cases hab : a=b
  · subst b
    have hp := latinPairSigned_proper h
    simp [latinDefect_as_missing, LatinProper] at hp ⊢
    simp [hp]
  · obtain ⟨hrs,hab,hr,hs,ho⟩ := latinPairSigned_profile h hab
    rw [latinDefect_as_missing]
    have hcounts (t : Fin n) :
        (∑ z : Fin n, if latinRowCount p t z=0 then 1 else 0)
        = (if t=r then 1 else if t=s then 1 else 0) := by
      by_cases htr : t=r
      · subst t
        have h' (z : Fin n) : (if latinRowCount p r z=0 then (1:ℕ) else 0) =
            (if z=a then 1 else 0) := by
          rw [hr]
          by_cases hz : z=a <;> by_cases hd : z=b <;> simp [hz,hd]
        simp_rw [h']; simp
      by_cases hts : t=s
      · subst t
        have h' (z : Fin n) : (if latinRowCount p s z=0 then (1:ℕ) else 0) =
            (if z=b then 1 else 0) := by
          rw [hs]
          by_cases hz : z=a <;> by_cases hd : z=b <;> simp [hz,hd]
        simp_rw [h']; simp [htr]
      · simp [ho t htr hts,htr,hts]
    simp_rw [hcounts]
    have he (t : Fin n) : (if t=r then (1:ℕ) else if t=s then 1 else 0) =
        (if t=r then 1 else 0)+(if t=s then 1 else 0) := by
      by_cases htr : t=r
      · subst t; simp [hrs]
      · simp [htr]
    simp_rw [he,Finset.sum_add_distrib]
    simp

theorem latinSwap_normalized {n : ℕ} (p : PackState n n)
    (hn : ∀ r j,(p (r,j)).2=j) (s t : Fin n) (S : Finset (Fin n)) :
    ∀ r j,(latinSwapDirections p s t S (r,j)).2=j := by
  intro r j
  change (p (if j∈S then Equiv.swap s t r else r,j)).2=j
  exact hn _ _

theorem latinSwap_other_row {n : ℕ} (p : PackState n n) (s t r j : Fin n)
    (S : Finset (Fin n)) (hs:r≠s) (ht:r≠t) :
    latinSwapDirections p s t S (r,j)=p (r,j) := by
  simp [latinSwapDirections,latinDirectionSwaps,Equiv.swap_apply_of_ne_of_ne hs ht]

theorem latinSwap_not_direction {n : ℕ} (p : PackState n n) (s t r j : Fin n)
    (S : Finset (Fin n)) (hj:j∉S) :
    latinSwapDirections p s t S (r,j)=p (r,j) := by
  simp [latinSwapDirections,latinDirectionSwaps,hj]

theorem latinSwap_at_left {n : ℕ} (p : PackState n n) (s t j : Fin n)
    (S : Finset (Fin n)) (hj:j∈S) :
    latinSwapDirections p s t S (s,j)=p (t,j) := by
  simp [latinSwapDirections,latinDirectionSwaps,hj]

theorem latinSwap_at_right {n : ℕ} (p : PackState n n) (s t j : Fin n)
    (S : Finset (Fin n)) (hj:j∈S) :
    latinSwapDirections p s t S (t,j)=p (s,j) := by
  simp [latinSwapDirections,latinDirectionSwaps,hj]

theorem latinPair_signed_swap {n : ℕ} {p : PackState n n} {r s a b c j : Fin n}
    (h : LatinPairSigned p r s a b)
    (hrj : (p (r,j)).1=b) (hsj : (p (s,j)).1=c) :
    LatinPairSigned (latinSwapDirections p r s {j}) r s a c := by
  obtain ⟨hrs,hr,hs,ho⟩ := h
  refine ⟨hrs,?_,?_,?_⟩
  · intro z
    have hz := latinSwapDirections_count_A p r s {j} z
    rw [latinSubsetFlow,Finset.sum_singleton,hrj,hsj,hr] at hz
    linarith
  · intro z
    have hz := latinSwapDirections_count_B p r s {j} z
    rw [latinSubsetFlow,Finset.sum_singleton,hrj,hsj,hs] at hz
    linarith
  · intro t htr hts z
    rw [latinSwapDirections_count_other p r s t {j} z htr hts,ho t htr hts]

theorem latinPair_signed_transfer {n : ℕ} {p : PackState n n} {r s t a b : Fin n}
    (h : LatinPairSigned p r s a b) (htr:t≠r) (hts:t≠s) (S : Finset (Fin n))
    (hS : ∀ z, latinSubsetFlow (fun j : Fin n => (p (s,j)).1)
      (fun j : Fin n => (p (t,j)).1) S z=latinIndicator a z-latinIndicator b z) :
    LatinPairSigned (latinSwapDirections p s t S) r t a b := by
  obtain ⟨hrs,hr,hs,ho⟩ := h
  refine ⟨htr.symm,?_,?_,?_⟩
  · intro z
    rw [latinSwapDirections_count_other p s t r S z hrs htr.symm,hr]
  · intro z
    have he := latinSwapDirections_count_B p s t S z
    rw [hS,ho t htr hts] at he
    omega
  · intro u hur hut z
    by_cases hus:u=s
    · subst u
      have he := latinSwapDirections_count_A p s t S z
      rw [hS,hs] at he
      omega
    · rw [latinSwapDirections_count_other p s t u S z hus hut,ho u hur hus]

theorem latinPair_signed_swap_step (K : Type*) [Field K] {n : ℕ}
    {p : PackState n n} {r s a b c j : Fin n} (hn : ∀ r j,(p (r,j)).2=j)
    (h : LatinPairSigned p r s a b) (hrj:(p (r,j)).1=b) (hsj:(p (s,j)).1=c) :
    defectStep (latinBases K n) 2 p (latinSwapDirections p r s {j}) :=
  ⟨latinSwapDirections_step K p hn r s {j},latinPairSigned_defect h,
    latinPairSigned_defect (latinPair_signed_swap h hrj hsj)⟩

theorem latinPair_signed_transfer_step (K : Type*) [Field K] {n : ℕ}
    {p : PackState n n} {r s t a b : Fin n} (hn : ∀ r j,(p (r,j)).2=j)
    (h : LatinPairSigned p r s a b) (htr:t≠r) (hts:t≠s) (S : Finset (Fin n))
    (hS : ∀ z, latinSubsetFlow (fun j : Fin n => (p (s,j)).1)
      (fun j : Fin n => (p (t,j)).1) S z=latinIndicator a z-latinIndicator b z) :
    defectStep (latinBases K n) 2 p (latinSwapDirections p s t S) :=
  ⟨latinSwapDirections_step K p hn s t S,latinPairSigned_defect h,
    latinPairSigned_defect (latinPair_signed_transfer h htr hts S hS)⟩

theorem latinPair_transfer_reachable {n : ℕ}
    {p : PackState n n} {r s t a b : Fin n}
    (h : LatinPairSigned p r s a b) (hab:a≠b) (htr:t≠r) (hts:t≠s) :
    Relation.ReflTransGen (latinDirectedEdge (fun j : Fin n => (p (s,j)).1)
      (fun j : Fin n => (p (t,j)).1)) a b := by
  obtain ⟨hrs,hr,hs,ho⟩ := h
  let f := fun j : Fin n => (p (s,j)).1
  let g := fun j : Fin n => (p (t,j)).1
  have ha : latinFiberCount g a < latinFiberCount f a := by
    change latinRowCount p t a < latinRowCount p s a
    have he := hs a
    simp [latinIndicator,Ne.symm hab] at he
    rw [ho t htr hts]
    omega
  obtain ⟨y,hy,hlt⟩ := latin_reaches_negative_divergence f g a ha
  have he : y=b := by
    by_contra hne
    change latinRowCount p s y < latinRowCount p t y at hlt
    rw [ho t htr hts] at hlt
    have hz := hs y
    by_cases hea : y=a
    · rw [hea] at hz hlt
      simp [latinIndicator,Ne.symm hab] at hz
      omega
    · simp [latinIndicator,Ne.symm hea,Ne.symm hne] at hz
      omega
  subst y
  exact hy

theorem latinProtected_ne {α : Type*} {F : Finset α} {i r : α}
    (hi:i∈F) (hr:r∉F) : i≠r := fun h => hr (h ▸ hi)

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators

inductive LatinCountedPath {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop where
  | refl (p : α) : LatinCountedPath R 0 p p
  | tail {k : ℕ} {p q r : α} :
    LatinCountedPath R k p q → R q r → LatinCountedPath R (k+1) p r

theorem latinCountedPath_single {α : Type*} {R : α → α → Prop} {p q : α}
    (h : R p q) : LatinCountedPath R 1 p q := .tail (.refl p) h

theorem latinCountedPath_trans {α : Type*} {R : α → α → Prop} {m n : ℕ} {p q r : α}
    (h1 : LatinCountedPath R m p q) (h2 : LatinCountedPath R n q r) :
    LatinCountedPath R (m+n) p r := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih =>
    rw [← Nat.add_assoc]
    exact .tail (ih h1) h

theorem latinCountedPath_mono {α : Type*} {R S : α → α → Prop} {k : ℕ} {p q : α}
    (h : LatinCountedPath R k p q) (hsub : ∀ a b,R a b → S a b) :
    LatinCountedPath S k p q := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .tail ih (hsub _ _ h)

theorem latinCountedPath_forget {α : Type*} {R : α → α → Prop} {k : ℕ} {p q : α}
    (h : LatinCountedPath R k p q) : Relation.ReflTransGen R p q := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h

theorem latinCountedPath_reverse {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b,R a b → R b a) {k : ℕ} {p q : α}
    (h : LatinCountedPath R k p q) : LatinCountedPath R k q p := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih =>
    simpa [Nat.add_comm] using latinCountedPath_trans (latinCountedPath_single (hsym _ _ h)) ih

def latinProtectedStep (K : Type*) [Field K] {n : ℕ} (F : Finset (Fin n))
    (p q : PackState n n) : Prop :=
  defectStep (latinBases K n) 2 p q ∧
    ∀ i∈F,∀ k,q (i,k)=p (i,k)

theorem latinSwap_protected_step (K : Type*) [Field K] {n : ℕ}
    {p : PackState n n} {r s : Fin n} {S : Finset (Fin n)} {F : Finset (Fin n)}
    (h : defectStep (latinBases K n) 2 p (latinSwapDirections p r s S))
    (hrF:r∉F) (hsF:s∉F) :
    latinProtectedStep K F p (latinSwapDirections p r s S) :=
  ⟨h,fun i hi k => latinSwap_other_row p r s i k S (latinProtected_ne hi hrF)
    (latinProtected_ne hi hsF)⟩

theorem latinPair_replace_counted (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hn : ∀ r j,(p (r,j)).2=j)
    {r s a b j c t : Fin n} (h : LatinPairProfile p r s a b)
    (hcell : (p (r,j)).1=b) (_hc : c≠b) (htr : t≠r)
    (htcell : (p (t,j)).1=c) (F : Finset (Fin n))
    (hrF : r∉F) (hsF : s∉F) (htF : t∉F) :
    ∃ q : PackState n n,
      (∀ i k,(q (i,k)).2=k) ∧
      (∃ k ≤ 4, LatinCountedPath (latinProtectedStep K F) k p q) ∧
      (∀ i∈F,∀ k,q (i,k)=p (i,k)) ∧
      (q (r,j)).1=c ∧ (∀ k≠j,q (r,k)=p (r,k)) ∧
      (if c=a then LatinProper q else ∃ s',s'∉F ∧ LatinPairProfile q r s' a c) := by
  classical
  have hsign := latinPair_signed h
  have hrs := h.1
  have hab := h.2.1
  have finish (q : PackState n n) (s' : Fin n) (hs' : s'∉F)
      (hp : LatinPairSigned q r s' a c) :
      (if c=a then LatinProper q else ∃ t',t'∉F ∧ LatinPairProfile q r t' a c) := by
    by_cases hca : c=a
    · rw [hca] at hp ⊢
      simpa using latinPairSigned_proper hp
    · simp [hca]
      exact ⟨s',hs',latinPairSigned_profile hp (Ne.symm hca)⟩
  by_cases hts : t=s
  · subst t
    let q := latinSwapDirections p r s {j}
    have hq := latinPair_signed_swap hsign hcell htcell
    refine ⟨q,latinSwap_normalized p hn r s {j},
      ⟨1,by decide,latinCountedPath_single (latinSwap_protected_step K (latinPair_signed_swap_step K hn hsign hcell htcell) hrF hsF)⟩,?_,?_,?_,
      finish q s hsF hq⟩
    · intro i hi k
      exact latinSwap_other_row p r s i k {j} (latinProtected_ne hi hrF)
        (latinProtected_ne hi hsF)
    · rw [show q (r,j)=p (s,j) from latinSwap_at_left p r s j {j} (by simp),htcell]
    · intro k hk
      exact latinSwap_not_direction p r s r k {j} (by simpa using hk)
  · let f := fun k : Fin n => (p (s,k)).1
    let g := fun k : Fin n => (p (t,k)).1
    have hp := latinPair_transfer_reachable hsign hab htr hts
    obtain ⟨S,hS,hprefix⟩ := latin_path_subset_marked_prefix f g j hp
    let p1 := latinSwapDirections p s t S
    have hn1 := latinSwap_normalized p hn s t S
    have h1 := latinPair_signed_transfer hsign htr hts S hS
    have hp1 : LatinCountedPath (latinProtectedStep K F) 1 p p1 :=
      latinCountedPath_single (latinSwap_protected_step K (latinPair_signed_transfer_step K hn hsign htr hts S hS) hsF htF)
    have p1r (k : Fin n) : p1 (r,k)=p (r,k) :=
      latinSwap_other_row p s t r k S hrs htr.symm
    have p1F (i : Fin n) (hi:i∈F) (k:Fin n) : p1 (i,k)=p (i,k) :=
      latinSwap_other_row p s t i k S (latinProtected_ne hi hsF)
        (latinProtected_ne hi htF)
    have hcell1 : (p1 (r,j)).1=b := by rw [p1r,hcell]
    by_cases hjS : j∈S
    · let w := f j
      have ht1 : (p1 (t,j)).1=w := by
        change (latinSwapDirections p s t S (t,j)).1=_
        rw [latinSwap_at_right p s t j S hjS]
      have hs1 : (p1 (s,j)).1=c := by
        change (latinSwapDirections p s t S (s,j)).1=_
        rw [latinSwap_at_left p s t j S hjS,htcell]
      let p2 := latinSwapDirections p1 r t {j}
      have hn2 := latinSwap_normalized p1 hn1 r t {j}
      have h2 := latinPair_signed_swap h1 hcell1 ht1
      have hp2 : LatinCountedPath (latinProtectedStep K F) 1 p1 p2 :=
        latinCountedPath_single (latinSwap_protected_step K (latinPair_signed_swap_step K hn1 h1 hcell1 ht1) hrF htF)
      have p2r (k:Fin n) (hk:k≠j) : p2 (r,k)=p (r,k) :=
        (latinSwap_not_direction p1 r t r k {j} (by simpa using hk)).trans (p1r k)
      have p2F (i : Fin n) (hi:i∈F) (k:Fin n) : p2 (i,k)=p (i,k) :=
        (latinSwap_other_row p1 r t i k {j} (latinProtected_ne hi hrF)
          (latinProtected_ne hi htF)).trans (p1F i hi k)
      have hcell2 : (p2 (r,j)).1=w := by
        change (latinSwapDirections p1 r t {j} (r,j)).1=_
        rw [latinSwap_at_left p1 r t j {j} (by simp),ht1]
      have hs2 : (p2 (s,j)).1=c := by
        change (latinSwapDirections p1 r t {j} (s,j)).1=_
        rw [latinSwap_other_row p1 r t s j {j} hrs.symm (Ne.symm hts),hs1]
      obtain ⟨P,hPS,hjP,hflow⟩ := hprefix hjS
      have hflow2 (z : Fin n) : latinSubsetFlow
          (fun k : Fin n => (p2 (t,k)).1) (fun k : Fin n => (p2 (s,k)).1) P z =
            latinIndicator a z-latinIndicator w z := by
        rw [← hflow]
        unfold latinSubsetFlow
        apply Finset.sum_congr rfl
        intro k hk
        have hkS := hPS hk
        have hkj : k≠j := by intro he; subst k; exact hjP hk
        have ht2k : p2 (t,k)=p (s,k) :=
          (latinSwap_not_direction p1 r t t k {j} (by simpa using hkj)).trans
          (latinSwap_at_right p s t k S hkS)
        have hs2k : p2 (s,k)=p (t,k) :=
          (latinSwap_not_direction p1 r t s k {j} (by simpa using hkj)).trans
          (latinSwap_at_left p s t k S hkS)
        dsimp [f,g]
        rw [ht2k,hs2k]
      let p3 := latinSwapDirections p2 t s P
      have hn3 := latinSwap_normalized p2 hn2 t s P
      have h3 := latinPair_signed_transfer h2 hrs.symm (Ne.symm hts) P hflow2
      have hp3 : LatinCountedPath (latinProtectedStep K F) 1 p2 p3 :=
        latinCountedPath_single (latinSwap_protected_step K (latinPair_signed_transfer_step K hn2 h2 hrs.symm (Ne.symm hts) P hflow2) htF hsF)
      have hcell3 : (p3 (r,j)).1=w := by
        change (latinSwapDirections p2 t s P (r,j)).1=_
        rw [latinSwap_other_row p2 t s r j P htr.symm hrs,hcell2]
      have hs3 : (p3 (s,j)).1=c := by
        change (latinSwapDirections p2 t s P (s,j)).1=_
        rw [latinSwap_not_direction p2 t s s j P hjP,hs2]
      have p3F (i : Fin n) (hi:i∈F) (k:Fin n) : p3 (i,k)=p (i,k) :=
        (latinSwap_other_row p2 t s i k P (latinProtected_ne hi htF)
          (latinProtected_ne hi hsF)).trans (p2F i hi k)
      have p3r (k:Fin n) (hk:k≠j) : p3 (r,k)=p (r,k) :=
        (latinSwap_other_row p2 t s r k P htr.symm hrs).trans (p2r k hk)
      let q := latinSwapDirections p3 r s {j}
      have hq := latinPair_signed_swap h3 hcell3 hs3
      have hp4 : LatinCountedPath (latinProtectedStep K F) 1 p3 q :=
        latinCountedPath_single (latinSwap_protected_step K (latinPair_signed_swap_step K hn3 h3 hcell3 hs3) hrF hsF)
      refine ⟨q,latinSwap_normalized p3 hn3 r s {j},⟨4,le_rfl,latinCountedPath_trans hp1 (latinCountedPath_trans hp2 (latinCountedPath_trans hp3 hp4))⟩,
        ?_,?_,?_,finish q s hsF hq⟩
      · intro i hi k
        exact (latinSwap_other_row p3 r s i k {j} (latinProtected_ne hi hrF)
          (latinProtected_ne hi hsF)).trans (p3F i hi k)
      · change (latinSwapDirections p3 r s {j} (r,j)).1=_
        rw [latinSwap_at_left p3 r s j {j} (by simp),hs3]
      · intro k hk
        exact (latinSwap_not_direction p3 r s r k {j} (by simpa using hk)).trans (p3r k hk)
    · have ht1 : (p1 (t,j)).1=c := by
        change (latinSwapDirections p s t S (t,j)).1=_
        rw [latinSwap_not_direction p s t t j S hjS,htcell]
      let q := latinSwapDirections p1 r t {j}
      have hq := latinPair_signed_swap h1 hcell1 ht1
      refine ⟨q,latinSwap_normalized p1 hn1 r t {j},
        ⟨2,by decide,latinCountedPath_trans hp1 (latinCountedPath_single (latinSwap_protected_step K (latinPair_signed_swap_step K hn1 h1 hcell1 ht1) hrF htF))⟩,?_,?_,?_,
        finish q t htF hq⟩
      · intro i hi k
        exact (latinSwap_other_row p1 r t i k {j} (latinProtected_ne hi hrF)
          (latinProtected_ne hi htF)).trans (p1F i hi k)
      · change (latinSwapDirections p1 r t {j} (r,j)).1=_
        rw [latinSwap_at_left p1 r t j {j} (by simp),ht1]
      · intro k hk
        exact (latinSwap_not_direction p1 r t r k {j} (by simpa using hk)).trans (p1r k)

theorem latinPair_replace_protected (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hn : ∀ r j,(p (r,j)).2=j)
    {r s a b j c t : Fin n} (h : LatinPairProfile p r s a b)
    (hcell : (p (r,j)).1=b) (_hc : c≠b) (htr : t≠r)
    (htcell : (p (t,j)).1=c) (F : Finset (Fin n))
    (hrF : r∉F) (hsF : s∉F) (htF : t∉F) :
    ∃ q : PackState n n,
      (∀ i k,(q (i,k)).2=k) ∧
      Relation.ReflTransGen (latinProtectedStep K F) p q ∧
      (∀ i∈F,∀ k,q (i,k)=p (i,k)) ∧
      (q (r,j)).1=c ∧ (∀ k≠j,q (r,k)=p (r,k)) ∧
      (if c=a then LatinProper q else ∃ s',s'∉F ∧ LatinPairProfile q r s' a c) := by
  obtain ⟨q,hnq,⟨k,hk,hp⟩,hF,hcell',hrest,hproper⟩ :=
    latinPair_replace_counted K p hn h hcell _hc htr htcell F hrF hsF htF
  exact ⟨q,hnq,latinCountedPath_forget hp,hF,hcell',hrest,hproper⟩

theorem latinPair_replace (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hn : ∀ r j,(p (r,j)).2=j)
    {r s a b j c t : Fin n} (h : LatinPairProfile p r s a b)
    (hcell : (p (r,j)).1=b) (_hc : c≠b) (htr : t≠r)
    (htcell : (p (t,j)).1=c) (F : Finset (Fin n))
    (hrF : r∉F) (hsF : s∉F) (htF : t∉F) :
    ∃ q : PackState n n,
      (∀ i k,(q (i,k)).2=k) ∧
      Relation.ReflTransGen (defectStep (latinBases K n) 2) p q ∧
      (∀ i∈F,∀ k,q (i,k)=p (i,k)) ∧
      (q (r,j)).1=c ∧ (∀ k≠j,q (r,k)=p (r,k)) ∧
      (if c=a then LatinProper q else ∃ s',s'∉F ∧ LatinPairProfile q r s' a c) := by
  obtain ⟨q,hnq,hq,hF,hcell',hrest,hproper⟩ :=
    latinPair_replace_protected K p hn h hcell _hc htr htcell F hrF hsF htF
  refine ⟨q,hnq,?_,hF,hcell',hrest,hproper⟩
  exact Relation.ReflTransGen.mono (r := latinProtectedStep K F)
    (p := defectStep (latinBases K n) 2) (fun _ _ h => h.1) p q hq

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators
universe u
def LatinRowsProper {n : ℕ} (p : PackState n n) : Prop :=
  ∀ r z, latinRowCount p r z=1

def LatinPrefixEq {n : ℕ} (p q : PackState n n) (F : Finset (Fin n)) : Prop :=
  ∀ t∈F, ∀ j, p (t,j)=q (t,j)

def LatinRowAdmissible {n : ℕ} (p : PackState n n) (F : Finset (Fin n)) (r : Fin n) : Prop :=
  LatinRowsProper p ∨ ∃ s a b : Fin n, s∉F ∧ LatinPairProfile p r s a b

def LatinRowMismatchSet {n : ℕ} (p q : PackState n n) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (p (r,j)).1≠(q (r,j)).1)

def LatinRowMismatch {n : ℕ} (p q : PackState n n) (r : Fin n) : ℕ :=
  (LatinRowMismatchSet p q r).card

/-- Exact native local transport interface. A single designated duplicate
cell of the current row is corrected, all other cells of that row and every
protected row agree at the endpoint. The remaining paired defect stays
outside the protected set, or the two defects cancel. -/
def LatinPairTransport (K : Type u) [Field K] (n : ℕ) : Prop :=
  ∀ (p : PackState n n) (F : Finset (Fin n)) (r s a b j c t : Fin n),
    (∀ i k, (p (i,k)).2=k) → LatinPairProfile p r s a b →
    (p (r,j)).1=b → c≠b → t≠r → (p (t,j)).1=c →
    r∉F → s∉F → t∉F →
    ∃ q : PackState n n,
      (∀ i k,(q (i,k)).2=k) ∧
      Relation.ReflTransGen (defectStep (latinBases K n) 2) p q ∧
      (∀ i∈F,∀ k,q (i,k)=p (i,k)) ∧
      (q (r,j)).1=c ∧ (∀ k≠j,q (r,k)=p (r,k)) ∧
      (if c=a then LatinRowsProper q else ∃ s',s'∉F ∧ LatinPairProfile q r s' a c)

theorem latinRowsProper_iff_rainbow {n : ℕ} (p : PackState n n) :
    LatinRowsProper p ↔ packRainbow p := by
  constructor
  · intro h
    apply (packDefect_zero_iff p).mp
    have hp : ∀ r z, latinRowCount p r z=1 := h
    simp [latinDefect_as_missing,hp]
  · intro h r z
    obtain ⟨j,hj⟩ := (h r).2 z
    have he : (Finset.univ.filter (fun i : Fin n => (p (r,i)).1=z)) = {j} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hi
        exact (h r).1 (hi.trans hj.symm)
      · intro hi
        subst i
        exact hj
    unfold latinRowCount latinFiberCount
    rw [he]
    simp

theorem latinPairProfile_defect_count {n : ℕ} {p : PackState n n} {r s a b : Fin n}
    (h : LatinPairProfile p r s a b) : packDefect p=2 := by
  classical
  obtain ⟨hrs,hab,hr,hs,ho⟩ := h
  rw [latinDefect_as_missing]
  have hcounts (t : Fin n) : (∑ z : Fin n, if latinRowCount p t z=0 then 1 else 0)
      = (if t=r then 1 else if t=s then 1 else 0) := by
    by_cases htr : t=r
    · subst t
      have h (z : Fin n) :
          (if latinRowCount p r z=0 then (1:ℕ) else 0) =
            (if z=a then 1 else 0) := by
        rw [hr]
        by_cases hz : z=a <;> by_cases hb : z=b <;> simp [hz,hb]
      simp_rw [h]
      simp
    by_cases hts : t=s
    · subst t
      have h (z : Fin n) :
          (if latinRowCount p s z=0 then (1:ℕ) else 0) =
            (if z=b then 1 else 0) := by
        rw [hs]
        by_cases hz : z=a <;> by_cases hb : z=b <;> simp [hz,hb]
      simp_rw [h]
      simp [htr]
    · simp [ho t htr hts,htr,hts]
  simp_rw [hcounts]
  have he (t : Fin n) : (if t=r then (1:ℕ) else if t=s then 1 else 0) =
      (if t=r then 1 else 0)+(if t=s then 1 else 0) := by
    by_cases htr : t=r
    · subst t; simp [hrs]
    · simp [htr]
  simp_rw [he,Finset.sum_add_distrib]
  simp

theorem latinColumn_bijective {n : ℕ} (p : PackState n n)
    (hn : ∀ i j,(p (i,j)).2=j) (j : Fin n) :
    Function.Bijective (fun i : Fin n => (p (i,j)).1) :=
  Finite.injective_iff_bijective.mp (by
    intro i t h
    exact congrArg Prod.fst (p.injective (Prod.ext h ((hn i j).trans (hn t j).symm))))

/-- The holder of a desired target cell cannot occupy any previously fixed row. -/
theorem latinTarget_holder_outside {n : ℕ} (p q : PackState n n)
    (hp : ∀ i j,(p (i,j)).2=j) (hq : ∀ i j,(q (i,j)).2=j)
    (F : Finset (Fin n)) (hprefix : LatinPrefixEq p q F)
    (r j : Fin n) (hrF : r∉F) (hm : (p (r,j)).1≠(q (r,j)).1) :
    ∃ t : Fin n,t≠r ∧ t∉F ∧ (p (t,j)).1=(q (r,j)).1 := by
  obtain ⟨t,ht⟩ := (latinColumn_bijective p hp j).2 (q (r,j)).1
  refine ⟨t,?_ ,?_ ,ht⟩
  · intro he
    subst t
    exact hm ht
  · intro htF
    have he : (q (t,j)).1=(q (r,j)).1 := by
      rw [← hprefix t htF j]
      exact ht
    have htr := (latinColumn_bijective q hq j).1 he
    exact hrF (htr ▸ htF)

theorem latinRowMismatch_zero {n : ℕ} (p q : PackState n n) (r : Fin n)
    (h : LatinRowMismatch p q r=0) : ∀ j, (p (r,j)).1=(q (r,j)).1 := by
  intro j
  by_contra hn
  have hj : j∈LatinRowMismatchSet p q r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  have hpos := Finset.card_pos.mpr ⟨j,hj⟩
  change (LatinRowMismatchSet p q r).card=0 at h
  omega

theorem latinRowMismatch_pos {n : ℕ} {p q : PackState n n} (r j : Fin n)
    (h : (p (r,j)).1≠(q (r,j)).1) : 0<LatinRowMismatch p q r :=
  Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem latinRowMismatch_decreases {n : ℕ} (p q w : PackState n n) (r j : Fin n)
    (hbad : (p (r,j)).1≠(q (r,j)).1)
    (hgood : (w (r,j)).1=(q (r,j)).1)
    (hsame : ∀ i≠j,w (r,i)=p (r,i)) :
    LatinRowMismatch w q r<LatinRowMismatch p q r := by
  have he : LatinRowMismatchSet w q r=(LatinRowMismatchSet p q r).erase j := by
    ext i
    by_cases hi : i=j
    · subst i
      simp [LatinRowMismatchSet,hgood]
    · simp [LatinRowMismatchSet,hi,hsame i hi]
  have hmem : j∈LatinRowMismatchSet p q r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩
  unfold LatinRowMismatch
  rw [he]
  exact Finset.card_erase_lt_of_mem hmem

/-- Among two occurrences of the duplicate symbol in the defective row, at
least one is mismatched with the target's genuine rainbow row. -/
theorem latinPair_duplicate_mismatch {n : ℕ} {p q : PackState n n} {r s a b : Fin n}
    (h : LatinPairProfile p r s a b) (hq : packRainbow q) :
    ∃ j : Fin n,(p (r,j)).1=b ∧ (p (r,j)).1≠(q (r,j)).1 := by
  obtain ⟨_,hab,hr,_,_⟩ := h
  let U : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (p (r,j)).1=b)
  have hcard : 1<U.card := by
    change 1<latinRowCount p r b
    rw [hr]
    simp [hab.symm]
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  by_cases he : (p (r,i)).1=(q (r,i)).1
  · refine ⟨j,hj',?_⟩
    intro hf
    have hsame : (q (r,i)).1=(q (r,j)).1 := he.symm.trans (hi'.trans (hj'.symm.trans hf))
    exact hij ((hq r).1 hsame)
  · exact ⟨i,hi',he⟩

/-- The opening move from a proper grid has exactly the two opposite count
defects and leaves all other rows proper. -/
theorem latinPair_open_from_proper {n : ℕ} {p : PackState n n} {r t j a b : Fin n}
    (hproper : LatinRowsProper p) (hrt : r≠t) (hab : a≠b)
    (ha : (p (r,j)).1=a) (hb : (p (t,j)).1=b) :
    LatinPairProfile (latinSwapDirections p r t {j}) r t a b := by
  refine ⟨hrt,hab,?_,?_,?_⟩
  · intro z
    have he := latinSwapDirections_count_A p r t {j} z
    rw [latinSubsetFlow,Finset.sum_singleton,ha,hb,hproper] at he
    by_cases hz : z=a <;> by_cases hz' : z=b <;> simp_all [latinIndicator] <;> omega
  · intro z
    have he := latinSwapDirections_count_B p r t {j} z
    rw [latinSubsetFlow,Finset.sum_singleton,ha,hb,hproper] at he
    by_cases hz : z=a <;> by_cases hz' : z=b <;> simp_all [latinIndicator] <;> omega
  · intro i hi ht z
    rw [latinSwapDirections_count_other p r t i {j} z hi ht]
    exact hproper i z

theorem latinPair_open_defectStep (K : Type u) [Field K] {n : ℕ}
    {p : PackState n n} {r t j a b : Fin n} (hn : ∀ i k,(p (i,k)).2=k)
    (hproper : LatinRowsProper p) (hrt : r≠t) (hab : a≠b)
    (ha : (p (r,j)).1=a) (hb : (p (t,j)).1=b) :
    defectStep (latinBases K n) 2 p (latinSwapDirections p r t {j}) := by
  refine ⟨latinSwapDirections_step K p hn r t {j},?_,?_⟩
  · rw [(packDefect_zero_iff p).mpr ((latinRowsProper_iff_rainbow p).mp hproper)]
    decide
  · exact (latinPairProfile_defect_count (latinPair_open_from_proper hproper hrt hab ha hb)).le

theorem latinRowAdvance (K : Type u) [Field K] {n : ℕ}
    (transport : LatinPairTransport K n)
    (p q : PackState n n) (F : Finset (Fin n)) (r : Fin n)
    (hn : ∀ i j,(p (i,j)).2=j) (hq : ∀ i j,(q (i,j)).2=j)
    (hrain : packRainbow q) (hrF : r∉F) (hprefix : LatinPrefixEq p q F)
    (hAd : LatinRowAdmissible p F r) (hmis : 0<LatinRowMismatch p q r) :
    ∃ w : PackState n n,
      (∀ i j,(w (i,j)).2=j) ∧ LatinPrefixEq w q F ∧ LatinRowAdmissible w F r ∧
      LatinRowMismatch w q r<LatinRowMismatch p q r ∧
      Relation.ReflTransGen (defectStep (latinBases K n) 2) p w := by
  rcases hAd with hp | ⟨s,a,b,hsF,hpair⟩
  · obtain ⟨j,hj⟩ := Finset.card_pos.mp hmis
    have hm := (Finset.mem_filter.mp hj).2
    obtain ⟨t,htr,htF,ht⟩ := latinTarget_holder_outside p q hn hq F hprefix r j hrF hm
    let w := latinSwapDirections p r t {j}
    have hpro : LatinPairProfile w r t (p (r,j)).1 (q (r,j)).1 :=
      latinPair_open_from_proper hp htr.symm hm rfl ht
    have hstep := latinPair_open_defectStep K hn hp htr.symm hm rfl ht
    have hsame : ∀ i≠j,w (r,i)=p (r,i) := by
      intro i hi
      simp [w,latinSwapDirections,latinDirectionSwaps,hi]
    have hnew : (w (r,j)).1=(q (r,j)).1 := by
      simp [w,latinSwapDirections,latinDirectionSwaps,ht]
    refine ⟨w,?_,?_,Or.inr ⟨t,_,_,htF,hpro⟩,
      latinRowMismatch_decreases p q w r j hm hnew hsame,
      Relation.ReflTransGen.single hstep⟩
    · intro i k
      exact hn _ k
    · intro i hi k
      have hir : i≠r := fun he => hrF (he ▸ hi)
      have hit : i≠t := fun he => htF (he ▸ hi)
      rw [show w (i,k)=p (i,k) by
        simp [w,latinSwapDirections,latinDirectionSwaps,Equiv.swap_apply_of_ne_of_ne hir hit]]
      exact hprefix i hi k
  · obtain ⟨j,hcell,hm⟩ := latinPair_duplicate_mismatch hpair hrain
    obtain ⟨t,htr,htF,ht⟩ := latinTarget_holder_outside p q hn hq F hprefix r j hrF hm
    let c := (q (r,j)).1
    have hc : c≠b := by
      intro he
      exact hm (hcell.trans he.symm)
    obtain ⟨w,hwn,hpath,hpres,hnew,hsame,hprofile⟩ :=
      transport p F r s a b j c t hn hpair hcell hc htr ht hrF hsF htF
    refine ⟨w,hwn,?_,?_,latinRowMismatch_decreases p q w r j hm hnew hsame,hpath⟩
    · intro i hi k
      exact (hpres i hi k).trans (hprefix i hi k)
    · by_cases hca : c=a
      · left
        simpa [hca] using hprofile
      · right
        have hp : ∃ s',s'∉F ∧ LatinPairProfile w r s' a c := by
          simpa [hca] using hprofile
        obtain ⟨s',hs',hh⟩ := hp
        exact ⟨s',a,c,hs',hh⟩

/-- Strong induction on the number of mismatched cells: every move fixes exactly
one previously wrong entry of the current row. Any remaining pair profile has
a mismatched duplicate, so the zero-mismatch endpoint must be proper. -/
theorem latinRowFix (K : Type u) [Field K] {n : ℕ} (transport : LatinPairTransport K n)
    (p q : PackState n n) (F : Finset (Fin n)) (r : Fin n)
    (hn : ∀ i j,(p (i,j)).2=j) (hq : ∀ i j,(q (i,j)).2=j)
    (hrain : packRainbow q) (hrF : r∉F) (hprefix : LatinPrefixEq p q F)
    (hAd : LatinRowAdmissible p F r) :
    ∃ w : PackState n n, (∀ i j,(w (i,j)).2=j) ∧ LatinRowsProper w ∧
      LatinPrefixEq w q (insert r F) ∧
      Relation.ReflTransGen (defectStep (latinBases K n) 2) p w := by
  have aux : ∀ D : ℕ, ∀ p : PackState n n, LatinRowMismatch p q r=D →
      (∀ i j,(p (i,j)).2=j) → LatinPrefixEq p q F → LatinRowAdmissible p F r →
      ∃ w : PackState n n, (∀ i j,(w (i,j)).2=j) ∧ LatinRowsProper w ∧
        LatinPrefixEq w q (insert r F) ∧
        Relation.ReflTransGen (defectStep (latinBases K n) 2) p w := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro p hD hn hpref had
      by_cases hzero : D=0
      · have he := latinRowMismatch_zero p q r (hD.trans hzero)
        have hproper : LatinRowsProper p := by
          rcases had with hp | ⟨s,a,b,_,hpair⟩
          · exact hp
          · obtain ⟨j,_,hbad⟩ := latinPair_duplicate_mismatch hpair hrain
            exact False.elim (hbad (he j))
        refine ⟨p,hn,hproper,?_,Relation.ReflTransGen.refl⟩
        intro i hi j
        rcases Finset.mem_insert.mp hi with hir | hiF
        · subst i
          exact Prod.ext (he j) ((hn r j).trans (hq r j).symm)
        · exact hpref i hiF j
      · obtain ⟨w,hwn,hwp,had',hdec,hpath⟩ :=
          latinRowAdvance K transport p q F r hn hq hrain hrF hpref had (by omega)
        obtain ⟨v,hvn,hvp,hvF,hpath'⟩ := ih (LatinRowMismatch w q r) (by omega) w rfl hwn hwp had'
        exact ⟨v,hvn,hvp,hvF,hpath.trans hpath'⟩
  exact aux _ p rfl hn hprefix hAd

/-- Finite induction over the protected rows. Previously fixed rows are kept
fixed at every row-fixing endpoint. No unproved global connectivity oracle
enters this induction. -/
theorem latinNormalized_rainbows_connected_of_transport (K : Type u) [Field K] {n : ℕ}
    (transport : LatinPairTransport K n) (p q : PackState n n)
    (hp : ∀ i j,(p (i,j)).2=j) (hq : ∀ i j,(q (i,j)).2=j)
    (hrp : packRainbow p) (hrq : packRainbow q) :
    Relation.ReflTransGen (defectStep (latinBases K n) 2) p q := by
  have aux : ∀ F : Finset (Fin n), ∃ w : PackState n n,
      (∀ i j,(w (i,j)).2=j) ∧ LatinRowsProper w ∧ LatinPrefixEq w q F ∧
      Relation.ReflTransGen (defectStep (latinBases K n) 2) p w := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨p,hp,(latinRowsProper_iff_rainbow p).mpr hrp,
        (by simp [LatinPrefixEq]),Relation.ReflTransGen.refl⟩
    | @insert r F hrF ih =>
      obtain ⟨w,hwn,hproper,hprefix,hpath⟩ := ih
      obtain ⟨v,hvn,hvproper,hvprefix,hpath'⟩ :=
        latinRowFix K transport w q F r hwn hq hrq hrF hprefix (Or.inl hproper)
      exact ⟨v,hvn,hvproper,hvprefix,hpath.trans hpath'⟩
  obtain ⟨w,_,_,hprefix,hpath⟩ := aux Finset.univ
  have he : w=q := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    exact hprefix i (Finset.mem_univ _) j
  simpa only [he] using hpath

theorem latin_rainbows_connected_two_of_transport (K : Type u) [Field K] {n : ℕ}
    (transport : LatinPairTransport K n) (p q : PackState n n)
    (hp : packValid (latinBases K n) p) (hq : packValid (latinBases K n) q)
    (hrp : packRainbow p) (hrq : packRainbow q) :
    Relation.ReflTransGen (defectStep (latinBases K n) 2) p q := by
  let p' := latinGeneralNormalize K p hp
  let q' := latinGeneralNormalize K q hq
  have hDp : packDefect p=0 := (packDefect_zero_iff p).mpr hrp
  have hDq : packDefect q=0 := (packDefect_zero_iff q).mpr hrq
  have hp' : packRainbow p' := (packDefect_zero_iff p').mp
    ((packBlock_equal_defect p p' (latinGeneralNormalize_blocks K p hp)).symm.trans hDp)
  have hq' : packRainbow q' := (packDefect_zero_iff q').mp
    ((packBlock_equal_defect q q' (latinGeneralNormalize_blocks K q hq)).symm.trans hDq)
  have hpathP := latinGeneralNormalize_path K p hp
  have hpathQ := latinGeneralNormalize_path K q hq
  have hmiddle := latinNormalized_rainbows_connected_of_transport K transport p' q'
    (latinGeneralNormalize_directions K p hp) (latinGeneralNormalize_directions K q hq) hp' hq'
  exact (defectPath_mono hpathP (by omega)).trans
    (hmiddle.trans (defectPath_reverse (defectPath_mono hpathQ (by omega))))


/-- The only local premise of the finite row-fixing induction is discharged
by the explicit paired-defect transport. -/
theorem latinPairTransport_proved (K : Type u) [Field K] (n : ℕ) :
    LatinPairTransport K n := by
  intro p F r s a b j c t hn hpair hcell hc htr htcell hrF hsF htF
  exact latinPair_replace K p hn hpair hcell hc htr htcell F hrF hsF htF

theorem latin_rainbows_connected_two (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n) (hp : packValid (latinBases K n) p)
    (hq : packValid (latinBases K n) q) (hrp : packRainbow p) (hrq : packRainbow q) :
    Relation.ReflTransGen (defectStep (latinBases K n) 2) p q :=
  latin_rainbows_connected_two_of_transport K (latinPairTransport_proved K n) p q hp hq hrp hrq

/-- The identical-basis submodel admits a common rainbow root with the
sharp uniform cap max(initial defect,2), for every rank and field. -/
theorem latin_allRank_common_root_max (K : Type u) [Field K] (n : ℕ) :
    ∃ z : PackState n n, packValid (latinBases K n) z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid (latinBases K n) p →
        Relation.ReflTransGen (defectStep (latinBases K n) (max (packDefect p) 2)) p z :=
  latin_common_root_max_from_rainbows K n (latin_rainbows_connected_two K)

theorem latin_allRank_twoDefectNormalForm (K : Type u) [Field K] (n : ℕ) :
    instanceNormalForm (latinBases K n) := by
  obtain ⟨z,hz,hr,hpath⟩ := latin_allRank_common_root_max K n
  refine ⟨z,hz,hr,fun p hp => ?_⟩
  exact defectPath_mono (hpath p hp) (by omega)

theorem latin_allRank_pair_path_bound (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n) (hp : packValid (latinBases K n) p) (hq : packValid (latinBases K n) q) :
    Relation.ReflTransGen (defectStep (latinBases K n) (max (max (packDefect p) (packDefect q)) 2)) p q := by
  obtain ⟨z,_,_,hpath⟩ := latin_allRank_common_root_max K n
  exact (defectPath_mono (hpath p hp) (by omega)).trans
    (defectPath_reverse (defectPath_mono (hpath q hq) (by omega)))

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators
universe u

theorem latinRowMismatch_le_rank {n : ℕ} (p q : PackState n n) (r : Fin n) :
    LatinRowMismatch p q r≤n := by
  unfold LatinRowMismatch LatinRowMismatchSet
  exact Finset.card_filter_le _ _ |>.trans (by simp)

theorem latinRowAdvance_counted (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n) (F : Finset (Fin n)) (r : Fin n)
    (hn : ∀ i j,(p (i,j)).2=j) (hq : ∀ i j,(q (i,j)).2=j)
    (hrain : packRainbow q) (hrF : r∉F) (hprefix : LatinPrefixEq p q F)
    (hAd : LatinRowAdmissible p F r) (hmis : 0<LatinRowMismatch p q r) :
    ∃ w : PackState n n,
      (∀ i j,(w (i,j)).2=j) ∧ LatinPrefixEq w q F ∧ LatinRowAdmissible w F r ∧
      LatinRowMismatch w q r<LatinRowMismatch p q r ∧
      (∃ k≤4, LatinCountedPath (latinProtectedStep K F) k p w) := by
  rcases hAd with hp | ⟨s,a,b,hsF,hpair⟩
  · obtain ⟨j,hj⟩ := Finset.card_pos.mp hmis
    have hm := (Finset.mem_filter.mp hj).2
    obtain ⟨t,htr,htF,ht⟩ := latinTarget_holder_outside p q hn hq F hprefix r j hrF hm
    let w := latinSwapDirections p r t {j}
    have hpro : LatinPairProfile w r t (p (r,j)).1 (q (r,j)).1 :=
      latinPair_open_from_proper hp htr.symm hm rfl ht
    have hstep := latinPair_open_defectStep K hn hp htr.symm hm rfl ht
    have hsame : ∀ i≠j,w (r,i)=p (r,i) := by
      intro i hi
      simp [w,latinSwapDirections,latinDirectionSwaps,hi]
    have hnew : (w (r,j)).1=(q (r,j)).1 := by
      simp [w,latinSwapDirections,latinDirectionSwaps,ht]
    refine ⟨w,?_,?_,Or.inr ⟨t,_,_,htF,hpro⟩,
      latinRowMismatch_decreases p q w r j hm hnew hsame,
      ⟨1,by decide,latinCountedPath_single (latinSwap_protected_step K hstep hrF htF)⟩⟩
    · intro i k
      exact hn _ k
    · intro i hi k
      have hir : i≠r := fun he => hrF (he ▸ hi)
      have hit : i≠t := fun he => htF (he ▸ hi)
      rw [show w (i,k)=p (i,k) by
        simp [w,latinSwapDirections,latinDirectionSwaps,Equiv.swap_apply_of_ne_of_ne hir hit]]
      exact hprefix i hi k
  · obtain ⟨j,hcell,hm⟩ := latinPair_duplicate_mismatch hpair hrain
    obtain ⟨t,htr,htF,ht⟩ := latinTarget_holder_outside p q hn hq F hprefix r j hrF hm
    let c := (q (r,j)).1
    have hc : c≠b := by
      intro he
      exact hm (hcell.trans he.symm)
    obtain ⟨w,hwn,hpath,hpres,hnew,hsame,hprofile⟩ :=
      latinPair_replace_counted K p hn hpair hcell hc htr ht F hrF hsF htF
    refine ⟨w,hwn,?_,?_,latinRowMismatch_decreases p q w r j hm hnew hsame,hpath⟩
    · intro i hi k
      exact (hpres i hi k).trans (hprefix i hi k)
    · by_cases hca : c=a
      · left
        have hh : LatinProper w := by simpa [hca] using hprofile
        exact hh
      · right
        have hp : ∃ s',s'∉F ∧ LatinPairProfile w r s' a c := by
          simpa [hca] using hprofile
        obtain ⟨s',hs',hh⟩ := hp
        exact ⟨s',a,c,hs',hh⟩


theorem latinRowFix_counted (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n) (F : Finset (Fin n)) (r : Fin n)
    (hn : ∀ i j,(p (i,j)).2=j) (hq : ∀ i j,(q (i,j)).2=j)
    (hrain : packRainbow q) (hrF : r∉F) (hprefix : LatinPrefixEq p q F)
    (hAd : LatinRowAdmissible p F r) :
    ∃ w : PackState n n, (∀ i j,(w (i,j)).2=j) ∧ LatinRowsProper w ∧
      LatinPrefixEq w q (insert r F) ∧
      (∃ k≤4*LatinRowMismatch p q r, LatinCountedPath (latinProtectedStep K F) k p w) := by
  have aux : ∀ D : ℕ, ∀ p : PackState n n, LatinRowMismatch p q r=D →
      (∀ i j,(p (i,j)).2=j) → LatinPrefixEq p q F → LatinRowAdmissible p F r →
      ∃ w : PackState n n, (∀ i j,(w (i,j)).2=j) ∧ LatinRowsProper w ∧
        LatinPrefixEq w q (insert r F) ∧
        (∃ k≤4*LatinRowMismatch p q r, LatinCountedPath (latinProtectedStep K F) k p w) := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro p hD hn hpref had
      by_cases hzero : D=0
      · have he := latinRowMismatch_zero p q r (hD.trans hzero)
        have hproper : LatinRowsProper p := by
          rcases had with hp | ⟨s,a,b,_,hpair⟩
          · exact hp
          · obtain ⟨j,_,hbad⟩ := latinPair_duplicate_mismatch hpair hrain
            exact False.elim (hbad (he j))
        refine ⟨p,hn,hproper,?_,⟨0,Nat.zero_le _,LatinCountedPath.refl p⟩⟩
        intro i hi j
        rcases Finset.mem_insert.mp hi with hir | hiF
        · subst i
          exact Prod.ext (he j) ((hn r j).trans (hq r j).symm)
        · exact hpref i hiF j
      · obtain ⟨w,hwn,hwp,had',hdec,k,hk,hpath⟩ :=
          latinRowAdvance_counted K p q F r hn hq hrain hrF hpref had (by omega)
        obtain ⟨v,hvn,hvp,hvF,l,hl,hpath'⟩ := ih (LatinRowMismatch w q r) (by omega) w rfl hwn hwp had'
        exact ⟨v,hvn,hvp,hvF,k+l,by omega,latinCountedPath_trans hpath hpath'⟩
  exact aux _ p rfl hn hprefix hAd


/-- Exact count bound for direction-normal rainbow packings. Each of their n²
cells can be corrected at most once while its row is current, and each
correction uses at most four genuine moves. -/
theorem latinNormalized_rainbows_counted (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n)
    (hp : ∀ i j,(p (i,j)).2=j) (hq : ∀ i j,(q (i,j)).2=j)
    (hrp : packRainbow p) (hrq : packRainbow q) :
    ∃ k≤4*n*n, LatinCountedPath (defectStep (latinBases K n) 2) k p q := by
  have aux : ∀ F : Finset (Fin n), ∃ w : PackState n n,
      (∀ i j,(w (i,j)).2=j) ∧ LatinRowsProper w ∧ LatinPrefixEq w q F ∧
      ∃ k≤4*n*F.card, LatinCountedPath (defectStep (latinBases K n) 2) k p w := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨p,hp,(latinRowsProper_iff_rainbow p).mpr hrp,
        (by simp [LatinPrefixEq]),0,Nat.zero_le _,LatinCountedPath.refl p⟩
    | @insert r F hrF ih =>
      obtain ⟨w,hwn,hproper,hprefix,k,hk,hpath⟩ := ih
      obtain ⟨v,hvn,hvproper,hvprefix,l,hl,hpath'⟩ :=
        latinRowFix_counted K w q F r hwn hq hrq hrF hprefix (Or.inl hproper)
      have hl' : l≤4*n := hl.trans (Nat.mul_le_mul_left _ (latinRowMismatch_le_rank w q r))
      refine ⟨v,hvn,hvproper,hvprefix,k+l,?_,
        latinCountedPath_trans hpath (latinCountedPath_mono hpath' (fun _ _ h => h.1))⟩
      calc
        _ ≤ 4*n*F.card+4*n := add_le_add hk hl'
        _ = 4*n*(F.card+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ = _ := by rw [Finset.card_insert_of_notMem hrF]
  obtain ⟨w,_,_,hprefix,k,hk,hpath⟩ := aux Finset.univ
  have he : w=q := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    exact hprefix i (Finset.mem_univ _) j
  refine ⟨k,by simpa using hk,?_⟩
  simpa only [he] using hpath

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators
universe u v

/-- Within-block relabeling requires at most n moves (the displayed path has
exactly n, allowing a redundant one-block identity move). -/
theorem packBlock_equal_defect_counted {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n B : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (p q : PackState n n)
    (hp : packValid b p) (hq : packValid b q)
    (he : ∀ c, packBlock p c=packBlock q c) (hB : packDefect p≤B) :
    LatinCountedPath (defectStep b B) n p q := by
  let a (S : Finset (Fin n)) := alignRows p q S (fun c _ => he c)
  have hd (S : Finset (Fin n)) : packDefect (a S)≤B := by
    rw [packBlock_equal_defect _ q (alignRows_block_eq p q S _),
      ← packBlock_equal_defect p q he]
    exact hB
  have ha : ∀ S : Finset (Fin n), LatinCountedPath (defectStep b B) S.card p (a S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h : a ∅=p := by apply Equiv.ext; intro x; simp [a,alignRows]
      rw [h,Finset.card_empty]
      exact .refl p
    | @insert c S hc ih =>
      rw [Finset.card_insert_of_notMem hc]
      apply LatinCountedPath.tail ih
      refine ⟨⟨alignRows_valid b p q hp hq S _,alignRows_valid b p q hp hq (insert c S) _,?_⟩,
        hd S,hd (insert c S)⟩
      refine ⟨c,c,fun x hx _ => ?_⟩
      simp [a,alignRows,hx]
  have h : a Finset.univ=q := by apply Equiv.ext; intro x; simp [a,alignRows]
  have H := ha Finset.univ
  rw [h,Finset.card_univ,Fintype.card_fin] at H
  exact H

/-- Arbitrary valid rainbow packings at rank n need at most 4n²+2n real
two-block moves, all with defect at most two. The additional 2n accounts
for the two sets of original slot orderings, not physical exchanges. -/
theorem latin_rainbows_counted (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n) (hp : packValid (latinBases K n) p)
    (hq : packValid (latinBases K n) q) (hrp : packRainbow p) (hrq : packRainbow q) :
    ∃ k≤4*n*n+2*n, LatinCountedPath (defectStep (latinBases K n) 2) k p q := by
  let p' := latinGeneralNormalize K p hp
  let q' := latinGeneralNormalize K q hq
  have hDp : packDefect p=0 := (packDefect_zero_iff p).mpr hrp
  have hDq : packDefect q=0 := (packDefect_zero_iff q).mpr hrq
  have hp' : packRainbow p' := (packDefect_zero_iff p').mp
    ((packBlock_equal_defect p p' (latinGeneralNormalize_blocks K p hp)).symm.trans hDp)
  have hq' : packRainbow q' := (packDefect_zero_iff q').mp
    ((packBlock_equal_defect q q' (latinGeneralNormalize_blocks K q hq)).symm.trans hDq)
  have hpathP := packBlock_equal_defect_counted (latinBases K n) p p' hp
    (latinGeneralNormalize_valid K p hp) (latinGeneralNormalize_blocks K p hp) (B:=2) (by omega)
  have hpathQ := packBlock_equal_defect_counted (latinBases K n) q q' hq
    (latinGeneralNormalize_valid K q hq) (latinGeneralNormalize_blocks K q hq) (B:=2) (by omega)
  obtain ⟨k,hk,hmiddle⟩ := latinNormalized_rainbows_counted K p' q'
    (latinGeneralNormalize_directions K p hp) (latinGeneralNormalize_directions K q hq) hp' hq'
  refine ⟨n+(k+n),by omega,?_⟩
  exact latinCountedPath_trans hpathP
    (latinCountedPath_trans hmiddle (latinCountedPath_reverse (fun _ _ h => defectStep_symm h) hpathQ))

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators
universe u

theorem latinCounted_defect_mono {K : Type u} [Field K] {n B C k : ℕ}
    {p q : PackState n n} (h : LatinCountedPath (defectStep (latinBases K n) B) k p q)
    (hBC : B≤C) : LatinCountedPath (defectStep (latinBases K n) C) k p q :=
  latinCountedPath_mono h (fun _ _ e => ⟨e.1,e.2.1.trans hBC,e.2.2.trans hBC⟩)

/-- The frozen strict-descent mechanism takes at most the initial integer
defect many moves, and preserves direction normalization. -/
theorem latinNormalized_descent_counted (K : Type u) [Field K] {n : ℕ}
    (p : PackState n n) (hp : ∀ i j,(p (i,j)).2=j) :
    ∃ q : PackState n n, (∀ i j,(q (i,j)).2=j) ∧ packRainbow q ∧
      ∃ k≤packDefect p, LatinCountedPath (defectStep (latinBases K n) (packDefect p)) k p q := by
  have aux : ∀ D : ℕ, ∀ p : PackState n n, packDefect p=D →
      (∀ i j,(p (i,j)).2=j) →
      ∃ q : PackState n n, (∀ i j,(q (i,j)).2=j) ∧ packRainbow q ∧
        ∃ k≤packDefect p, LatinCountedPath (defectStep (latinBases K n) (packDefect p)) k p q := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro p hD hn
      by_cases hz : D=0
      · exact ⟨p,hn,(packDefect_zero_iff p).mp (hD.trans hz),0,Nat.zero_le _,LatinCountedPath.refl p⟩
      · obtain ⟨w,hs,hwn,hd⟩ := latin_defect_strict_descent_normalized K p hn (by omega)
        obtain ⟨q,hqn,hrq,k,hk,hpath⟩ := ih (packDefect w) (by omega) w rfl hwn
        have he : defectStep (latinBases K n) (packDefect p) p w := ⟨hs,le_rfl,hd.le⟩
        exact ⟨q,hqn,hrq,1+k,by omega,
          latinCountedPath_trans (latinCountedPath_single he) (latinCounted_defect_mono hpath hd.le)⟩
  exact aux _ p rfl hp

/-- Quantitative all-state connectivity, with the original cap unchanged.
The rank-quadratic term is the rainbow segment; initial defects and slot
orderings have separately accounted linear costs. -/
theorem latin_allRank_pair_path_counted (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n) (hp : packValid (latinBases K n) p) (hq : packValid (latinBases K n) q) :
    ∃ k≤4*n*n+packDefect p+packDefect q+2*n,
      LatinCountedPath (defectStep (latinBases K n) (max (max (packDefect p) (packDefect q)) 2)) k p q := by
  let p' := latinGeneralNormalize K p hp
  let q' := latinGeneralNormalize K q hq
  let B := max (max (packDefect p) (packDefect q)) 2
  have hDp : packDefect p'=packDefect p :=
    (packBlock_equal_defect p p' (latinGeneralNormalize_blocks K p hp)).symm
  have hDq : packDefect q'=packDefect q :=
    (packBlock_equal_defect q q' (latinGeneralNormalize_blocks K q hq)).symm
  have hpathP : LatinCountedPath (defectStep (latinBases K n) B) n p p' :=
    packBlock_equal_defect_counted (latinBases K n) p p' hp
      (latinGeneralNormalize_valid K p hp) (latinGeneralNormalize_blocks K p hp) (by dsimp [B]; omega)
  have hpathQ : LatinCountedPath (defectStep (latinBases K n) B) n q q' :=
    packBlock_equal_defect_counted (latinBases K n) q q' hq
      (latinGeneralNormalize_valid K q hq) (latinGeneralNormalize_blocks K q hq) (by dsimp [B]; omega)
  obtain ⟨a,han,har,k,hk,hpa⟩ := latinNormalized_descent_counted K p'
    (latinGeneralNormalize_directions K p hp)
  obtain ⟨b,hbn,hbr,l,hl,hqb⟩ := latinNormalized_descent_counted K q'
    (latinGeneralNormalize_directions K q hq)
  obtain ⟨m,hm,hab⟩ := latinNormalized_rainbows_counted K a b han hbn har hbr
  have hpa' : LatinCountedPath (defectStep (latinBases K n) B) k p' a :=
    latinCounted_defect_mono hpa (by dsimp [B]; omega)
  have hqb' : LatinCountedPath (defectStep (latinBases K n) B) l q' b :=
    latinCounted_defect_mono hqb (by dsimp [B]; omega)
  have hab' : LatinCountedPath (defectStep (latinBases K n) B) m a b :=
    latinCounted_defect_mono hab (by dsimp [B]; omega)
  refine ⟨(n+k)+(m+(n+l)),by omega,?_⟩
  exact latinCountedPath_trans (latinCountedPath_trans hpathP hpa')
    (latinCountedPath_trans hab'
      (latinCountedPath_reverse (fun _ _ h => defectStep_symm h) (latinCountedPath_trans hpathQ hqb')))

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators

/-- Each input basis is triangular in a COMMON ordered coordinate flag:
its j-th vector has nonzero pivot j and vanishes above that index.
Coordinates below the pivot may vary arbitrarily with the source color. -/
def CommonFlagAligned (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) : Prop :=
  (∀ c j i, j < i → b c j i=0) ∧ (∀ c j, b c j j≠0)

def flagSlotSet {n : ℕ} (p : PackState n n) (r : Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => (p (r,j)).2.val<k

def flagExtend (K : Type*) [Field K] {k n : ℕ} (_hk : k≤n) :
    (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun v i := if h : i.val<k then v ⟨i.val,h⟩ else 0
  map_add' v w := by
    ext i
    by_cases h : i.val<k <;> simp [h]
  map_smul' a v := by
    ext i
    by_cases h : i.val<k <;> simp [h]

theorem flagSlot_card_le (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b)
    (p : PackState n n) (hv : packValid b p) (r : Fin n) (k : ℕ) (hk : k≤n) :
    (flagSlotSet p r k).card≤k := by
  classical
  let S := flagSlotSet p r k
  let v : S → Fin k → K := fun j i =>
    b (p (r,j.1)).1 (p (r,j.1)).2 (Fin.castLE hk i)
  have hf : (fun j : S => flagExtend K hk (v j)) =
      fun j : S => b (p (r,j.1)).1 (p (r,j.1)).2 := by
    funext j i
    have hj : (p (r,j.1)).2.val<k := (Finset.mem_filter.mp j.2).2
    by_cases hi : i.val<k
    · simp [flagExtend,hi,v]
    · have hz : b (p (r,j.1)).1 (p (r,j.1)).2 i=0 :=
        hb.1 _ _ i (by exact Nat.lt_of_lt_of_le hj (Nat.le_of_not_gt hi))
      simp [flagExtend,hi,hz]
  have hcomp : LinearIndependent K (fun j : S => flagExtend K hk (v j)) := by
    rw [hf]
    exact (hv r).comp _ Subtype.val_injective
  have hli : LinearIndependent K v := LinearIndependent.of_comp (flagExtend K hk) hcomp
  have hcard := hli.fintype_card_le_finrank
  simpa [S, Fintype.card_coe] using hcard

theorem flag_prefix_card {n k : ℕ} (hk : k≤n) :
    (Finset.univ.filter (fun i : Fin n => i.val<k)).card=k := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => i.val<k)
  let e : S ≃ Fin k :=
    { toFun := fun i => ⟨i.1.val,(Finset.mem_filter.mp i.2).2⟩
      invFun := fun i => ⟨Fin.castLE hk i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_fin] at hc
  exact hc

theorem flagSlot_total {n : ℕ} (p : PackState n n) (k : ℕ) (hk : k≤n) :
    ∑ r, (flagSlotSet p r k).card = n*k := by
  classical
  have h' : (∑ j : Fin n, if j.val<k then (1:ℕ) else 0)=k := by
    rw [Finset.sum_boole,flag_prefix_card hk]
    simp
  calc
    _ = ∑ r : Fin n, ∑ j : Fin n, if (p (r,j)).2.val<k then 1 else 0 := by
      simp [flagSlotSet,Finset.sum_boole]
    _ = ∑ r : Fin n, ∑ j : Fin n, if j.val<k then 1 else 0 := by
      simpa only [Fintype.sum_prod_type] using
        (Fintype.sum_equiv p (fun x : Fin n × Fin n => if (p x).2.val<k then (1:ℕ) else 0)
          (fun x : Fin n × Fin n => if x.2.val<k then 1 else 0) (fun _ => rfl))
    _ = n*k := by simp_rw [h']; simp

theorem flagSlot_exact (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b)
    (p : PackState n n) (hv : packValid b p) (r : Fin n) (k : ℕ) (hk : k≤n) :
    (flagSlotSet p r k).card=k := by
  have hle (s : Fin n) : (flagSlotSet p s k).card≤k := flagSlot_card_le K b hb p hv s k hk
  by_contra h
  have hr := hle r
  have hlt : (∑ s : Fin n, (flagSlotSet p s k).card) < ∑ s : Fin n, k :=
    Finset.sum_lt_sum (fun s _ => hle s) ⟨r,Finset.mem_univ _,by omega⟩
  rw [flagSlot_total p k hk] at hlt
  simp at hlt

theorem flagSlot_single (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b)
    (p : PackState n n) (hv : packValid b p) (r d : Fin n) :
    (Finset.univ.filter fun j : Fin n => (p (r,j)).2=d).card=1 := by
  classical
  let S := flagSlotSet p r d.val
  let T := Finset.univ.filter fun j : Fin n => (p (r,j)).2=d
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hj ht
    have hsmall := (Finset.mem_filter.mp hj).2
    have he := (Finset.mem_filter.mp ht).2
    rw [he] at hsmall
    exact (lt_irrefl _ hsmall)
  have he : S∪T=flagSlotSet p r (d.val+1) := by
    ext j
    simp only [S,T,flagSlotSet,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← Fin.val_inj]
    omega
  have hc := Finset.card_union_of_disjoint hdis
  rw [he,flagSlot_exact K b hb p hv r _ (by omega)] at hc
  have hs : S.card=d.val := flagSlot_exact K b hb p hv r _ (by omega)
  change T.card=1
  omega

theorem flagAligned_valid_iff (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b)
    (p : PackState n n) :
    packValid b p ↔ packValid (latinBases K n) p := by
  classical
  rw [latinValid_iff_directions]
  constructor
  · intro hv r i j h
    have he := flagSlot_single K b hb p hv r ((p (r,i)).2)
    have hi : i∈(Finset.univ.filter fun k : Fin n => (p (r,k)).2=(p (r,i)).2) := by simp
    have hj : j∈(Finset.univ.filter fun k : Fin n => (p (r,k)).2=(p (r,i)).2) := by simp [h]
    exact (Finset.card_le_one.mp (by omega)) i hi j hj
  · intro hi r
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective (fun j => (p (r,j)).2)
      (Finite.injective_iff_bijective.mp (hi r))
    let M : Matrix (Fin n) (Fin n) K := fun i j =>
      b (p (r,e.symm j)).1 (p (r,e.symm j)).2 i
    have hdir (j : Fin n) : (p (r,e.symm j)).2=j := e.apply_symm_apply j
    have htri : M.IsUpperTriangular := by
      intro i j h
      change b (p (r,e.symm j)).1 (p (r,e.symm j)).2 i=0
      rw [hdir]
      exact hb.1 _ _ _ h
    have hdet : M.det≠0 := by
      rw [Matrix.det_of_isUpperTriangular htri]
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      change b (p (r,e.symm j)).1 (p (r,e.symm j)).2 j≠0
      rw [hdir]
      exact hb.2 _ _
    have hli := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hr := hli.comp e e.injective
    change LinearIndependent K (fun j : Fin n => b (p (r,e.symm (e j))).1 (p (r,e.symm (e j))).2) at hr
    simpa only [Equiv.symm_apply_apply] using hr

theorem flagAligned_step_iff (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b)
    (B : ℕ) (p q : PackState n n) :
    defectStep b B p q ↔ defectStep (latinBases K n) B p q := by
  unfold defectStep packStep
  rw [flagAligned_valid_iff K b hb p,flagAligned_valid_iff K b hb q]

theorem flagAligned_path_iff (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b)
    (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep b B) p q ↔
      Relation.ReflTransGen (defectStep (latinBases K n) B) p q := by
  constructor
  · exact Relation.ReflTransGen.mono (fun p q h =>
      (flagAligned_step_iff K b hb B p q).mp h) p q
  · exact Relation.ReflTransGen.mono (fun p q h =>
      (flagAligned_step_iff K b hb B p q).mpr h) p q

def flagWitnessVectors (K : Type*) [Field K] (c j i : Fin 2) : K :=
  if c=0 ∧ j=1 ∧ i=0 then 1 else if i=j then 1 else 0

theorem flagWitnessVectors_independent (K : Type*) [Field K] (c : Fin 2) :
    LinearIndependent K (flagWitnessVectors K c) := by
  let M : Matrix (Fin 2) (Fin 2) K := fun i j => flagWitnessVectors K c j i
  change LinearIndependent K M.col
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [Matrix.det_fin_two]
  fin_cases c <;> norm_num [M,flagWitnessVectors]

noncomputable def flagWitnessBases (K : Type*) [Field K] (c : Fin 2) :
    Module.Basis (Fin 2) K (Fin 2 → K) :=
  basisOfLinearIndependentOfCardEqFinrank' (flagWitnessVectors K c)
    (flagWitnessVectors_independent K c) (by simp)

theorem flagWitnessBases_apply (K : Type*) [Field K] (c j : Fin 2) :
    flagWitnessBases K c j=flagWitnessVectors K c j := by
  unfold flagWitnessBases
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem flagWitness_aligned (K : Type*) [Field K] : CommonFlagAligned K (flagWitnessBases K) := by
  constructor
  · intro c j i h
    fin_cases c <;> fin_cases j <;> fin_cases i <;>
      simp_all [flagWitnessBases_apply,flagWitnessVectors]
  · intro c j
    fin_cases c <;> fin_cases j <;> simp [flagWitnessBases_apply,flagWitnessVectors]

theorem flagWitness_not_identical (K : Type*) [Field K] :
    flagWitnessBases K 0 ≠ flagWitnessBases K 1 := by
  intro h
  have he := congrArg (fun B : Module.Basis (Fin 2) K (Fin 2 → K) => B 1 0) h
  simp [flagWitnessBases_apply,flagWitnessVectors] at he

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo

/-- The same exact path theorem holds for all bases aligned to a common
complete coordinate flag, not just identical inputs. This uses actual
linear independence and equality of every validity predicate. -/
theorem flagAligned_allRank_common_root_max (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b) :
    ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid b p →
        Relation.ReflTransGen (defectStep b (max (packDefect p) 2)) p z := by
  obtain ⟨z,hz,hr,hpath⟩ := latin_allRank_common_root_max K n
  refine ⟨z,(flagAligned_valid_iff K b hb z).mpr hz,hr,?_⟩
  intro p hp
  exact (flagAligned_path_iff K b hb _ p z).mpr
    (hpath p ((flagAligned_valid_iff K b hb p).mp hp))

theorem flagAligned_twoDefectNormalForm (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K)) (hb : CommonFlagAligned K b) :
    instanceNormalForm b := by
  obtain ⟨z,hz,hr,hpath⟩ := flagAligned_allRank_common_root_max K b hb
  refine ⟨z,hz,hr,fun p hp => ?_⟩
  exact defectPath_mono (hpath p hp) (by omega)

end NextRiemannChallenge.CampaignXXVIIPhaseThree



namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII CampaignXXVIIPhaseTwo
open scoped BigOperators

/- A field-uniform rank-five shortest-path obstruction. The two fixed outer
blocks are actual rainbow bases, not buffer states in a proxy graph. -/
def peakP : PackState 5 5 where
  toFun x := finProdFinEquiv.symm ((![3,6,9,10,17,5,11,12,18,24,0,4,16,22,23,2,8,14,15,21,1,7,13,19,20] : Fin 25 → Fin 25) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![10,20,15,0,11,5,1,21,16,2,3,6,7,22,17,18,12,4,8,23,24,19,13,14,9] : Fin 25 → Fin 25) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

def peakQ : PackState 5 5 where
  toFun x := finProdFinEquiv.symm ((![3,10,11,12,24,5,6,9,17,18,0,4,16,22,23,2,8,14,15,21,1,7,13,19,20] : Fin 25 → Fin 25) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![10,20,15,0,11,5,6,21,16,7,1,2,3,22,17,18,12,8,9,23,24,19,13,14,4] : Fin 25 → Fin 25) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

def peakR : PackState 5 5 where
  toFun x := finProdFinEquiv.symm ((![3,10,11,12,24,0,6,9,18,22,4,5,16,17,23,2,8,14,15,21,1,7,13,19,20] : Fin 25 → Fin 25) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![5,20,15,0,10,11,6,21,16,7,1,2,3,22,17,18,12,13,8,23,24,19,9,14,4] : Fin 25 → Fin 25) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

def peakL1 : PackState 5 5 where
  toFun x := finProdFinEquiv.symm ((![3,5,9,11,17,6,10,12,18,24,0,4,16,22,23,2,8,14,15,21,1,7,13,19,20] : Fin 25 → Fin 25) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![10,20,15,0,11,1,5,21,16,2,6,3,7,22,17,18,12,4,8,23,24,19,13,14,9] : Fin 25 → Fin 25) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

def peakL2 : PackState 5 5 where
  toFun x := finProdFinEquiv.symm ((![0,3,9,11,22,6,10,12,18,24,4,5,16,17,23,2,8,14,15,21,1,7,13,19,20] : Fin 25 → Fin 25) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![0,20,15,1,10,11,5,21,16,2,6,3,7,22,17,18,12,13,8,23,24,19,4,14,9] : Fin 25 → Fin 25) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

theorem peakP_valid (K : Type*) [Field K] : packValid (latinBases K 5) peakP := by
  apply (latinValid_iff_directions K _).mpr
  decide

theorem peakQ_valid (K : Type*) [Field K] : packValid (latinBases K 5) peakQ := by
  apply (latinValid_iff_directions K _).mpr
  decide

theorem peakR_valid (K : Type*) [Field K] : packValid (latinBases K 5) peakR := by
  apply (latinValid_iff_directions K _).mpr
  decide

theorem peakL1_valid (K : Type*) [Field K] : packValid (latinBases K 5) peakL1 := by
  apply (latinValid_iff_directions K _).mpr
  decide

theorem peakL2_valid (K : Type*) [Field K] : packValid (latinBases K 5) peakL2 := by
  apply (latinValid_iff_directions K _).mpr
  decide

theorem peakDefects :
    packDefect peakP=4 ∧ packDefect peakQ=7 ∧ packDefect peakR=4 ∧
      packDefect peakL1=4 ∧ packDefect peakL2=3 := by decide

theorem peakHighMoves : twoBlockMove peakP peakQ ∧ twoBlockMove peakQ peakR := by
  constructor
  · refine ⟨0,1,?_⟩; decide
  · refine ⟨1,2,?_⟩; decide

theorem peakLowMoves : twoBlockMove peakP peakL1 ∧
    twoBlockMove peakL1 peakL2 ∧ twoBlockMove peakL2 peakR := by
  refine ⟨⟨0,1,?_⟩,⟨0,2,?_⟩,⟨0,1,?_⟩⟩ <;> decide

theorem peakActiveDiff : ∀ i : Fin 5, i.val<3 →
    packBlock peakP i ≠ packBlock peakR i := by decide

theorem peakFixedPQ : ∀ i : Fin 5, (3 : ℕ) ≤ i.val →
    packBlock peakP i = packBlock peakQ i := by decide

theorem peakFixedRQ : ∀ i : Fin 5, (3 : ℕ) ≤ i.val →
    packBlock peakR i = packBlock peakQ i := by decide

theorem peakUntouchedActive : ∀ a b : Fin 5,
    ∃ i : Fin 5, i.val<3 ∧ i≠a ∧ i≠b := by decide

/-- If two two-block supports together cover three active slots, they cannot
both touch a fourth, fixed, slot. -/
theorem peakOverlapNoFixed : ∀ a b c d t : Fin 5,
    (∀ i : Fin 5, i.val<3 → i=a ∨ i=b ∨ i=c ∨ i=d) →
    3≤t.val → ¬ ((t=a ∨ t=b) ∧ (t=c ∨ t=d)) := by decide

/-- Among the nine active cross-pairs, only one consists of disjoint endpoint
blocks. This is the finite labelled-set certificate, not a graph proxy. -/
theorem peakCrossUnique : ∀ i j : Fin 5, i.val<3 → j.val<3 →
    Disjoint (packBlock peakP i) (packBlock peakR j) → i=2 ∧ j=0 := by decide

theorem peakSharedPQ : packBlock peakP 2=packBlock peakQ 2 := by decide
theorem peakSharedQR : packBlock peakQ 0=packBlock peakR 0 := by decide

theorem peakNoDirectMove : ¬twoBlockMove peakP peakR := by
  intro h
  obtain ⟨a,b,he⟩ := packBlock_twoMove _ _ h
  obtain ⟨i,hi,ha,hb⟩ := peakUntouchedActive a b
  exact peakActiveDiff i hi (he i ha hb)

/-- Every actual slot packing on a two-edge path between these labelled
endpoints is forced to have the same block partition as peakQ. No assumption
that the fixed blocks stay fixed is made: two-block support counting forces it. -/
theorem peakEveryTwoStepBlocks (z : PackState 5 5)
    (hP : twoBlockMove peakP z) (hR : twoBlockMove z peakR) :
    ∀ t : Fin 5, packBlock z t = packBlock peakQ t := by
  obtain ⟨a,b,ha⟩ := packBlock_twoMove _ _ hP
  obtain ⟨c,d,hc⟩ := packBlock_twoMove _ _ hR
  have hcover (i : Fin 5) (hi : i.val<3) : i=a ∨ i=b ∨ i=c ∨ i=d := by
    by_contra H
    push Not at H
    exact peakActiveDiff i hi ((ha i H.1 H.2.1).trans (hc i H.2.2.1 H.2.2.2))
  have hfixed (t : Fin 5) (ht : 3≤t.val) : packBlock z t = packBlock peakQ t := by
    by_cases hAB : t=a ∨ t=b
    · have hCD : ¬(t=c ∨ t=d) := fun H => peakOverlapNoFixed a b c d t hcover ht ⟨hAB,H⟩
      exact (hc t (not_or.mp hCD).1 (not_or.mp hCD).2).trans (peakFixedRQ t ht)
    · exact (ha t (not_or.mp hAB).1 (not_or.mp hAB).2).symm.trans (peakFixedPQ t ht)
  obtain ⟨i,hi,hia,hib⟩ := peakUntouchedActive a b
  obtain ⟨j,hj,hjc,hjd⟩ := peakUntouchedActive c d
  have hPi := ha i hia hib
  have hRj := hc j hjc hjd
  have hij : i≠j := by
    intro h
    subst j
    exact peakActiveDiff i hi (hPi.trans hRj)
  have hdis : Disjoint (packBlock peakP i) (packBlock peakR j) := by
    rw [hPi,←hRj]
    exact packBlock_disjoint z hij
  obtain ⟨hi2,hj0⟩ := peakCrossUnique i j hi hj hdis
  subst i; subst j
  have hother (t : Fin 5) (ht : t≠1) :
      packBlock z t=packBlock peakQ t := by
    fin_cases t
    · exact hRj.trans peakSharedQR.symm
    · exact (ht rfl).elim
    · exact hPi.symm.trans peakSharedPQ
    · exact hfixed _ (by decide)
    · exact hfixed _ (by decide)
  intro t
  by_cases ht : t=1
  · subst t
    have H := packBlock_move_union z peakQ 1 1 (fun x hx _ => hother x hx)
    simpa using H
  · exact hother t ht

theorem peakEveryTwoStepDefect (z : PackState 5 5)
    (hP : twoBlockMove peakP z) (hR : twoBlockMove z peakR) :
    packDefect z=7 := by
  rw [packBlock_equal_defect z peakQ (peakEveryTwoStepBlocks z hP hR)]
  exact peakDefects.2.1

/-- An unrestricted shortest two-edge path exists but every such path rises to 7,
strictly above max(endpoint defects)+2=6. A longer path stays at cap 4.
This refutes shortest-path-preserving compression, not TwoDefectNormalForm. -/
theorem peakRankFive_shortest_vs_bounded (K : Type*) [Field K] :
    (∃ z, packStep (latinBases K 5) peakP z ∧ packStep (latinBases K 5) z peakR) ∧
    (¬∃ z, defectStep (latinBases K 5) 6 peakP z ∧ defectStep (latinBases K 5) 6 z peakR) ∧
    defectStep (latinBases K 5) 4 peakP peakL1 ∧
    defectStep (latinBases K 5) 4 peakL1 peakL2 ∧
    defectStep (latinBases K 5) 4 peakL2 peakR := by
  refine ⟨⟨peakQ,⟨peakP_valid K,peakQ_valid K,peakHighMoves.1⟩,
      ⟨peakQ_valid K,peakR_valid K,peakHighMoves.2⟩⟩,?_,?_,?_,?_⟩
  · rintro ⟨z,hP,hR⟩
    have H := peakEveryTwoStepDefect z hP.1.2.2 hR.1.2.2
    have Hcap := hP.2.2
    omega
  · exact ⟨⟨peakP_valid K,peakL1_valid K,peakLowMoves.1⟩,by decide,by decide⟩
  · exact ⟨⟨peakL1_valid K,peakL2_valid K,peakLowMoves.2.1⟩,by decide,by decide⟩
  · exact ⟨⟨peakL2_valid K,peakR_valid K,peakLowMoves.2.2⟩,by decide,by decide⟩

end NextRiemannChallenge.CampaignXXVIIPhaseThree

namespace NextRiemannChallenge.CampaignXXVIIPhaseThree
open CampaignXXVII

/-- A two-edge excursion between rainbow endpoints either already stays rainbow,
or both moves have the same touched-block support and the endpoints have a direct
move. This is a purely labelled-occurrence conservation result at every rank. -/
theorem rainbow_twoStep_no_new_peak {n : ℕ} (p q r : PackState n n)
    (hp : packRainbow p) (hr : packRainbow r)
    (h1 : twoBlockMove p q) (h2 : twoBlockMove q r) :
    packRainbow q ∨ twoBlockMove p r := by
  obtain ⟨a,b,ha⟩ := h1
  obtain ⟨c,d,hc⟩ := h2
  let S : Finset (Fin n) := {a,b}
  let T : Finset (Fin n) := {c,d}
  by_cases he : S=T
  · right
    refine ⟨a,b,fun x hxa hxb => ?_⟩
    have hn : x.1∉T := by rw [←he]; simp [S,hxa,hxb]
    have hn' : x.1≠c ∧ x.1≠d := by simpa [T] using hn
    exact (ha x hxa hxb).trans (hc x hn'.1 hn'.2)
  · left
    have hSc : S.card≤2 := by
      by_cases h : a=b <;> simp [S,h]
    have hTc : T.card≤2 := by
      by_cases h : c=d <;> simp [T,h]
    have hone (x y : Fin n) (hx : x∈S∩T) (hy : y∈S∩T) : x=y := by
      by_contra hxy
      have hxs := Finset.mem_inter.mp hx
      have hys := Finset.mem_inter.mp hy
      have hs : ({x,y} : Finset (Fin n)) ⊆ S := by
        intro z hz
        simp at hz
        rcases hz with rfl|rfl
        · exact hxs.1
        · exact hys.1
      have ht : ({x,y} : Finset (Fin n)) ⊆ T := by
        intro z hz
        simp at hz
        rcases hz with rfl|rfl
        · exact hxs.2
        · exact hys.2
      have hcard : ({x,y} : Finset (Fin n)).card=2 := by simp [hxy]
      have hs' := Finset.eq_of_subset_of_card_le hs (by rw [hcard]; exact hSc)
      have ht' := Finset.eq_of_subset_of_card_le ht (by rw [hcard]; exact hTc)
      exact he (hs'.symm.trans ht')
    have outside (i : Fin n) (hi : i∉S∩T) :
        Function.Bijective (fun j : Fin n => (q (i,j)).1) := by
      by_cases his : i∈S
      · have hit : i∉T := fun h => hi (Finset.mem_inter.mpr ⟨his,h⟩)
        have hcd : i≠c ∧ i≠d := by simpa [T] using hit
        have eq : (fun j : Fin n => (q (i,j)).1) = fun j : Fin n => (r (i,j)).1 :=
          funext (fun j => congrArg Prod.fst (hc (i,j) hcd.1 hcd.2))
        rw [eq]
        exact hr i
      · have hab : i≠a ∧ i≠b := by simpa [S] using his
        have eq : (fun j : Fin n => (q (i,j)).1) = fun j : Fin n => (p (i,j)).1 :=
          funext (fun j => congrArg Prod.fst (ha (i,j) hab.1 hab.2).symm)
        rw [eq]
        exact hp i
    by_cases hne : (S∩T).Nonempty
    · obtain ⟨t,ht⟩ := hne
      apply packRainbow_of_other_blocks q t
      intro i hi
      exact outside i (fun h => hi (hone i t h ht))
    · intro i
      exact outside i (fun h => hne ⟨i,h⟩)

/-- Consequently every two-step path between valid rainbow endpoints has a
rainbow-only shortcut of length at most two. -/
theorem rainbow_twoStep_zero_compress {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (p q r : PackState n n)
    (hp : packRainbow p) (hr : packRainbow r)
    (h1 : packStep b p q) (h2 : packStep b q r) :
    defectStep b 0 p r ∨
      (defectStep b 0 p q ∧ defectStep b 0 q r) := by
  rcases rainbow_twoStep_no_new_peak p q r hp hr h1.2.2 h2.2.2 with hq|hpr
  · right
    have dp := (packDefect_zero_iff p).mpr hp
    have dq := (packDefect_zero_iff q).mpr hq
    have dr := (packDefect_zero_iff r).mpr hr
    exact ⟨⟨h1,Nat.le_of_eq dp,Nat.le_of_eq dq⟩,⟨h2,Nat.le_of_eq dq,Nat.le_of_eq dr⟩⟩
  · left
    exact ⟨⟨h1.1,h2.2.1,hpr⟩,Nat.le_of_eq ((packDefect_zero_iff p).mpr hp),
      Nat.le_of_eq ((packDefect_zero_iff r).mpr hr)⟩

end NextRiemannChallenge.CampaignXXVIIPhaseThree
