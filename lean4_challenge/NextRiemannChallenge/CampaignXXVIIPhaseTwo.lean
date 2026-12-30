module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXVIIPhaseOne
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open CampaignXXVII
universe u v

/-- The symmetric exchange witness is obtained from one diagonal entry of
the product of the two change-of-basis matrices. This is a one-step fact,
not the refuted global symmetric-exchange connectivity assertion. -/
theorem exchange_coordinates {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} (A B : Module.Basis (Fin r) K V) (i : Fin r) :
    ∃ j : Fin r, A.repr (B j) i ≠ 0 ∧ B.repr (A i) j ≠ 0 := by
  have hs := A.sum_repr_mul_repr B (A i) i
  rw [A.repr_self_apply,ite_eq_left rfl] at hs
  by_contra hn
  have hz : ∀ j : Fin r, A.repr (B j) i * B.repr (A i) j = 0 := by
    intro j
    by_cases h : A.repr (B j) i=0
    · rw [h,zero_mul]
    · have h' : B.repr (A i) j=0 := by
        by_contra h'
        exact hn ⟨j,h,h'⟩
      rw [h',mul_zero]
  rw [Finset.sum_eq_zero (fun j _ => hz j)] at hs
  exact zero_ne_one hs

theorem basis_update_independent {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} (A : Module.Basis (Fin r) K V) (i : Fin r) (x : V)
    (h : A.repr x i ≠ 0) : LinearIndependent K (Function.update (fun j => A j) i x) := by
  apply A.linearIndependent.update
  exact ⟨1, by simp, A.repr x, mem_nonZeroDivisors_of_ne_zero h,
    by rw [one_smul,A.linearCombination_repr]⟩

theorem symmetric_basis_update {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} (A B : Module.Basis (Fin r) K V) (i : Fin r) :
    ∃ j : Fin r, LinearIndependent K (Function.update (fun k => A k) i (B j)) ∧
      LinearIndependent K (Function.update (fun k => B k) j (A i)) := by
  obtain ⟨j,hA,hB⟩ := exchange_coordinates A B i
  exact ⟨j,basis_update_independent A i (B j) hA,basis_update_independent B j (A i) hB⟩

def swapSlots {n : ℕ} (p : PackState n n) (a b : Fin n) (i j : Fin n) : PackState n n :=
  (Equiv.swap (a,i) (b,j)).trans p

theorem swapSlots_left {n : ℕ} (p : PackState n n) (a b i j : Fin n) :
    swapSlots p a b i j (a,i)=p (b,j) := by simp [swapSlots]

theorem swapSlots_right {n : ℕ} (p : PackState n n) (a b i j : Fin n) :
    swapSlots p a b i j (b,j)=p (a,i) := by simp [swapSlots]

theorem swapSlots_other {n : ℕ} (p : PackState n n) (a b i j : Fin n)
    (x : Fin n × Fin n) (ha : x≠(a,i)) (hb : x≠(b,j)) :
    swapSlots p a b i j x=p x := by
  simp [swapSlots,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem swapSlots_twoBlock {n : ℕ} (p : PackState n n) (a b i j : Fin n) :
    twoBlockMove p (swapSlots p a b i j) := by
  refine ⟨a,b,fun x ha hb => ?_⟩
  exact (swapSlots_other p a b i j x (fun h => ha (congrArg Prod.fst h))
    (fun h => hb (congrArg Prod.fst h))).symm

/-- Replacing one slot can lose at most one distinct original color. -/
theorem swapSlots_colour_card_left {n : ℕ} (p : PackState n n) (a b i j : Fin n) (hab : a≠b) :
    (packColours p a).card ≤ (packColours (swapSlots p a b i j) a).card+1 := by
  classical
  have hSub : packColours p a ⊆ insert (p (a,i)).1 (packColours (swapSlots p a b i j) a) := by
    intro c hc
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hc
    by_cases hki : k=i
    · subst k; exact Finset.mem_insert.mpr (Or.inl hk.symm)
    · apply Finset.mem_insert.mpr; right
      refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
      rw [swapSlots_other p a b i j (a,k) (fun h => hki (congrArg Prod.snd h))
        (fun h => hab (congrArg Prod.fst h))]
      exact hk
  exact (Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)

theorem swapSlots_symm {n : ℕ} (p : PackState n n) (a b i j : Fin n) :
    swapSlots p a b i j=swapSlots p b a j i := by
  unfold swapSlots
  rw [Equiv.swap_comm]

theorem swapSlots_colour_card_right {n : ℕ} (p : PackState n n) (a b i j : Fin n) (hab : a≠b) :
    (packColours p b).card ≤ (packColours (swapSlots p a b i j) b).card+1 := by
  rw [swapSlots_symm p a b i j]
  exact swapSlots_colour_card_left p b a j i hab.symm

theorem swapSlots_colour_other {n : ℕ} (p : PackState n n) (a b i j c : Fin n)
    (hca : c≠a) (hcb : c≠b) :
    packColours (swapSlots p a b i j) c=packColours p c := by
  unfold packColours
  congr 1
  funext k
  rw [swapSlots_other p a b i j (c,k) (fun h => hca (congrArg Prod.fst h))
    (fun h => hcb (congrArg Prod.fst h))]

theorem swapSlots_defect_le {n : ℕ} (p : PackState n n) (a b i j : Fin n) (hab : a≠b) :
    packDefect (swapSlots p a b i j) ≤ packDefect p+2 := by
  classical
  unfold packDefect
  calc
    _ ≤ ∑ c : Fin n, ((n-(packColours p c).card)+
      (if c=a then 1 else 0)+(if c=b then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro c _
      by_cases ha : c=a
      · subst c
        have h := swapSlots_colour_card_left p a b i j hab
        simp [hab]
        omega
      · by_cases hb : c=b
        · subst c
          have h := swapSlots_colour_card_right p a b i j hab
          simp [hab.symm]
          omega
        · rw [swapSlots_colour_other p a b i j c ha hb]
          simp [ha,hb]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      simp

/-- In a packing of actual full bases, this is the current basis of any
block. Its enumeration is exactly the frozen slot function. -/
noncomputable def currentBasis {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (p : PackState n n)
    (hp : packValid b p) (c : Fin n) : Module.Basis (Fin n) K V :=
  letI := (b c).finiteDimensional_of_finite
  basisOfLinearIndependentOfCardEqFinrank' (fun j => b (p (c,j)).1 (p (c,j)).2) (hp c)
    (by simpa using (Module.finrank_eq_card_basis (b c)).symm)

theorem currentBasis_apply {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (p : PackState n n)
    (hp : packValid b p) (c j : Fin n) :
    currentBasis b p hp c j=b (p (c,j)).1 (p (c,j)).2 := by
  let _ := (b c).finiteDimensional_of_finite
  unfold currentBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem swapSlots_vector_left {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (bs : Fin n → Module.Basis (Fin n) K V) (p : PackState n n)
    (a b i j : Fin n) (hab : a≠b) :
    (fun k : Fin n => bs (swapSlots p a b i j (a,k)).1 (swapSlots p a b i j (a,k)).2) =
      Function.update (fun k => bs (p (a,k)).1 (p (a,k)).2) i (bs (p (b,j)).1 (p (b,j)).2) := by
  funext k
  by_cases hk : k=i
  · subst k; simp [swapSlots_left]
  · rw [Function.update_of_ne hk,swapSlots_other p a b i j (a,k)
      (fun h => hk (congrArg Prod.snd h)) (fun h => hab (congrArg Prod.fst h))]

/-- Every specified slot of one block has a symmetric exchange into
every other block. The resulting path stays within starting debt+2. -/
theorem symmetric_packing_swap {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (bs : Fin n → Module.Basis (Fin n) K V) (p : PackState n n)
    (hp : packValid bs p) (a b i : Fin n) (hab : a≠b) :
    ∃ j : Fin n, defectStep bs (packDefect p+2) p (swapSlots p a b i j) := by
  obtain ⟨j,hA,hB⟩ := symmetric_basis_update (currentBasis bs p hp a) (currentBasis bs p hp b) i
  simp only [currentBasis_apply] at hA hB
  have hq : packValid bs (swapSlots p a b i j) := by
    intro c
    by_cases ha : c=a
    · subst c; rw [swapSlots_vector_left bs p a b i j hab]; exact hA
    · by_cases hb : c=b
      · subst c; rw [swapSlots_symm p a b i j,swapSlots_vector_left bs p b a j i hab.symm]
        exact hB
      · have he : ∀ k : Fin n, swapSlots p a b i j (c,k)=p (c,k) :=
          fun k => swapSlots_other p a b i j (c,k)
            (fun h => ha (congrArg Prod.fst h)) (fun h => hb (congrArg Prod.fst h))
        simp only [he]
        exact hp c
  exact ⟨j,⟨⟨hp,hq,swapSlots_twoBlock p a b i j⟩,by omega,swapSlots_defect_le p a b i j hab⟩⟩

/-- It is not just a relabeling of whole blocks when n≥2:
one original slot from a survives while a different occurrence from b
enters it. Thus the new block cannot be any old block. -/
theorem swapSlots_genuine_block {n : ℕ} (hn : 2≤n) (p : PackState n n)
    (a b i j c : Fin n) (hab : a≠b) :
    packBlock (swapSlots p a b i j) a ≠ packBlock p c := by
  intro he
  have hnew : p (b,j) ∈ packBlock (swapSlots p a b i j) a := by
    unfold packBlock
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,swapSlots_left p a b i j⟩
  rw [he,packBlock_mem_iff] at hnew
  have hbc : b=c := by simpa using hnew
  have hk : ∃ k : Fin n, k≠i := by
    by_cases h0 : i=⟨0,by omega⟩
    · exact ⟨⟨1,by omega⟩,by
        rw [h0]
        intro h
        have hv : (1:ℕ)=0 := congrArg Fin.val h
        omega⟩
    · exact ⟨⟨0,by omega⟩,Ne.symm h0⟩
  obtain ⟨k,hki⟩ := hk
  have hold : p (a,k) ∈ packBlock (swapSlots p a b i j) a := by
    unfold packBlock
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,
      swapSlots_other p a b i j (a,k) (fun h => hki (congrArg Prod.snd h))
        (fun h => hab (congrArg Prod.fst h))⟩
  rw [he,packBlock_mem_iff] at hold
  have hac : a=c := by simpa using hold
  exact hab (hac.trans hbc.symm)

/-- No valid packing of rank at least two can be a strict one-step
energy trap requiring excess at least three. Any actual counterexample
must be a component-level obstruction, not absence of a genuine move. -/
theorem no_strict_three_step_trap {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (hn : 2≤n) (bs : Fin n → Module.Basis (Fin n) K V)
    (p : PackState n n) (hp : packValid bs p) :
    ∃ q : PackState n n, defectStep bs (packDefect p+2) p q ∧
      ∃ a : Fin n, ∀ c : Fin n, packBlock q a ≠ packBlock p c := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a≠b := by
    intro h
    have hv : (0:ℕ)=1 := congrArg Fin.val h
    omega
  obtain ⟨j,hj⟩ := symmetric_packing_swap bs p hp a b a hab
  exact ⟨swapSlots p a b a j,hj,a,fun c => swapSlots_genuine_block hn p a b a j c hab⟩

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open CampaignXXVII
universe u v

/-- The exact local-to-global test for a single input. A basin descent
may take several exchanges, but must not exceed current defect+2. -/
def instanceNormalForm {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) : Prop :=
  ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
    ∀ p : PackState n n, packValid b p →
      Relation.ReflTransGen (defectStep b (packDefect p+2)) p z

def boundedDescent {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) : Prop :=
  ∀ p : PackState n n, packValid b p → 0<packDefect p →
    ∃ q : PackState n n, packValid b q ∧ packDefect q<packDefect p ∧
      Relation.ReflTransGen (defectStep b (packDefect p+2)) p q

def rainbowLevelTwo {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) : Prop :=
  ∀ p q : PackState n n, packValid b p → packValid b q →
    packRainbow p → packRainbow q →
    Relation.ReflTransGen (defectStep b 2) p q

theorem normalForm_descent {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} (h : instanceNormalForm b) :
    boundedDescent b := by
  obtain ⟨z,hv,hr,hz⟩ := h
  intro p hp hd
  have hD := (packDefect_zero_iff z).mpr hr
  exact ⟨z,hv,by omega,hz p hp⟩

theorem normalForm_levelTwo {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} (h : instanceNormalForm b) :
    rainbowLevelTwo b := by
  obtain ⟨z,_,_,hz⟩ := h
  intro p q hp hq hrp hrq
  have h1 := hz p hp
  have h2 := hz q hq
  rw [(packDefect_zero_iff p).mpr hrp,Nat.zero_add] at h1
  rw [(packDefect_zero_iff q).mpr hrq,Nat.zero_add] at h2
  exact h1.trans (defectPath_reverse h2)

theorem descent_reaches_rainbow {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} (h : boundedDescent b)
    (p : PackState n n) (hp : packValid b p) :
    ∃ q : PackState n n, packValid b q ∧ packRainbow q ∧
      Relation.ReflTransGen (defectStep b (packDefect p+2)) p q := by
  have aux : ∀ d : ℕ, ∀ p : PackState n n, packValid b p → packDefect p=d →
      ∃ q : PackState n n, packValid b q ∧ packRainbow q ∧
        Relation.ReflTransGen (defectStep b (packDefect p+2)) p q := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p hp he
      by_cases hd : d=0
      · exact ⟨p,hp,(packDefect_zero_iff p).mp (he.trans hd),.refl⟩
      · obtain ⟨r,hr,hlt,hpr⟩ := h p hp (by omega)
        obtain ⟨q,hq,hqr,hrq⟩ := ih (packDefect r) (by omega) r hr rfl
        exact ⟨q,hq,hqr,hpr.trans (defectPath_mono hrq (by omega))⟩
  exact aux _ p hp rfl

theorem instance_normalForm_iff_descent_levelTwo {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) :
    instanceNormalForm b ↔ boundedDescent b ∧ rainbowLevelTwo b := by
  constructor
  · intro h; exact ⟨normalForm_descent h,normalForm_levelTwo h⟩
  · rintro ⟨hd,hc⟩
    obtain ⟨z,hz,hzr,_⟩ := descent_reaches_rainbow hd (Equiv.refl _) (packIdentity_valid b)
    refine ⟨z,hz,hzr,fun p hp => ?_⟩
    obtain ⟨q,hq,hqr,hpq⟩ := descent_reaches_rainbow hd p hp
    exact hpq.trans (defectPath_mono (hc q z hq hz hqr hzr) (by omega))

/-- Exact falsification dichotomy. If the common normal form fails for
one input, either a positive-defect sublevel basin contains no lower
defect, or two actual rainbow partitions are separated at level two.
There is no implication from one unsuccessful heuristic trajectory. -/
theorem normalForm_failure_dichotomy {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) :
    ¬ instanceNormalForm b ↔
      (∃ p : PackState n n, packValid b p ∧ 0<packDefect p ∧
        ∀ q : PackState n n, packValid b q → packDefect q<packDefect p →
          ¬ Relation.ReflTransGen (defectStep b (packDefect p+2)) p q) ∨
      (∃ p q : PackState n n, packValid b p ∧ packValid b q ∧ packRainbow p ∧ packRainbow q ∧
        ¬ Relation.ReflTransGen (defectStep b 2) p q) := by
  classical
  rw [instance_normalForm_iff_descent_levelTwo]
  rw [not_and_or]
  have hd : (¬ boundedDescent b) ↔
      (∃ p : PackState n n, packValid b p ∧ 0<packDefect p ∧
        ∀ q : PackState n n, packValid b q → packDefect q<packDefect p →
          ¬ Relation.ReflTransGen (defectStep b (packDefect p+2)) p q) := by
    unfold boundedDescent
    push Not
    rfl
  have hc : (¬ rainbowLevelTwo b) ↔
      (∃ p q : PackState n n, packValid b p ∧ packValid b q ∧ packRainbow p ∧ packRainbow q ∧
        ¬ Relation.ReflTransGen (defectStep b 2) p q) := by
    unfold rainbowLevelTwo
    push Not
    rfl
  rw [hd,hc]

/-- Stronger-than-needed factorization for the Latin strategy: a
monotone path to some rainbow plus level-two rainbow connectivity yields
a common root at max(start defect,2), not merely start defect+2. -/
theorem normalForm_of_monotone_repair {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V)
    (repair : ∀ p : PackState n n, packValid b p →
      ∃ q : PackState n n, packValid b q ∧ packRainbow q ∧
        Relation.ReflTransGen (defectStep b (packDefect p)) p q)
    (conn : rainbowLevelTwo b) :
    ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid b p →
        Relation.ReflTransGen (defectStep b (max (packDefect p) 2)) p z := by
  obtain ⟨z,hz,hzr,_⟩ := repair (Equiv.refl _) (packIdentity_valid b)
  refine ⟨z,hz,hzr,fun p hp => ?_⟩
  obtain ⟨q,hq,hqr,hpq⟩ := repair p hp
  exact (defectPath_mono hpq (le_max_left _ _)).trans
    (defectPath_mono (conn q z hq hz hqr hzr) (le_max_right _ _))

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open CampaignXXVII
universe u

/-- A rank-three non-Latin barrier to strict one-edge descent.
All row and displayed partition determinants are units over every field. -/
def plateauVectors (R : Type u) [Zero R] [One R] : Fin 3 → Fin 3 → Fin 3 → R :=
  ![![![1,0,0],![0,1,0],![0,0,1]],
    ![![0,0,1],![0,1,0],![1,1,1]],
    ![![0,1,1],![1,0,0],![1,0,1]]]

def plateauMatrix (R : Type u) [Zero R] [One R] (f : Fin 3 → Fin 3 × Fin 3) :
    Matrix (Fin 3) (Fin 3) R := fun i j => plateauVectors R (f j).1 (f j).2 i

theorem plateau_row_independent (K : Type u) [Field K] (c : Fin 3) :
    LinearIndependent K (plateauVectors K c) := by
  let A := plateauMatrix K (fun j => (c,j))
  change LinearIndependent K A.col
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  fin_cases c <;> norm_num [A,plateauMatrix,plateauVectors,Matrix.det_fin_three]

noncomputable def plateauBases (K : Type u) [Field K] (c : Fin 3) :
    Module.Basis (Fin 3) K (Fin 3 → K) :=
  basisOfLinearIndependentOfCardEqFinrank' (plateauVectors K c) (plateau_row_independent K c) (by simp)

theorem plateauBases_apply (K : Type u) [Field K] (c j : Fin 3) :
    plateauBases K c j=plateauVectors K c j := by
  unfold plateauBases
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

def plateauState0 : PackState 3 3 where
  toFun x := finProdFinEquiv.symm ((![0,1,3,2,4,7,5,6,8] : Fin 9 → Fin 9) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![0,1,3,2,4,6,7,5,8] : Fin 9 → Fin 9) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

def plateauState1 : PackState 3 3 where
  toFun x := finProdFinEquiv.symm ((![0,2,4,1,3,7,5,6,8] : Fin 9 → Fin 9) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![0,3,1,4,2,6,7,5,8] : Fin 9 → Fin 9) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

def plateauState2 : PackState 3 3 where
  toFun x := finProdFinEquiv.symm ((![0,4,6,1,3,7,2,5,8] : Fin 9 → Fin 9) (finProdFinEquiv x))
  invFun x := finProdFinEquiv.symm ((![0,3,6,4,1,7,2,5,8] : Fin 9 → Fin 9) (finProdFinEquiv x))
  left_inv := by decide
  right_inv := by decide

theorem plateau_defects :
    packDefect plateauState0=2 ∧ packDefect plateauState1=2 ∧ packDefect plateauState2=0 := by decide

theorem plateau_moves : twoBlockMove plateauState0 plateauState1 ∧ twoBlockMove plateauState1 plateauState2 := by
  constructor
  · refine ⟨0,1,?_⟩; decide
  · refine ⟨0,2,?_⟩; decide

/-- Finite integer determinant expression, checked against the actual
Mathlib determinant, used only for the 216 row-permutation screen. -/
def plateauDetExpr {R : Type u} [Ring R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0*(A 1 1*A 2 2-A 1 2*A 2 1) -
  A 0 1*(A 1 0*A 2 2-A 1 2*A 2 0) +
  A 0 2*(A 1 0*A 2 1-A 1 1*A 2 0)

theorem plateauDetExpr_eq {R : Type u} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    plateauDetExpr A=A.det := by
  rw [Matrix.det_fin_three]
  unfold plateauDetExpr
  ring

def plateauOther (f : Fin 3) (a : Fin 3) : Fin 3 :=
  if f=2 then (if a=0 then 1 else 0) else (if a=0 then 2 else 0)

theorem plateau_other_of_perm (σ : Equiv.Perm (Fin 3)) (f : Fin 3)
    (hf : f=1 ∨ f=2) (h : σ 1=f) :
    σ 2=plateauOther f (σ 0) := by
  have h01 : σ 0≠σ 1 := fun h => (by decide : (0:Fin 3)≠1) (σ.injective h)
  have h02 : σ 0≠σ 2 := fun h => (by decide : (0:Fin 3)≠2) (σ.injective h)
  have h12 : σ 1≠σ 2 := fun h => (by decide : (1:Fin 3)≠2) (σ.injective h)
  rcases hf with hf|hf <;> rw [hf] at h ⊢ <;>
    revert h01 h02 h12 <;> rw [h] <;> generalize σ 0=a <;> generalize σ 2=b <;>
    fin_cases a <;> fin_cases b <;> decide

theorem plateau_fixed_choices_integer :
    ∀ a b c : Fin 3, a≠2 → b≠1 → c≠1 →
      plateauDetExpr (plateauMatrix ℤ (fun r => (r,(![a,b,c] : Fin 3 → Fin 3) r)))=0 ∨
      plateauDetExpr (plateauMatrix ℤ (fun r => (r,(![plateauOther 2 a,plateauOther 1 b,plateauOther 1 c] : Fin 3 → Fin 3) r)))=0 := by
  decide

theorem plateau_fixed_middle_integer :
    ∀ σ : Fin 3 → Equiv.Perm (Fin 3),
      σ 0 1=2 → σ 1 1=1 → σ 2 1=1 →
      ∃ c : Fin 3, plateauDetExpr (plateauMatrix ℤ (fun r => (r,σ r c)))=0 := by
  intro σ h0 h1 h2
  have hn (r : Fin 3) : σ r 0≠σ r 1 :=
    fun h => (by decide : (0:Fin 3)≠1) ((σ r).injective h)
  have h := plateau_fixed_choices_integer (σ 0 0) (σ 1 0) (σ 2 0)
    (by simpa only [h0] using hn 0) (by simpa only [h1] using hn 1)
    (by simpa only [h2] using hn 2)
  have ha : (fun r : Fin 3 => (r,(![σ 0 0,σ 1 0,σ 2 0] : Fin 3 → Fin 3) r)) =
    fun r => (r,σ r 0) := by
    funext r; fin_cases r <;> rfl
  have hb : (fun r : Fin 3 => (r,(![plateauOther 2 (σ 0 0),plateauOther 1 (σ 1 0),
      plateauOther 1 (σ 2 0)] : Fin 3 → Fin 3) r)) = fun r => (r,σ r 2) := by
    funext r
    have H0 := plateau_other_of_perm (σ 0) 2 (Or.inr rfl) h0
    have H1 := plateau_other_of_perm (σ 1) 1 (Or.inl rfl) h1
    have H2 := plateau_other_of_perm (σ 2) 1 (Or.inl rfl) h2
    fin_cases r
    · exact Prod.ext rfl H0.symm
    · exact Prod.ext rfl H1.symm
    · exact Prod.ext rfl H2.symm
  rw [ha,hb] at h
  exact h.elim (fun h => ⟨0,h⟩) (fun h => ⟨2,h⟩)

theorem plateauMatrix_cast (K : Type u) [Field K] (f : Fin 3 → Fin 3 × Fin 3) :
    (plateauMatrix ℤ f).map (Int.castRingHom K) = plateauMatrix K f := by
  ext i j
  have h : ∀ (a b c : Fin 3), (plateauVectors ℤ a b c : K)=plateauVectors K a b c := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [plateauVectors]
  exact h (f j).1 (f j).2 i

theorem plateau_fixed_middle_impossible (K : Type u) [Field K] (σ : Fin 3 → Equiv.Perm (Fin 3))
    (h0 : σ 0 1=2) (h1 : σ 1 1=1) (h2 : σ 2 1=1) :
    ¬ ∀ c, LinearIndependent K (fun r : Fin 3 => plateauBases K r (σ r c)) := by
  intro h
  obtain ⟨c,hc⟩ := plateau_fixed_middle_integer σ h0 h1 h2
  have hz : (plateauMatrix ℤ (fun r => (r,σ r c))).det=0 := by rwa [plateauDetExpr_eq] at hc
  have hcast : (plateauMatrix K (fun r => (r,σ r c))).det=0 := by
    rw [← plateauMatrix_cast]
    change ((Int.castRingHom K).mapMatrix (plateauMatrix ℤ (fun r => (r,σ r c)))).det=0
    rw [← (Int.castRingHom K).map_det, hz, map_zero]
  have hi := h c
  simp only [plateauBases_apply] at hi
  change LinearIndependent K (plateauMatrix K (fun r => (r,σ r c))).col at hi
  rw [Matrix.linearIndependent_col_iff_isUnit,Matrix.isUnit_iff_isUnit_det,hcast] at hi
  exact not_isUnit_zero hi

theorem plateauState_valid_screen : ∀ c : Fin 3,
    (plateauDetExpr (plateauMatrix ℤ (fun j => plateauState0 (c,j)))=1 ∨
      plateauDetExpr (plateauMatrix ℤ (fun j => plateauState0 (c,j)))= -1) ∧
    (plateauDetExpr (plateauMatrix ℤ (fun j => plateauState1 (c,j)))=1 ∨
      plateauDetExpr (plateauMatrix ℤ (fun j => plateauState1 (c,j)))= -1) ∧
    (plateauDetExpr (plateauMatrix ℤ (fun j => plateauState2 (c,j)))=1 ∨
      plateauDetExpr (plateauMatrix ℤ (fun j => plateauState2 (c,j)))= -1) := by decide

theorem plateauState_valid_of_units (K : Type u) [Field K] (p : PackState 3 3)
    (h : ∀ c, plateauDetExpr (plateauMatrix ℤ (fun j => p (c,j)))=1 ∨
      plateauDetExpr (plateauMatrix ℤ (fun j => p (c,j)))= -1) :
    packValid (plateauBases K) p := by
  intro c
  simp only [plateauBases_apply]
  change LinearIndependent K (plateauMatrix K (fun j => p (c,j))).col
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [← plateauMatrix_cast]
  change ((Int.castRingHom K).mapMatrix (plateauMatrix ℤ (fun j => p (c,j)))).det≠0
  rw [← (Int.castRingHom K).map_det, ← plateauDetExpr_eq]
  rcases h c with he|he <;> rw [he] <;> simp

theorem plateauState_valid (K : Type u) [Field K] :
    packValid (plateauBases K) plateauState0 ∧ packValid (plateauBases K) plateauState1 ∧
      packValid (plateauBases K) plateauState2 :=
  ⟨plateauState_valid_of_units K _ (fun c => (plateauState_valid_screen c).1),
    plateauState_valid_of_units K _ (fun c => (plateauState_valid_screen c).2.1),
    plateauState_valid_of_units K _ (fun c => (plateauState_valid_screen c).2.2)⟩

theorem plateauState0_bad_blocks :
    ¬ Function.Bijective (fun j : Fin 3 => (plateauState0 (0,j)).1) ∧
      ¬ Function.Bijective (fun j : Fin 3 => (plateauState0 (2,j)).1) := by decide

theorem plateau_middle_unchanged (q : PackState 3 3) (hr : packRainbow q)
    (hm : twoBlockMove plateauState0 q) : ∀ j : Fin 3, q (1,j)=plateauState0 (1,j) := by
  obtain ⟨a,b,h⟩ := hm
  have hz : (0:Fin 3)=a ∨ (0:Fin 3)=b := by
    by_contra hh
    have h0 : ∀ j : Fin 3, q (0,j)=plateauState0 (0,j) :=
      fun j => (h (0,j) (fun e => hh (Or.inl e)) (fun e => hh (Or.inr e))).symm
    have h0' : Function.Bijective (fun j : Fin 3 => (plateauState0 (0,j)).1) := by
      simpa only [h0] using hr 0
    exact plateauState0_bad_blocks.1 h0'
  have ht : (2:Fin 3)=a ∨ (2:Fin 3)=b := by
    by_contra hh
    have h2 : ∀ j : Fin 3, q (2,j)=plateauState0 (2,j) :=
      fun j => (h (2,j) (fun e => hh (Or.inl e)) (fun e => hh (Or.inr e))).symm
    have h2' : Function.Bijective (fun j : Fin 3 => (plateauState0 (2,j)).1) := by
      simpa only [h2] using hr 2
    exact plateauState0_bad_blocks.2 h2'
  have ha : (1:Fin 3)≠a := by
    intro he
    rcases hz with h0|h0 <;> rcases ht with h2|h2 <;> omega
  have hb : (1:Fin 3)≠b := by
    intro he
    rcases hz with h0|h0 <;> rcases ht with h2|h2 <;> omega
  intro j; exact (h (1,j) ha hb).symm

theorem plateau_middle_colour :
    ∀ r : Fin 3, (plateauState0 (1,r)).1=r := by decide

theorem plateau_middle_label :
    (plateauState0 (1,0)).2=2 ∧ (plateauState0 (1,1)).2=1 ∧
      (plateauState0 (1,2)).2=1 := by decide

/-- Actual plateau state: no single quadratic move decreases D from two,
over ANY field. This disproves strict one-step descent as a proof method
outside the Latin submodel, but does not refute the +2 law. -/
theorem plateau_no_strict_decrease (K : Type u) [Field K] (q : PackState 3 3)
    (h : packStep (plateauBases K) plateauState0 q) :
    2≤packDefect q := by
  by_contra hD
  have hr := packDefect_le_one_rainbow q (by omega)
  have hm := plateau_middle_unchanged q hr h.2.2
  let σ := packRowPermutation q hr
  have hσ : ∀ c : Fin 3, LinearIndependent K (fun r : Fin 3 => plateauBases K r (σ r c)) := by
    intro c
    have hc := (h.2.1 c).comp (packColourEquiv q hr c).symm (packColourEquiv q hr c).symm.injective
    change LinearIndependent K (fun r : Fin 3 =>
      plateauBases K (q (c,(packColourEquiv q hr c).symm r)).1
        (q (c,(packColourEquiv q hr c).symm r)).2) at hc
    have he : (fun r : Fin 3 => plateauBases K (q (c,(packColourEquiv q hr c).symm r)).1
        (q (c,(packColourEquiv q hr c).symm r)).2) =
        fun r => plateauBases K r (σ r c) := by
      funext r
      rw [packColourEquiv_label]
      change plateauBases K r (packLabel q hr r c)=plateauBases K r (packLabel q hr r c)
      rfl
    rwa [he] at hc
  have hfixed (r : Fin 3) : σ r 1 = (plateauState0 (1,r)).2 := by
    change (q (1,(packColourEquiv q hr 1).symm r)).2=_
    have he : (packColourEquiv q hr 1).symm r=r := by
      apply (packColourEquiv q hr 1).injective
      rw [Equiv.apply_symm_apply]
      change r=(q (1,r)).1
      rw [hm,plateau_middle_colour]
    rw [he,hm]
  exact plateau_fixed_middle_impossible K σ
    ((hfixed 0).trans plateau_middle_label.1)
    ((hfixed 1).trans plateau_middle_label.2.1)
    ((hfixed 2).trans plateau_middle_label.2.2) hσ

theorem plateau_repair_at_own_defect (K : Type u) [Field K] :
    Relation.ReflTransGen (defectStep (plateauBases K) 2) plateauState0 plateauState2 := by
  obtain ⟨h0,h1,h2⟩ := plateauState_valid K
  have ha : defectStep (plateauBases K) 2 plateauState0 plateauState1 :=
    ⟨⟨h0,h1,plateau_moves.1⟩,by decide,by decide⟩
  have hb : defectStep (plateauBases K) 2 plateauState1 plateauState2 :=
    ⟨⟨h1,h2,plateau_moves.2⟩,by decide,by decide⟩
  exact (Relation.ReflTransGen.single ha).tail hb

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open CampaignXXVII
open scoped BigOperators

/-- Slot normalization extends the frozen rank-three construction to every rank. -/
noncomputable def latinGeneralDirectionEquiv (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) (c : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ((latinValid_iff_directions K p).mp hv c))

noncomputable def latinGeneralSlotEquiv (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) : PackState n n where
  toFun x := (x.1,(latinGeneralDirectionEquiv K p hv x.1).symm x.2)
  invFun x := (x.1,latinGeneralDirectionEquiv K p hv x.1 x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

noncomputable def latinGeneralNormalize (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) : PackState n n :=
  (latinGeneralSlotEquiv K p hv).trans p

theorem latinGeneralNormalize_directions (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) (c j : Fin n) :
    (latinGeneralNormalize K p hv (c,j)).2=j := by
  change (latinGeneralDirectionEquiv K p hv c) ((latinGeneralDirectionEquiv K p hv c).symm j)=j
  exact Equiv.apply_symm_apply _ _

theorem latinGeneralNormalize_blocks (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) (c : Fin n) :
    packBlock p c=packBlock (latinGeneralNormalize K p hv) c := by
  apply (packBlock_eq_iff _ _ _).mpr
  intro j
  simp [latinGeneralNormalize,latinGeneralSlotEquiv]

theorem latinGeneralNormalize_valid (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) :
    packValid (latinBases K n) (latinGeneralNormalize K p hv) := by
  apply (latinValid_iff_directions K _).mpr
  intro c i j h
  simpa only [latinGeneralNormalize_directions K p hv] using h

theorem latinGeneralNormalize_path (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) :
    Relation.ReflTransGen (defectStep (latinBases K n) (packDefect p))
      p (latinGeneralNormalize K p hv) :=
  packBlock_equal_defect_path (latinBases K n) p _ hv
    (latinGeneralNormalize_valid K p hv) (latinGeneralNormalize_blocks K p hv) le_rfl

/-- Any chosen set of directions can be reassigned between two blocks in a
single genuine quadratic move, leaving all direction labels unchanged. -/
def latinDirectionSwaps {n : ℕ} (A B : Fin n) (S : Finset (Fin n)) : PackState n n where
  toFun x := (if x.2 ∈ S then Equiv.swap A B x.1 else x.1,x.2)
  invFun x := (if x.2 ∈ S then Equiv.swap A B x.1 else x.1,x.2)
  left_inv := by intro ⟨c,j⟩; by_cases h : j∈S <;> simp [h]
  right_inv := by intro ⟨c,j⟩; by_cases h : j∈S <;> simp [h]

def latinSwapDirections {n : ℕ} (p : PackState n n) (A B : Fin n)
    (S : Finset (Fin n)) : PackState n n :=
  (latinDirectionSwaps A B S).trans p

theorem latinSwapDirections_valid (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hn : ∀ c j, (p (c,j)).2=j) (A B : Fin n) (S : Finset (Fin n)) :
    packValid (latinBases K n) (latinSwapDirections p A B S) := by
  apply (latinValid_iff_directions K _).mpr
  intro c i j h
  change (p (if i ∈ S then Equiv.swap A B c else c,i)).2 =
    (p (if j ∈ S then Equiv.swap A B c else c,j)).2 at h
  simpa only [hn] using h

theorem latinSwapDirections_move {n : ℕ} (p : PackState n n) (A B : Fin n)
    (S : Finset (Fin n)) : twoBlockMove p (latinSwapDirections p A B S) := by
  refine ⟨A,B,?_⟩
  intro ⟨c,j⟩ ha hb
  change c ≠ A at ha
  change c ≠ B at hb
  simp [latinSwapDirections,latinDirectionSwaps,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem latinSwapDirections_step (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hn : ∀ c j, (p (c,j)).2=j) (A B : Fin n) (S : Finset (Fin n)) :
    packStep (latinBases K n) p (latinSwapDirections p A B S) := by
  refine ⟨?_,latinSwapDirections_valid K p hn A B S,latinSwapDirections_move p A B S⟩
  apply (latinValid_iff_directions K _).mpr
  intro c i j h
  simpa only [hn] using h

/-- Counting parallel directed edges uses the actual finite index set of
directions; no simplification to a simple graph is made. -/
noncomputable def latinFiberCount {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (x : α) : ℕ :=
  (Finset.univ.filter fun i => f i=x).card

def latinDirectedEdge {ι α : Type*} (f g : ι → α) (x y : α) : Prop :=
  ∃ i, f i=x ∧ g i=y

/-- Reachability cut inequality with multiplicities. An excess exit count
must reach a vertex with an excess entrance count. -/
theorem latin_reaches_negative_divergence {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (f g : ι → α) (x : α)
    (hx : latinFiberCount g x < latinFiberCount f x) :
    ∃ y, Relation.ReflTransGen (latinDirectedEdge f g) x y ∧
      latinFiberCount f y < latinFiberCount g y := by
  classical
  let R : Finset α := Finset.univ.filter (Relation.ReflTransGen (latinDirectedEdge f g) x)
  have hxR : x∈R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
  have hsub : (Finset.univ.filter fun i => f i∈R) ⊆
      (Finset.univ.filter fun i => g i∈R) := by
    intro i hi
    have hr : Relation.ReflTransGen (latinDirectedEdge f g) x (f i) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
    have hg := hr.tail (show latinDirectedEdge f g (f i) (g i) from ⟨i,rfl,rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩
  have hcut : ∑ y∈R, latinFiberCount f y ≤ ∑ y∈R, latinFiberCount g y := by
    unfold latinFiberCount
    rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_le_card hsub
  by_contra! h
  have hle (y : α) (hy : y∈R) : latinFiberCount g y ≤ latinFiberCount f y :=
    h y (Finset.mem_filter.mp hy).2
  have hstrict : ∑ y∈R, latinFiberCount g y < ∑ y∈R, latinFiberCount f y :=
    Finset.sum_lt_sum hle ⟨x,hxR,hx⟩
  exact (not_lt_of_ge hcut) hstrict

def latinIndicator {α : Type*} [DecidableEq α] (x y : α) : ℤ :=
  if x=y then 1 else 0

def latinSubsetFlow {ι α : Type*} [DecidableEq α] (f g : ι → α)
    (S : Finset ι) (z : α) : ℤ :=
  ∑ i∈S, (latinIndicator (f i) z-latinIndicator (g i) z)

theorem latin_path_subset_flow {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (f g : ι → α) {x y : α}
    (h : Relation.ReflTransGen (latinDirectedEdge f g) x y) :
    ∃ S : Finset ι, ∀ z, latinSubsetFlow f g S z =
      latinIndicator x z-latinIndicator y z := by
  classical
  have H : ∃ R : Finset α, x∈R ∧ y∈R ∧
      ∀ v∈R, ∃ S : Finset ι,
        (∀ i∈S, f i∈R ∧ g i∈R) ∧
        ∀ z, latinSubsetFlow f g S z = latinIndicator x z-latinIndicator v z := by
    induction h with
    | refl =>
      refine ⟨{x},by simp,by simp,?_⟩
      intro v hv
      have hvx : v=x := Finset.mem_singleton.mp hv
      subst v
      exact ⟨∅,by simp,by simp [latinSubsetFlow]⟩
    | @tail v w _ hw ih =>
      obtain ⟨R,hxR,hvR,hR⟩ := ih
      obtain ⟨i,hi,hj⟩ := hw
      by_cases hwR : w∈R
      · exact ⟨R,hxR,hwR,hR⟩
      · refine ⟨insert w R,Finset.mem_insert_of_mem hxR,Finset.mem_insert_self _ _,?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · obtain ⟨S,hS,hflow⟩ := hR v hvR
          have hnot : i∉S := by
            intro hm
            exact hwR (hj ▸ (hS i hm).2)
          refine ⟨insert i S,?_,?_⟩
          · intro j hj'
            rcases Finset.mem_insert.mp hj' with rfl | hj'
            · rw [hi,hj]
              exact ⟨Finset.mem_insert_of_mem hvR,Finset.mem_insert_self _ _⟩
            · exact ⟨Finset.mem_insert_of_mem (hS j hj').1,
                Finset.mem_insert_of_mem (hS j hj').2⟩
          · intro z
            rw [latinSubsetFlow,Finset.sum_insert hnot,hi,hj,← latinSubsetFlow,hflow]
            ring
        · obtain ⟨S,hS,hflow⟩ := hR u hu
          exact ⟨S,fun i hi' => ⟨Finset.mem_insert_of_mem (hS i hi').1,
            Finset.mem_insert_of_mem (hS i hi').2⟩,hflow⟩
  obtain ⟨R,_,hyR,hR⟩ := H
  obtain ⟨S,_,hS⟩ := hR y hyR
  exact ⟨S,hS⟩

theorem latinFiberCount_eq_sum {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (x : α) :
    (latinFiberCount f x : ℤ) = ∑ i, latinIndicator (f i) x := by
  simp [latinFiberCount,latinIndicator,Finset.sum_boole]

noncomputable def latinRowCount {n : ℕ} (p : PackState n n) (r c : Fin n) : ℕ :=
  latinFiberCount (fun j : Fin n => (p (r,j)).1) c

theorem latinSwapDirections_count_A {n : ℕ} (p : PackState n n) (A B : Fin n)
    (S : Finset (Fin n)) (x : Fin n) :
    (latinRowCount (latinSwapDirections p A B S) A x : ℤ) =
      (latinRowCount p A x : ℤ) -
      latinSubsetFlow (fun j : Fin n => (p (A,j)).1) (fun j : Fin n => (p (B,j)).1) S x := by
  classical
  simp only [latinRowCount,latinFiberCount_eq_sum,latinSubsetFlow]
  have hS : (∑ j ∈ S, (latinIndicator (p (A,j)).1 x-latinIndicator (p (B,j)).1 x)) =
      ∑ j : Fin n, if j∈S then
        latinIndicator (p (A,j)).1 x-latinIndicator (p (B,j)).1 x else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hS,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j∈S <;> simp [latinSwapDirections,latinDirectionSwaps,hj]

theorem latinSwapDirections_count_B {n : ℕ} (p : PackState n n) (A B : Fin n)
    (S : Finset (Fin n)) (x : Fin n) :
    (latinRowCount (latinSwapDirections p A B S) B x : ℤ) =
      (latinRowCount p B x : ℤ) +
      latinSubsetFlow (fun j : Fin n => (p (A,j)).1) (fun j : Fin n => (p (B,j)).1) S x := by
  classical
  simp only [latinRowCount,latinFiberCount_eq_sum,latinSubsetFlow]
  have hS : (∑ j ∈ S, (latinIndicator (p (A,j)).1 x-latinIndicator (p (B,j)).1 x)) =
      ∑ j : Fin n, if j∈S then
        latinIndicator (p (A,j)).1 x-latinIndicator (p (B,j)).1 x else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hS,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j∈S <;> simp [latinSwapDirections,latinDirectionSwaps,hj]

theorem latinSwapDirections_count_other {n : ℕ} (p : PackState n n) (A B r : Fin n)
    (S : Finset (Fin n)) (x : Fin n) (ha : r≠A) (hb : r≠B) :
    latinRowCount (latinSwapDirections p A B S) r x = latinRowCount p r x := by
  simp only [latinRowCount,latinFiberCount]
  congr 1
  apply Finset.filter_congr
  intro j _
  simp [latinSwapDirections,latinDirectionSwaps,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem latinRowCount_pos_iff {n : ℕ} (p : PackState n n) (r x : Fin n) :
    0 < latinRowCount p r x ↔ x∈packColours p r := by
  classical
  simp [latinRowCount,latinFiberCount,Finset.card_pos,Finset.Nonempty,packColours]

theorem latinRowCount_total {n : ℕ} (p : PackState n n)
    (hn : ∀ r j, (p (r,j)).2=j) (x : Fin n) :
    ∑ r, latinRowCount p r x = n := by
  classical
  suffices h : (∑ r, (latinRowCount p r x : ℤ)) = (n : ℤ) by exact_mod_cast h
  simp_rw [latinRowCount,latinFiberCount_eq_sum]
  rw [Finset.sum_comm]
  have h (j : Fin n) : ∑ r : Fin n, latinIndicator (p (r,j)).1 x = 1 := by
    have hi : Function.Injective (fun r : Fin n => (p (r,j)).1) := by
      intro r t hrt
      exact congrArg Prod.fst (p.injective (Prod.ext hrt ((hn r j).trans (hn t j).symm)))
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
    calc
      _ = ∑ r : Fin n, latinIndicator r x := by
        apply Fintype.sum_equiv e
        intro r
        rfl
      _ = 1 := by simp [latinIndicator]
  simp_rw [h]
  simp

theorem latinDefect_as_missing {n : ℕ} (p : PackState n n) :
    packDefect p = ∑ r : Fin n, ∑ x : Fin n, if latinRowCount p r x=0 then 1 else 0 := by
  classical
  unfold packDefect
  apply Finset.sum_congr rfl
  intro r _
  have h : (Finset.univ.filter fun x => latinRowCount p r x = 0) =
      Finset.univ \ packColours p r := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    rw [← latinRowCount_pos_iff]
    omega
  rw [Finset.sum_boole, h,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

theorem latin_missing_implies_duplicate {n : ℕ} (p : PackState n n)
    (hn : ∀ r j, (p (r,j)).2=j) (B x : Fin n)
    (hB : latinRowCount p B x=0) :
    ∃ A : Fin n, 1 < latinRowCount p A x := by
  classical
  by_contra! h
  have hlt : ∑ A : Fin n, latinRowCount p A x < ∑ A : Fin n, 1 :=
    Finset.sum_lt_sum (fun A _ => h A) ⟨B,Finset.mem_univ _,by omega⟩
  rw [latinRowCount_total p hn] at hlt
  simp at hlt

theorem latin_path_flip_defect_lt {n : ℕ} (p : PackState n n) (A B x y : Fin n)
    (hAB : A≠B) (hxy : x≠y)
    (hA : 1 < latinRowCount p A x) (hB : latinRowCount p B x=0)
    (hy : latinRowCount p A y < latinRowCount p B y)
    (S : Finset (Fin n))
    (hflow : ∀ z, latinSubsetFlow (fun j : Fin n => (p (A,j)).1)
      (fun j : Fin n => (p (B,j)).1) S z = latinIndicator x z-latinIndicator y z) :
    packDefect (latinSwapDirections p A B S) < packDefect p := by
  classical
  let q := latinSwapDirections p A B S
  let m := fun (p : PackState n n) (r z : Fin n) =>
    if latinRowCount p r z=0 then (1:ℕ) else 0
  have ha z : (latinRowCount q A z : ℤ) =
      (latinRowCount p A z : ℤ) - latinIndicator x z + latinIndicator y z := by
    have e := latinSwapDirections_count_A p A B S z
    rw [hflow] at e
    change _ = _ - (latinIndicator x z-latinIndicator y z) at e
    dsimp [q]
    linarith
  have hb z : (latinRowCount q B z : ℤ) =
      (latinRowCount p B z : ℤ) + latinIndicator x z - latinIndicator y z := by
    have e := latinSwapDirections_count_B p A B S z
    rw [hflow] at e
    change _ = _ + (latinIndicator x z-latinIndicator y z) at e
    dsimp [q]
    linarith
  have hother (r z : Fin n) (hrA : r≠A) (hrB : r≠B) : m q r z=m p r z := by
    dsimp [m,q]
    rw [latinSwapDirections_count_other p A B r S z hrA hrB]
  have hpair_x : m q A x + m q B x < m p A x + m p B x := by
    have hax := ha x
    have hbx := hb x
    simp [latinIndicator,Ne.symm hxy] at hax hbx
    have hqA : latinRowCount q A x ≠ 0 := by omega
    have hqB : latinRowCount q B x ≠ 0 := by omega
    simp [m,hqA,hqB,hB,show latinRowCount p A x≠0 by omega]
  have hpair_y : m q A y + m q B y ≤ m p A y + m p B y := by
    have hay := ha y
    have hby := hb y
    simp [latinIndicator,hxy] at hay hby
    have hqa : latinRowCount q A y ≠ 0 := by omega
    by_cases hqb : latinRowCount q B y=0
    · have hpa : latinRowCount p A y=0 := by omega
      have hpb : latinRowCount p B y≠0 := by omega
      simp [m,hqa,hqb,hpa,hpb]
    · simp [m,hqa,hqb]
  have hpair (z : Fin n) : m q A z + m q B z ≤ m p A z + m p B z := by
    by_cases hz : z=x
    · subst z; exact hpair_x.le
    by_cases hz' : z=y
    · subst z; exact hpair_y
    have haz := ha z
    have hbz := hb z
    simp [latinIndicator,Ne.symm hz,Ne.symm hz'] at haz hbz
    simp [m,haz,hbz]
  let T : Finset (Fin n) := {A,B}
  have hsum (s : PackState n n) (z : Fin n) :
      ∑ r, m s r z = (m s A z+m s B z) + ∑ r∈Finset.univ\T, m s r z := by
    have h := Finset.sum_sdiff (s₁:=T) (s₂:=Finset.univ)
      (f:=fun r => m s r z) (Finset.subset_univ T)
    rw [show (∑ r∈T,m s r z)=m s A z+m s B z by simp [T,hAB]] at h
    omega
  have hremain z : ∑ r∈Finset.univ\T,m q r z = ∑ r∈Finset.univ\T,m p r z := by
    apply Finset.sum_congr rfl
    intro r hr
    have hm : r∉T := (Finset.mem_sdiff.mp hr).2
    have hm' : r≠A ∧ r≠B := by simpa [T] using hm
    exact hother r z hm'.1 hm'.2
  have hzle z : ∑ r,m q r z ≤ ∑ r,m p r z := by
    rw [hsum,hsum,hremain]
    exact Nat.add_le_add_right (hpair z) _
  have hzlt : ∑ r,m q r x < ∑ r,m p r x := by
    rw [hsum,hsum,hremain]
    exact Nat.add_lt_add_right hpair_x _
  rw [latinDefect_as_missing,latinDefect_as_missing]
  change ∑ r, ∑ z,m q r z < ∑ r, ∑ z,m p r z
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun r z => m p r z)]
  exact Finset.sum_lt_sum (fun z _ => hzle z) ⟨x,Finset.mem_univ _,hzlt⟩

theorem latin_defect_strict_descent_normalized (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hn : ∀ c j, (p (c,j)).2=j) (hD : 0<packDefect p) :
    ∃ q : PackState n n, packStep (latinBases K n) p q ∧
      (∀ c j, (q (c,j)).2=j) ∧ packDefect q < packDefect p := by
  classical
  have hm : ∃ B x : Fin n, latinRowCount p B x=0 := by
    by_contra! h
    rw [latinDefect_as_missing] at hD
    simp [h] at hD
  obtain ⟨B,x,hB⟩ := hm
  obtain ⟨A,hA⟩ := latin_missing_implies_duplicate p hn B x hB
  have hAB : A≠B := by
    intro h
    subst A
    omega
  let f := fun j : Fin n => (p (A,j)).1
  let g := fun j : Fin n => (p (B,j)).1
  have hdiv : latinFiberCount g x < latinFiberCount f x := by
    change latinRowCount p B x < latinRowCount p A x
    omega
  obtain ⟨y,hy,hdiv'⟩ := latin_reaches_negative_divergence f g x hdiv
  have hxy : x≠y := by intro h; subst y; omega
  obtain ⟨S,hS⟩ := latin_path_subset_flow f g hy
  refine ⟨latinSwapDirections p A B S,latinSwapDirections_step K p hn A B S,?_,?_⟩
  · intro c j
    change (p (if j∈S then Equiv.swap A B c else c,j)).2=j
    exact hn _ _
  · exact latin_path_flip_defect_lt p A B x y hAB hxy hA hB hdiv' S hS

theorem latin_monotone_normalized_path (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hn : ∀ c j, (p (c,j)).2=j) :
    ∃ z : PackState n n, packValid (latinBases K n) z ∧ packRainbow z ∧
      Relation.ReflTransGen (defectStep (latinBases K n) (packDefect p)) p z := by
  induction hD : packDefect p using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hd : d=0
    · refine ⟨p,?_,(packDefect_zero_iff p).mp (hD.trans hd),Relation.ReflTransGen.refl⟩
      exact (latinValid_iff_directions K p).mpr (fun c i j h =>
        by simpa only [hn] using h)
    · obtain ⟨q,hs,hqn,hlt⟩ := latin_defect_strict_descent_normalized K p hn (by omega)
      obtain ⟨z,hv,hr,hpath⟩ := ih (packDefect q) (by omega) q hqn rfl
      refine ⟨z,hv,hr,?_⟩
      rw [← hD]
      exact (Relation.ReflTransGen.single (show defectStep (latinBases K n)
        (packDefect p) p q from ⟨hs,le_rfl,hlt.le⟩)).trans (defectPath_mono hpath hlt.le)

theorem latin_allRank_monotone_descent (K : Type*) [Field K] {n : ℕ}
    (p : PackState n n) (hv : packValid (latinBases K n) p) :
    ∃ z : PackState n n, packValid (latinBases K n) z ∧ packRainbow z ∧
      Relation.ReflTransGen (defectStep (latinBases K n) (packDefect p)) p z := by
  let q := latinGeneralNormalize K p hv
  have he : packDefect p=packDefect q :=
    packBlock_equal_defect p q (latinGeneralNormalize_blocks K p hv)
  obtain ⟨z,hz,hr,hpath⟩ := latin_monotone_normalized_path K q
    (latinGeneralNormalize_directions K p hv)
  rw [← he] at hpath
  exact ⟨z,hz,hr,(latinGeneralNormalize_path K p hv).trans hpath⟩

/-- The remaining identical-basis obstruction is exactly connectivity of
zero-defect endpoints through the level-two subgraph. Monotone descent has
no extra allowance. This lemma does not assume the external JM theorem. -/
theorem latin_common_root_from_rainbows (K : Type*) [Field K] (n : ℕ)
    (h : ∀ p q : PackState n n, packValid (latinBases K n) p →
      packValid (latinBases K n) q → packRainbow p → packRainbow q →
        Relation.ReflTransGen (defectStep (latinBases K n) 2) p q) :
    ∃ z : PackState n n, packValid (latinBases K n) z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid (latinBases K n) p →
        Relation.ReflTransGen (defectStep (latinBases K n) (packDefect p+2)) p z := by
  obtain ⟨z,hz,hrz,_⟩ := latin_allRank_monotone_descent K
    (Equiv.refl (Fin n × Fin n)) (packIdentity_valid (latinBases K n))
  refine ⟨z,hz,hrz,?_⟩
  intro p hp
  obtain ⟨w,hw,hrw,hp'⟩ := latin_allRank_monotone_descent K p hp
  exact (defectPath_mono hp' (by omega)).trans
    (defectPath_mono (h w z hw hz hrw hrz) (by omega))

theorem latin_common_root_max_from_rainbows (K : Type*) [Field K] (n : ℕ)
    (h : ∀ p q : PackState n n, packValid (latinBases K n) p →
      packValid (latinBases K n) q → packRainbow p → packRainbow q →
        Relation.ReflTransGen (defectStep (latinBases K n) 2) p q) :
    ∃ z : PackState n n, packValid (latinBases K n) z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid (latinBases K n) p →
        Relation.ReflTransGen (defectStep (latinBases K n) (max (packDefect p) 2)) p z := by
  obtain ⟨z,hz,hrz,_⟩ := latin_allRank_monotone_descent K
    (Equiv.refl (Fin n × Fin n)) (packIdentity_valid (latinBases K n))
  refine ⟨z,hz,hrz,?_⟩
  intro p hp
  obtain ⟨w,hw,hrw,hp'⟩ := latin_allRank_monotone_descent K p hp
  exact (defectPath_mono hp' (le_max_left _ _)).trans
    (defectPath_mono (h w z hw hz hrw hrz) (le_max_right _ _))

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open CampaignXXVII
open scoped BigOperators

/-- A repaired grid of one improper cell: row r has a missing positive
symbol x and one duplicate negative symbol d, and auxiliary row s has
the opposite pair. All other row multiplicities remain exactly one. -/
def LatinRepairProfile {n : ℕ} (p : PackState n n)
    (r s c x y d : Fin n) : Prop :=
  r≠s ∧ x≠y ∧ x≠d ∧ y≠d ∧
  (p (r,c)).1=y ∧ (p (s,c)).1=x ∧
  (∀ z, latinRowCount p r z=if z=x then 0 else if z=d then 2 else 1) ∧
  (∀ z, latinRowCount p s z=if z=d then 0 else if z=x then 2 else 1) ∧
  (∀ t, t≠r → t≠s → ∀ z, latinRowCount p t z=1)

theorem latinRepairProfile_defect {n : ℕ} {p : PackState n n} {r s c x y d : Fin n}
    (h : LatinRepairProfile p r s c x y d) : packDefect p=2 := by
  classical
  obtain ⟨hrs,hxy,hxd,hyd,_,_,hr,hs,ho⟩ := h
  rw [latinDefect_as_missing]
  have hcounts (t : Fin n) : (∑ z : Fin n, if latinRowCount p t z=0 then 1 else 0)
      = (if t=r then 1 else if t=s then 1 else 0) := by
    by_cases htr : t=r
    · subst t
      have h (z : Fin n) :
          (if latinRowCount p r z=0 then (1:ℕ) else 0) =
            (if z=x then 1 else 0) := by
        rw [hr]
        by_cases hz : z=x <;> by_cases hd : z=d <;> simp [hz,hd]
      simp_rw [h]
      simp
    by_cases hts : t=s
    · subst t
      have h (z : Fin n) :
          (if latinRowCount p s z=0 then (1:ℕ) else 0) =
            (if z=d then 1 else 0) := by
        rw [hs]
        by_cases hz : z=x <;> by_cases hd : z=d <;> simp [hz,hd]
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

theorem latinRepairProfile_swap_positive {n : ℕ} {p : PackState n n} {r s c x y d : Fin n}
    (h : LatinRepairProfile p r s c x y d) :
    LatinRepairProfile (latinSwapDirections p r s {c}) r s c y x d := by
  classical
  obtain ⟨hrs,hxy,hxd,hyd,hpc,hsc,hr,hs,ho⟩ := h
  refine ⟨hrs,hxy.symm,hyd,hxd,?_,?_,?_,?_,?_⟩
  · simp [latinSwapDirections,latinDirectionSwaps,hsc]
  · simp [latinSwapDirections,latinDirectionSwaps,hpc]
  · intro z
    have he := latinSwapDirections_count_A p r s {c} z
    rw [latinSubsetFlow,Finset.sum_singleton,hpc,hsc,hr] at he
    by_cases hx : z=x
    · subst z
      simp [latinIndicator,hxy,hxd,Ne.symm hxy] at he ⊢
      omega
    by_cases hy : z=y
    · subst z
      simp [latinIndicator,hxy,hyd,Ne.symm hxy] at he ⊢
      omega
    by_cases hd : z=d
    · subst z
      simp [latinIndicator,hxd,hyd,Ne.symm hxd,Ne.symm hyd] at he ⊢
      omega
    · simp [latinIndicator,hx,hy,hd,Ne.symm hx,Ne.symm hy] at he ⊢
      omega
  · intro z
    have he := latinSwapDirections_count_B p r s {c} z
    rw [latinSubsetFlow,Finset.sum_singleton,hpc,hsc,hs] at he
    by_cases hx : z=x
    · subst z
      simp [latinIndicator,hxy,hxd,Ne.symm hxy] at he ⊢
      omega
    by_cases hy : z=y
    · subst z
      simp [latinIndicator,hxy,hyd,Ne.symm hxy] at he ⊢
      omega
    by_cases hd : z=d
    · subst z
      simp [latinIndicator,hxd,hyd] at he ⊢
      omega
    · simp [latinIndicator,hx,hy,hd,Ne.symm hx,Ne.symm hy] at he ⊢
      omega
  · intro t htR htS z
    rw [latinSwapDirections_count_other p r s t {c} z htR htS]
    exact ho t htR htS z

theorem latinRepairProfile_swap_auxiliary {n : ℕ} {p : PackState n n} {r s c x y d t : Fin n}
    (h : LatinRepairProfile p r s c x y d)
    (htr : t≠r) (hts : t≠s) (htc : (p (t,c)).1=d) :
    LatinRepairProfile (latinSwapDirections p s t {c}) r t c x y d := by
  classical
  obtain ⟨hrs,hxy,hxd,hyd,hpc,hsc,hr,hs,ho⟩ := h
  refine ⟨htr.symm,hxy,hxd,hyd,?_,?_,?_,?_,?_⟩
  · simp [latinSwapDirections,latinDirectionSwaps,
      Equiv.swap_apply_of_ne_of_ne hrs htr.symm,hpc]
  · simp [latinSwapDirections,latinDirectionSwaps,hsc]
  · intro z
    rw [latinSwapDirections_count_other p s t r {c} z hrs htr.symm,hr]
  · intro z
    have he := latinSwapDirections_count_B p s t {c} z
    rw [latinSubsetFlow,Finset.sum_singleton,hsc,htc,ho t htr hts] at he
    by_cases hx : z=x <;> by_cases hd : z=d <;> simp_all [latinIndicator] <;> omega
  · intro q hqr hqt z
    by_cases hqs : q=s
    · subst q
      have he := latinSwapDirections_count_A p s t {c} z
      rw [latinSubsetFlow,Finset.sum_singleton,hsc,htc,hs] at he
      by_cases hx : z=x <;> by_cases hd : z=d <;> simp_all [latinIndicator] <;> omega
    · rw [latinSwapDirections_count_other p s t q {c} z hqs hqt]
      exact ho q hqr hqs z

theorem latinRepairProfile_swap_positive_step (K : Type*) [Field K] {n : ℕ}
    {p : PackState n n} {r s c x y d : Fin n}
    (hn : ∀ a j, (p (a,j)).2=j) (h : LatinRepairProfile p r s c x y d) :
    defectStep (latinBases K n) 2 p (latinSwapDirections p r s {c}) :=
  ⟨latinSwapDirections_step K p hn r s {c},
    (latinRepairProfile_defect h).le,
    (latinRepairProfile_defect (latinRepairProfile_swap_positive h)).le⟩

theorem latinRepairProfile_swap_auxiliary_step (K : Type*) [Field K] {n : ℕ}
    {p : PackState n n} {r s c x y d t : Fin n}
    (hn : ∀ a j, (p (a,j)).2=j) (h : LatinRepairProfile p r s c x y d)
    (htr : t≠r) (hts : t≠s) (htc : (p (t,c)).1=d) :
    defectStep (latinBases K n) 2 p (latinSwapDirections p s t {c}) :=
  ⟨latinSwapDirections_step K p hn s t {c},
    (latinRepairProfile_defect h).le,
    (latinRepairProfile_defect (latinRepairProfile_swap_auxiliary h htr hts htc)).le⟩

/-- The same repaired grid represents the new improper cell after a
standard cube move whose opposite corner contains a distinct symbol e.
No new defect or prohibited intermediate packing is needed. -/
theorem latinRepairProfile_cube_relocate {n : ℕ}
    {p : PackState n n} {r s c x y d j e : Fin n}
    (h : LatinRepairProfile p r s c x y d)
    (hrj : (p (r,j)).1=d) (hsj : (p (s,j)).1=e) (hex : e≠x) :
    LatinRepairProfile p s r j d e x := by
  obtain ⟨hrs,hxy,hxd,hyd,hpc,hsc,hr,hs,ho⟩ := h
  have hed : e≠d := by
    intro he
    rw [he] at hsj
    have hp : d∈packColours p s := by
      unfold packColours
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hsj⟩
    have hpos := (latinRowCount_pos_iff p s d).mpr hp
    rw [hs] at hpos
    simp at hpos
  exact ⟨hrs.symm,hed.symm,hxd.symm,hex,hsj,hrj,hs,hr,
    fun t htS htR z => ho t htR htS z⟩

/-- If the opposite corner instead contains x, the cube move exits the
improper sector. A single actual direction swap repairs both defects. -/
theorem latinRepairProfile_cube_finish {n : ℕ}
    {p : PackState n n} {r s c x y d j : Fin n}
    (h : LatinRepairProfile p r s c x y d)
    (hrj : (p (r,j)).1=d) (hsj : (p (s,j)).1=x) :
    packDefect (latinSwapDirections p r s {j}) = 0 := by
  classical
  obtain ⟨hrs,hxy,hxd,hyd,hpc,hsc,hr,hs,ho⟩ := h
  have hcount (t z : Fin n) : latinRowCount (latinSwapDirections p r s {j}) t z=1 := by
    by_cases ht : t=r
    · subst t
      have he := latinSwapDirections_count_A p r s {j} z
      rw [latinSubsetFlow,Finset.sum_singleton,hrj,hsj,hr] at he
      by_cases hx : z=x <;> by_cases hd : z=d <;> simp_all [latinIndicator] <;> omega
    by_cases ht' : t=s
    · subst t
      have he := latinSwapDirections_count_B p r s {j} z
      rw [latinSubsetFlow,Finset.sum_singleton,hrj,hsj,hs] at he
      by_cases hx : z=x <;> by_cases hd : z=d <;> simp_all [latinIndicator] <;> omega
    · rw [latinSwapDirections_count_other p r s t {j} z ht ht']
      exact ho t ht ht' z
  simp [latinDefect_as_missing,hcount]

theorem latinRepairProfile_cube_finish_step (K : Type*) [Field K] {n : ℕ}
    {p : PackState n n} {r s c x y d j : Fin n}
    (hn : ∀ a k, (p (a,k)).2=k) (h : LatinRepairProfile p r s c x y d)
    (hrj : (p (r,j)).1=d) (hsj : (p (s,j)).1=x) :
    defectStep (latinBases K n) 2 p (latinSwapDirections p r s {j}) :=
  ⟨latinSwapDirections_step K p hn r s {j}, (latinRepairProfile_defect h).le,
    (latinRepairProfile_cube_finish h hrj hsj).trans_le (Nat.zero_le _)⟩

/-- Opening an improper cube from a proper Latin packing: the first
column swap supplies the exact repaired representation of the opposite
corner. This calibrates the actual two-block edge, not an opaque graph. -/
theorem latinRepairProfile_cube_open {n : ℕ} {p : PackState n n}
    {r s c j x y e : Fin n}
    (hrs : r≠s) (hcj : c≠j) (hxy : x≠y) (hex : e≠x) (hey : e≠y)
    (hproper : ∀ a z, latinRowCount p a z=1)
    (hrc : (p (r,c)).1=y) (hsc : (p (s,c)).1=x)
    (hrj : (p (r,j)).1=x) (hsj : (p (s,j)).1=e) :
    LatinRepairProfile (latinSwapDirections p r s {c}) s r j x e y := by
  classical
  refine ⟨hrs.symm,hex.symm,hxy,hey,?_,?_,?_,?_,?_⟩
  · simp [latinSwapDirections,latinDirectionSwaps,Ne.symm hcj,hsj]
  · simp [latinSwapDirections,latinDirectionSwaps,Ne.symm hcj,hrj]
  · intro z
    have h := latinSwapDirections_count_B p r s {c} z
    rw [latinSubsetFlow,Finset.sum_singleton,hrc,hsc,hproper] at h
    by_cases hx : z=x <;> by_cases hy : z=y <;> simp_all [latinIndicator] <;> omega
  · intro z
    have h := latinSwapDirections_count_A p r s {c} z
    rw [latinSubsetFlow,Finset.sum_singleton,hrc,hsc,hproper] at h
    by_cases hx : z=x <;> by_cases hy : z=y <;> simp_all [latinIndicator] <;> omega
  · intro a ha hr z
    rw [latinSwapDirections_count_other p r s a {c} z hr ha,hproper]

theorem latinRepairProfile_cube_open_step (K : Type*) [Field K] {n : ℕ}
    {p : PackState n n} {r s c j x y e : Fin n}
    (hn : ∀ a k, (p (a,k)).2=k) (hrs : r≠s) (hcj : c≠j)
    (hxy : x≠y) (hex : e≠x) (hey : e≠y)
    (hproper : ∀ a z, latinRowCount p a z=1)
    (hrc : (p (r,c)).1=y) (hsc : (p (s,c)).1=x)
    (hrj : (p (r,j)).1=x) (hsj : (p (s,j)).1=e) :
    defectStep (latinBases K n) 2 p (latinSwapDirections p r s {c}) := by
  refine ⟨latinSwapDirections_step K p hn r s {c},?_,?_⟩
  · simp [latinDefect_as_missing,hproper]
  · exact (latinRepairProfile_defect (latinRepairProfile_cube_open hrs hcj hxy hex hey
      hproper hrc hsc hrj hsj)).le

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open NextRiemannChallenge.CampaignXXVII
universe u

def perm4Catalogue (i : Fin 24) : Equiv.Perm (Fin 4) :=
  if i=0 then Equiv.refl _ else
  if i=1 then (Equiv.swap 2 3) else
  if i=2 then (Equiv.swap 1 2) else
  if i=3 then ((Equiv.swap 1 2).trans (Equiv.swap 1 3)) else
  if i=4 then ((Equiv.swap 1 3).trans (Equiv.swap 2 1)) else
  if i=5 then (Equiv.swap 1 3) else
  if i=6 then (Equiv.swap 0 1) else
  if i=7 then ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) else
  if i=8 then ((Equiv.swap 0 1).trans (Equiv.swap 0 2)) else
  if i=9 then (((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)) else
  if i=10 then (((Equiv.swap 0 1).trans (Equiv.swap 0 3)).trans (Equiv.swap 2 0)) else
  if i=11 then ((Equiv.swap 0 1).trans (Equiv.swap 0 3)) else
  if i=12 then ((Equiv.swap 0 2).trans (Equiv.swap 1 0)) else
  if i=13 then (((Equiv.swap 0 2).trans (Equiv.swap 1 0)).trans (Equiv.swap 1 3)) else
  if i=14 then (Equiv.swap 0 2) else
  if i=15 then ((Equiv.swap 0 2).trans (Equiv.swap 0 3)) else
  if i=16 then ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) else
  if i=17 then (((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)) else
  if i=18 then (((Equiv.swap 0 3).trans (Equiv.swap 1 0)).trans (Equiv.swap 2 1)) else
  if i=19 then ((Equiv.swap 0 3).trans (Equiv.swap 1 0)) else
  if i=20 then ((Equiv.swap 0 3).trans (Equiv.swap 2 0)) else
  if i=21 then (Equiv.swap 0 3) else
  if i=22 then (((Equiv.swap 0 3).trans (Equiv.swap 1 2)).trans (Equiv.swap 1 0)) else
  ((Equiv.swap 0 3).trans (Equiv.swap 1 2))

theorem perm4Catalogue_complete : ∀ p : Equiv.Perm (Fin 4), ∃ i, perm4Catalogue i=p := by
  decide

def rank4Perm (a b c : Fin 24) (d : Fin 4) : Equiv.Perm (Fin 4) :=
  if d=0 then Equiv.refl _ else if d=1 then perm4Catalogue a
  else if d=2 then perm4Catalogue b else perm4Catalogue c

def rank4State (a b c : Fin 24) : PackState 4 4 where
  toFun x := (rank4Perm a b c x.2 x.1,x.2)
  invFun x := ((rank4Perm a b c x.2).symm x.1,x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def rank4Target : PackState 4 4 := rank4State 7 16 23

def rank4RainTripleTable : List (Fin 24 × Fin 24 × Fin 24) :=
[(7,16,23),(7,17,22),(7,22,17),(7,23,16),(9,16,18),(9,18,16),(10,13,23),(10,23,13),(13,10,23),(13,23,10),(16,7,23),(16,9,18),(16,18,9),(16,23,7),(17,7,22),(17,22,7),(18,9,16),(18,16,9),(22,7,17),(22,17,7),(23,7,16),(23,10,13),(23,13,10),(23,16,7)]
def rank4RainTriple (i : Fin 24) : Fin 24 × Fin 24 × Fin 24 :=
  rank4RainTripleTable.getD i.val (7,16,23)

def rank4RainState (i : Fin 24) : PackState 4 4 :=
  rank4State (rank4RainTriple i).1 (rank4RainTriple i).2.1 (rank4RainTriple i).2.2

def rank4RainParentTable : List (Fin 24) :=
[0, 0, 0, 1, 0, 3, 0, 3, 0, 3, 6, 10, 10, 7, 10, 13, 3, 0, 10, 13, 5, 20, 20, 4]
def rank4RainParent (i : Fin 24) : Fin 24 :=
  rank4RainParentTable.getD i.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rank4Rain_certificate : ∀ i : Fin 24,
    packDefect (rank4RainState i)=0 ∧
      (i=0 ∨ ((rank4RainParent i).val < i.val ∧
        twoBlockMove (rank4RainState i) (rank4RainState (rank4RainParent i)))) := by
  unfold twoBlockMove
  decide

theorem rank4State_valid (K : Type u) [Field K] (a b c : Fin 24) :
    packValid (latinBases K 4) (rank4State a b c) := by
  rw [latinValid_iff_directions]
  intro i
  exact Function.injective_id

theorem rank4RainState_rainbow (i : Fin 24) : packRainbow (rank4RainState i) :=
  (packDefect_zero_iff _).mp (rank4Rain_certificate i).1

theorem rank4RainState_valid (K : Type u) [Field K] (i : Fin 24) :
    packValid (latinBases K 4) (rank4RainState i) := rank4State_valid K _ _ _

theorem rank4Target_rainbow : packRainbow rank4Target := rank4RainState_rainbow 0

theorem rank4RainState_path (K : Type u) [Field K] (i : Fin 24) :
    Relation.ReflTransGen (defectStep (latinBases K 4) 0) (rank4RainState i) rank4Target := by
  have aux : ∀ N : ℕ, ∀ j : Fin 24, j.val=N →
      Relation.ReflTransGen (defectStep (latinBases K 4) 0) (rank4RainState j) rank4Target := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro j hj
      obtain ⟨hd,hroot⟩ := rank4Rain_certificate j
      rcases hroot with h | ⟨hlt,hm⟩
      · subst j; exact .refl
      · have he : defectStep (latinBases K 4) 0 (rank4RainState j)
            (rank4RainState (rank4RainParent j)) :=
          ⟨⟨rank4RainState_valid K j,rank4RainState_valid K _,hm⟩,
            hd.le,(rank4Rain_certificate _).1.le⟩
        exact (Relation.ReflTransGen.single he).trans (ih _ (hlt.trans_eq hj) _ rfl)
  exact aux _ i rfl

/- Only the first two nonidentity column permutations need be screened.
The remaining column of a normalized rainbow is forced row by row. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rank4_pair_coverage : ∀ a b : Fin 24,
    (∀ j : Fin 4, perm4Catalogue a j≠j ∧ perm4Catalogue b j≠j ∧
      perm4Catalogue a j≠perm4Catalogue b j) →
    ∃ i : Fin 24, (rank4RainTriple i).1=a ∧ (rank4RainTriple i).2.1=b := by
  intro a
  fin_cases a <;> decide

set_option maxRecDepth 10000 in
theorem rank4_fourth_color_unique : ∀ x y z a b : Fin 4,
    x≠y → x≠z → y≠z → a≠x → a≠y → a≠z → b≠x → b≠y → b≠z → a=b := by
  decide

theorem rank4State_distinct {a b c : Fin 24} (hr : packRainbow (rank4State a b c))
    (j d e : Fin 4) (he : d≠e) :
    rank4Perm a b c d j ≠ rank4Perm a b c e j := by
  intro h
  exact he ((hr j).1 h)

theorem rank4RainState_cover (a b c : Fin 24) (hr : packRainbow (rank4State a b c)) :
    ∃ i : Fin 24, rank4State a b c=rank4RainState i := by
  have hp : ∀ j : Fin 4, perm4Catalogue a j≠j ∧ perm4Catalogue b j≠j ∧
      perm4Catalogue a j≠perm4Catalogue b j := by
    intro j
    refine ⟨?_,?_,?_⟩
    · simpa [rank4Perm] using rank4State_distinct hr j 1 0 (by decide)
    · simpa [rank4Perm] using rank4State_distinct hr j 2 0 (by decide)
    · simpa [rank4Perm] using rank4State_distinct hr j 1 2 (by decide)
  obtain ⟨i,ha,hb⟩ := rank4_pair_coverage a b hp
  let c' := (rank4RainTriple i).2.2
  have hr' : packRainbow (rank4State a b c') := by
    have h := rank4RainState_rainbow i
    rw [rank4RainState,ha,hb] at h
    exact h
  have hc : ∀ j : Fin 4, perm4Catalogue c j=perm4Catalogue c' j := by
    intro j
    refine rank4_fourth_color_unique j (perm4Catalogue a j) (perm4Catalogue b j)
      (perm4Catalogue c j) (perm4Catalogue c' j) (hp j).1.symm (hp j).2.1.symm (hp j).2.2
      ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [rank4Perm] using rank4State_distinct hr j 3 0 (by decide)
    · simpa [rank4Perm] using rank4State_distinct hr j 3 1 (by decide)
    · simpa [rank4Perm] using rank4State_distinct hr j 3 2 (by decide)
    · simpa [rank4Perm] using rank4State_distinct hr' j 3 0 (by decide)
    · simpa [rank4Perm] using rank4State_distinct hr' j 3 1 (by decide)
    · simpa [rank4Perm] using rank4State_distinct hr' j 3 2 (by decide)
  refine ⟨i,?_⟩
  rw [rank4RainState,ha,hb]
  apply Equiv.ext
  rintro ⟨j,d⟩
  apply Prod.ext
  · fin_cases d <;> simp [rank4State,rank4Perm,hc j,c']
  · rfl
theorem rank4_normalized_surj (p : PackState 4 4)
    (hdir : ∀ c d : Fin 4, (p (c,d)).2=d)
    (hfirst : ∀ c : Fin 4, p (c,0)=(c,0)) :
    ∃ a b c : Fin 24, p=rank4State a b c := by
  let e (d : Fin 4) : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (fun c => (p (c,d)).1) (Finite.injective_iff_bijective.mp (by
      intro c c' h
      have he : p (c,d)=p (c',d) := Prod.ext h ((hdir c d).trans (hdir c' d).symm)
      exact congrArg Prod.fst (p.injective he)))
  obtain ⟨a,ha⟩ := perm4Catalogue_complete (e 1)
  obtain ⟨b,hb⟩ := perm4Catalogue_complete (e 2)
  obtain ⟨c,hc⟩ := perm4Catalogue_complete (e 3)
  refine ⟨a,b,c,?_⟩
  apply Equiv.ext
  rintro ⟨i,d⟩
  fin_cases d
  · exact hfirst i
  · apply Prod.ext
    · change (p (i,1)).1 = rank4Perm a b c 1 i
      simp [rank4Perm,ha,e]
    · exact hdir i 1
  · apply Prod.ext
    · change (p (i,2)).1 = rank4Perm a b c 2 i
      simp [rank4Perm,hb,e]
    · exact hdir i 2
  · apply Prod.ext
    · change (p (i,3)).1 = rank4Perm a b c 3 i
      simp [rank4Perm,hc,e]
    · exact hdir i 3

/-- Generic direction normalization is within-row slot relabeling, hence leaves
the exact defect and represented block sets invariant. -/
noncomputable def latinDirectionEquivN (K : Type u) [Field K] {n : ℕ} (p : PackState n n)
    (hv : packValid (latinBases K n) p) (c : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ((latinValid_iff_directions K p).mp hv c))

noncomputable def latinSlotEquivN (K : Type u) [Field K] {n : ℕ} (p : PackState n n)
    (hv : packValid (latinBases K n) p) : PackState n n where
  toFun x := (x.1,(latinDirectionEquivN K p hv x.1).symm x.2)
  invFun x := (x.1,latinDirectionEquivN K p hv x.1 x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

noncomputable def latinNormalizeN (K : Type u) [Field K] {n : ℕ} (p : PackState n n)
    (hv : packValid (latinBases K n) p) : PackState n n :=
  (latinSlotEquivN K p hv).trans p

theorem latinNormalizeN_directions (K : Type u) [Field K] {n : ℕ} (p : PackState n n)
    (hv : packValid (latinBases K n) p) (c j : Fin n) :
    (latinNormalizeN K p hv (c,j)).2=j := by
  change (latinDirectionEquivN K p hv c) ((latinDirectionEquivN K p hv c).symm j)=j
  exact Equiv.apply_symm_apply _ _

theorem latinNormalizeN_blocks (K : Type u) [Field K] {n : ℕ} (p : PackState n n)
    (hv : packValid (latinBases K n) p) (c : Fin n) :
    packBlock p c=packBlock (latinNormalizeN K p hv) c := by
  rw [packBlock_eq_iff]
  intro j
  simp [latinNormalizeN,latinSlotEquivN]

def rowPermuteState {n : ℕ} (p : PackState n n) (e : Equiv.Perm (Fin n)) : PackState n n :=
  (Equiv.prodCongr e (Equiv.refl (Fin n))).trans p

theorem rowPermuteState_defect {n : ℕ} (p : PackState n n) (e : Equiv.Perm (Fin n)) :
    packDefect (rowPermuteState p e)=packDefect p := by
  unfold packDefect
  exact Fintype.sum_equiv e _ _ (fun c => rfl)

theorem rowPermuteState_valid (K : Type u) [Field K] {n : ℕ}
    (p : PackState n n) (e : Equiv.Perm (Fin n)) (hp : packValid (latinBases K n) p) :
    packValid (latinBases K n) (rowPermuteState p e) :=
  fun c => hp (e c)

theorem rowPermuteState_path (K : Type u) [Field K] {n : ℕ}
    (p : PackState n n) (hp : packValid (latinBases K n) p) (e : Equiv.Perm (Fin n)) :
    Relation.ReflTransGen (defectStep (latinBases K n) (packDefect p)) p (rowPermuteState p e) := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one =>
    have he : rowPermuteState p 1=p := by apply Equiv.ext; intro x; rfl
    rw [he]
  | mul_swap e a b hab ih =>
    apply ih.tail
    refine ⟨⟨rowPermuteState_valid K p e hp,rowPermuteState_valid K p _ hp,?_⟩,?_,?_⟩
    · refine ⟨a,b,fun x ha hb => ?_⟩
      change p (e x.1,x.2)=p (e (Equiv.swap a b x.1),x.2)
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    · rw [rowPermuteState_defect]
    · rw [rowPermuteState_defect]


theorem latin_rankFour_rainbow_to_target (K : Type u) [Field K]
    (p : PackState 4 4) (hp : packValid (latinBases K 4) p) (hr : packRainbow p) :
    Relation.ReflTransGen (defectStep (latinBases K 4) 0) p rank4Target := by
  let q := latinNormalizeN K p hp
  have hqd : ∀ c d : Fin 4,(q (c,d)).2=d := latinNormalizeN_directions K p hp
  have hq : packValid (latinBases K 4) q := by
    rw [latinValid_iff_directions]
    intro c i j h
    simpa only [hqd] using h
  have hB := latinNormalizeN_blocks K p hp
  have hd0 : packDefect p=0 := (packDefect_zero_iff p).mpr hr
  have hpath := packBlock_equal_defect_path (latinBases K 4) p q hp hq hB hd0.le
  let e : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun i => (q (i,0)).1)
    (Finite.injective_iff_bijective.mp (by
      intro a b h
      exact congrArg Prod.fst (q.injective (Prod.ext h ((hqd a 0).trans (hqd b 0).symm)))))
  let q' := rowPermuteState q e.symm
  have hd : ∀ c d : Fin 4,(q' (c,d)).2=d := fun c d => hqd (e.symm c) d
  have hf : ∀ c : Fin 4,q' (c,0)=(c,0) := by
    intro c
    apply Prod.ext
    · change e (e.symm c)=c
      simp
    · exact hd c 0
  have hpath2 := rowPermuteState_path K q hq e.symm
  have hdef : packDefect q=0 := (packBlock_equal_defect p q hB).symm.trans hd0
  have hdef' : packDefect q'=0 := (rowPermuteState_defect q e.symm).trans hdef
  have hr' : packRainbow q' := (packDefect_zero_iff q').mp hdef'
  obtain ⟨a,b,c,hrepr⟩ := rank4_normalized_surj q' hd hf
  rw [hrepr] at hr'
  obtain ⟨i,hi⟩ := rank4RainState_cover a b c hr'
  have hpath3 : Relation.ReflTransGen (defectStep (latinBases K 4) 0) q' rank4Target := by
    rw [hrepr,hi]
    exact rank4RainState_path K i
  exact hpath.trans ((hdef ▸ hpath2).trans hpath3)

theorem latin_rankFour_rainbows_connected_zero (K : Type u) [Field K]
    (p q : PackState 4 4) (hp : packValid (latinBases K 4) p)
    (hq : packValid (latinBases K 4) q) (hrp : packRainbow p) (hrq : packRainbow q) :
    Relation.ReflTransGen (defectStep (latinBases K 4) 0) p q :=
  (latin_rankFour_rainbow_to_target K p hp hrp).trans
    (defectPath_reverse (latin_rankFour_rainbow_to_target K q hq hrq))

/-- The finite endpoint certificate combines with any monotone-to-rainbow
descent law; no 331,776-state graph materialization is necessary. -/
theorem latin_rankFour_zeroExcessNormalForm_of_descent (K : Type u) [Field K]
    (descent : ∀ p : PackState 4 4, packValid (latinBases K 4) p →
      ∃ z : PackState 4 4, packValid (latinBases K 4) z ∧ packRainbow z ∧
        Relation.ReflTransGen (defectStep (latinBases K 4) (packDefect p)) p z) :
    ∃ z : PackState 4 4, packValid (latinBases K 4) z ∧ packRainbow z ∧
      ∀ p : PackState 4 4, packValid (latinBases K 4) p →
        Relation.ReflTransGen (defectStep (latinBases K 4) (packDefect p)) p z := by
  refine ⟨rank4Target,rank4State_valid K _ _ _,rank4Target_rainbow,?_⟩
  intro p hp
  obtain ⟨w,hw,hr,hpath⟩ := descent p hp
  exact hpath.trans (defectPath_mono (latin_rankFour_rainbow_to_target K w hw hr) (Nat.zero_le _))

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open scoped BigOperators

/-- All occurrences are distinct labels in Fin 9. No matroid representability is asserted. -/
def barrierBlock (i : Fin 19) : Finset (Fin 9) :=
  ![{0,4,8},{1,5,6},{2,3,7},{0,5,7},{2,4,6},
    {1,3,8},{0,1,2},{3,4,5},{6,7,8},{0,5,6},
    {1,2,3},{4,7,8},{1,4,6},{2,3,8},{0,1,6},
    {2,7,8},{0,2,3},{4,5,7},{1,6,8}] i

def barrierAllowed : Finset (Finset (Fin 9)) := Finset.univ.image barrierBlock

def barrierIdPart (i : Fin 9) : Finset (Fin 19) :=
  ![{6,7,8},{14,7,15},{14,17,13},{16,1,11},{16,17,18},
    {0,1,2},{9,10,11},{3,12,13},{3,4,5}] i

def barrierPart (i : Fin 9) : Finset (Finset (Fin 9)) :=
  (barrierIdPart i).image barrierBlock

def barrierColour (x : Fin 9) : Fin 3 := ⟨x.val/3,by omega⟩

def barrierDefect (P : Finset (Finset (Fin 9))) : ℕ :=
  ∑ B ∈ P, (3-(B.image barrierColour).card)

def barrierPacking (P : Finset (Finset (Fin 9))) : Prop :=
  P ⊆ barrierAllowed ∧ P.card=3 ∧ P.biUnion id = Finset.univ

instance (P : Finset (Finset (Fin 9))) : Decidable (barrierPacking P) := by
  unfold barrierPacking; infer_instance

theorem barrierBlock_card : ∀ i : Fin 19, (barrierBlock i).card=3 := by decide
theorem barrierBlock_inj : Function.Injective barrierBlock := by decide

theorem barrierPart_valid : ∀ i : Fin 9, barrierPacking (barrierPart i) := by decide

theorem barrierParts_inj : Function.Injective barrierPart := by decide

theorem barrierPart_pairwise : ∀ i : Fin 9, ∀ A B : Finset (Fin 9),
    A∈barrierPart i → B∈barrierPart i → A≠B → Disjoint A B := by
  -- Restricted finite block indices avoid enumerating every possible subset of labels.
  have H : ∀ i : Fin 9, ∀ a b : Fin 19,
      a∈barrierIdPart i → b∈barrierIdPart i → a≠b →
      Disjoint (barrierBlock a) (barrierBlock b) := by decide
  intro i A B hA hB hAB
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
  exact H i a b ha hb (fun h => hAB (congrArg barrierBlock h))

def barrierMask (a : Fin 19) : ℕ :=
  ![273,98,140,161,84,266,7,56,448,97,14,400,82,268,67,388,13,176,322] a

theorem barrierMask_sum (a : Fin 19) :
    (∑ x ∈ barrierBlock a, 2^x.val) = barrierMask a := by
  fin_cases a <;> decide

/-- Packing validity implies the exact bitmask sum, using cardinal equality rather
than silently assuming disjointness of arbitrary triples. -/
theorem barrierTriple_mask (a b c : Fin 19)
    (h : barrierPacking ({barrierBlock a,barrierBlock b,barrierBlock c} : Finset (Finset (Fin 9)))) :
    barrierMask a + barrierMask b + barrierMask c=511 := by
  have hU : (barrierBlock a ∪ barrierBlock b) ∪ barrierBlock c = Finset.univ := by
    have H := h.2.2
    simpa [Finset.biUnion_insert,Finset.biUnion_singleton,Finset.union_assoc] using H
  have hAB := Finset.card_union_le (barrierBlock a) (barrierBlock b)
  have hABC := Finset.card_union_le (barrierBlock a ∪ barrierBlock b) (barrierBlock c)
  rw [hU] at hABC
  simp only [Finset.card_univ,Fintype.card_fin,barrierBlock_card] at hAB hABC
  have hab : Disjoint (barrierBlock a) (barrierBlock b) :=
    Finset.card_union_eq_card_add_card.mp (by rw [barrierBlock_card,barrierBlock_card]; omega)
  have habc : Disjoint (barrierBlock a ∪ barrierBlock b) (barrierBlock c) :=
    Finset.card_union_eq_card_add_card.mp (by rw [hU,barrierBlock_card]; simp; omega)
  rw [← barrierMask_sum,← barrierMask_sum,← barrierMask_sum,
      ← Finset.sum_union hab,← Finset.sum_union habc,hU]
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exact finite certificate: arithmetic bitmask enumeration over 19³ choices.
Only the nine actual covering triples survive the necessary sum equality. -/
theorem barrierMask_classify : ∀ a b c : Fin 19,
    barrierMask a + barrierMask b + barrierMask c=511 →
    ∃ i : Fin 9, {barrierBlock a,barrierBlock b,barrierBlock c}=barrierPart i := by
  decide

theorem barrierTriple_classify (a b c : Fin 19)
    (h : barrierPacking ({barrierBlock a,barrierBlock b,barrierBlock c} : Finset (Finset (Fin 9)))) :
    ∃ i : Fin 9, {barrierBlock a,barrierBlock b,barrierBlock c}=barrierPart i :=
  barrierMask_classify a b c (barrierTriple_mask a b c h)

theorem barrierPacking_classify (P : Finset (Finset (Fin 9))) (h : barrierPacking P) :
    ∃ i : Fin 9, P=barrierPart i := by
  have hc : P.card=3 := h.2.1
  obtain ⟨A,B,C,hP⟩ : ∃ A B C : Finset (Fin 9), P={A,B,C} := by
    have hL : P.toList.length=3 := by simpa using hc
    generalize hPL : P.toList = L at hL ⊢
    cases L with
    | nil => simp at hL
    | cons A L =>
      cases L with
      | nil => simp at hL
      | cons B L =>
        cases L with
        | nil => simp at hL
        | cons C L =>
          cases L with
          | nil =>
            refine ⟨A,B,C,?_⟩
            have He := congrArg List.toFinset hPL
            simpa using He
          | cons D L => simp at hL
  subst P
  have hA : A∈barrierAllowed := h.1 (by simp)
  have hB : B∈barrierAllowed := h.1 (by simp)
  have hC : C∈barrierAllowed := h.1 (by simp)
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hC
  exact barrierTriple_classify a b c h

theorem barrierPacking_label_partition (P : Finset (Finset (Fin 9))) (h : barrierPacking P) :
    P.card=3 ∧ (∀ A∈P,A.card=3) ∧
      (∀ A∈P,∀ B∈P,A≠B → Disjoint A B) ∧ P.biUnion id=Finset.univ := by
  obtain ⟨i,rfl⟩ := barrierPacking_classify P h
  refine ⟨h.2.1,?_,?_,h.2.2⟩
  · intro A ha
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    exact barrierBlock_card a
  · intro A ha B hb hn
    exact barrierPart_pairwise i A B ha hb hn

def barrierStep (P Q : Finset (Finset (Fin 9))) : Prop :=
  barrierPacking P ∧ barrierPacking Q ∧ ¬ Disjoint P Q

instance (P Q : Finset (Finset (Fin 9))) : Decidable (barrierStep P Q) := by
  unfold barrierStep; infer_instance

def barrierLowStep (P Q : Finset (Finset (Fin 9))) : Prop :=
  barrierStep P Q ∧ barrierDefect P≤2 ∧ barrierDefect Q≤2

instance (P Q : Finset (Finset (Fin 9))) : Decidable (barrierLowStep P Q) := by
  unfold barrierLowStep; infer_instance

theorem barrierStep_symm {P Q : Finset (Finset (Fin 9))} (h : barrierStep P Q) :
    barrierStep Q P := ⟨h.2.1,h.1,fun he => h.2.2 he.symm⟩

theorem barrierPath_symm {P Q : Finset (Finset (Fin 9))}
    (h : Relation.ReflTransGen barrierStep P Q) :
    Relation.ReflTransGen barrierStep Q P := by
  induction h with
  | refl => exact .refl
  | tail hxy hyz ih => exact (Relation.ReflTransGen.single (barrierStep_symm hyz)).trans ih

/-- A shared block means an actual two-block repartition of the identical complement. -/
theorem barrierStep_complement {P Q : Finset (Finset (Fin 9))} (h : barrierStep P Q) :
    ∃ A, A∈P ∧ A∈Q ∧ (P.erase A).card=2 ∧ (Q.erase A).card=2 ∧
      (P.erase A).biUnion id=(Q.erase A).biUnion id := by
  obtain ⟨A,hAP,hAQ⟩ := Finset.not_disjoint_iff.mp h.2.2
  have hp := barrierPacking_label_partition P h.1
  have hq := barrierPacking_label_partition Q h.2.1
  refine ⟨A,hAP,hAQ,by simp [Finset.card_erase_of_mem hAP,hp.1],
    by simp [Finset.card_erase_of_mem hAQ,hq.1],?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨B,hB,hxB⟩ := Finset.mem_biUnion.mp hx
    have hb := Finset.mem_erase.mp hB
    have hxna : x∉A := by
      intro hxA
      exact Finset.disjoint_left.mp (hp.2.2.1 B hb.2 A hAP hb.1) hxB hxA
    have hxQ : x∈Q.biUnion id := by rw [hq.2.2.2]; simp
    obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hxQ
    exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_erase.mpr ⟨fun e => hxna (e ▸ hxC),hC⟩,hxC⟩
  · intro hx
    obtain ⟨B,hB,hxB⟩ := Finset.mem_biUnion.mp hx
    have hb := Finset.mem_erase.mp hB
    have hxna : x∉A := by
      intro hxA
      exact Finset.disjoint_left.mp (hq.2.2.1 B hb.2 A hAQ hb.1) hxB hxA
    have hxP : x∈P.biUnion id := by rw [hp.2.2.2]; simp
    obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hxP
    exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_erase.mpr ⟨fun e => hxna (e ▸ hxC),hC⟩,hxC⟩

theorem barrierDefect_profile (i : Fin 9) :
    barrierDefect (barrierPart i) = (![6,4,2,2,3,0,2,0,0] : Fin 9 → ℕ) i := by
  fin_cases i <;> decide

theorem barrierRoot_path (i : Fin 9) :
    Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart i) := by
  have h01 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 1) :=
    Relation.ReflTransGen.single (by decide)
  have h02 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 2) := h01.tail (by decide)
  have h04 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 4) := h02.tail (by decide)
  have h03 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 3) := h04.tail (by decide)
  have h05 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 5) := h03.tail (by decide)
  have h06 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 6) := h03.tail (by decide)
  have h07 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 7) := h02.tail (by decide)
  have h08 : Relation.ReflTransGen barrierStep (barrierPart 0) (barrierPart 8) := h07.tail (by decide)
  fin_cases i
  · exact .refl
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h07
  · exact h08

theorem barrierConnected (P Q : Finset (Finset (Fin 9)))
    (hp : barrierPacking P) (hq : barrierPacking Q) :
    Relation.ReflTransGen barrierStep P Q := by
  obtain ⟨i,rfl⟩ := barrierPacking_classify P hp
  obtain ⟨j,rfl⟩ := barrierPacking_classify Q hq
  exact (barrierPath_symm (barrierRoot_path i)).trans (barrierRoot_path j)

def barrierSide (P : Finset (Finset (Fin 9))) : Prop :=
  P=barrierPart 2 ∨ P=barrierPart 7 ∨ P=barrierPart 8

instance (P : Finset (Finset (Fin 9))) : Decidable (barrierSide P) := by
  unfold barrierSide; infer_instance

theorem barrierLowStep_side {P Q : Finset (Finset (Fin 9))} (h : barrierLowStep P Q) :
    barrierSide P ↔ barrierSide Q := by
  obtain ⟨i,rfl⟩ := barrierPacking_classify P h.1.1
  obtain ⟨j,rfl⟩ := barrierPacking_classify Q h.1.2.1
  have H : ∀ i j : Fin 9, barrierLowStep (barrierPart i) (barrierPart j) →
      (barrierSide (barrierPart i) ↔ barrierSide (barrierPart j)) := by decide
  exact H i j h

theorem barrierLowPath_side {P Q : Finset (Finset (Fin 9))}
    (h : Relation.ReflTransGen barrierLowStep P Q) : barrierSide P ↔ barrierSide Q := by
  induction h with
  | refl => rfl
  | tail hxy hyz ih => exact ih.trans (barrierLowStep_side hyz)

theorem barrierNoCommonTwoDefect :
    ¬ ∃ z : Finset (Finset (Fin 9)),
      Relation.ReflTransGen barrierLowStep (barrierPart 5) z ∧
      Relation.ReflTransGen barrierLowStep (barrierPart 7) z := by
  rintro ⟨z,h5,h7⟩
  have h := (barrierLowPath_side h5).trans (barrierLowPath_side h7).symm
  have h5' : ¬barrierSide (barrierPart 5) := by decide
  have h7' : barrierSide (barrierPart 7) := by decide
  exact h5' (h.mpr h7')

theorem barrierNonMatroid :
    (0 : Fin 9) ∈ barrierBlock 0 ∧ (0 : Fin 9) ∉ barrierBlock 1 ∧
    ∀ y ∈ barrierBlock 1, y∉barrierBlock 0 →
      insert y ((barrierBlock 0).erase 0) ∉ barrierAllowed := by decide

/-- This is the genuine labelled-block countermodel to the implication from
unrestricted connectivity and rainbow existence to a two-unit common normal form.
It is deliberately not a counterexample to the representable matroid conjecture. -/
theorem barrierCalibration :
    (∀ P Q, barrierPacking P → barrierPacking Q → Relation.ReflTransGen barrierStep P Q) ∧
    barrierPacking (barrierPart 5) ∧ barrierDefect (barrierPart 5)=0 ∧
    barrierPacking (barrierPart 7) ∧ barrierDefect (barrierPart 7)=0 ∧
    (¬ ∃ z, Relation.ReflTransGen barrierLowStep (barrierPart 5) z ∧
       Relation.ReflTransGen barrierLowStep (barrierPart 7) z) := by
  exact ⟨barrierConnected,barrierPart_valid 5,by decide,barrierPart_valid 7,by decide,
    barrierNoCommonTwoDefect⟩

def barrierEdgePairs : List (Fin 9 × Fin 9) :=
  [(0,1),(1,2),(2,4),(2,7),(3,4),(3,5),(3,6),(7,8)]

theorem barrierEdge_exact : ∀ i j : Fin 9,
    barrierStep (barrierPart i) (barrierPart j) ↔
      i=j ∨ (i,j)∈barrierEdgePairs ∨ (j,i)∈barrierEdgePairs := by decide

def barrierCapStep (t : ℕ) (P Q : Finset (Finset (Fin 9))) : Prop :=
  barrierStep P Q ∧ barrierDefect P≤t ∧ barrierDefect Q≤t

instance (t : ℕ) (P Q : Finset (Finset (Fin 9))) :
    Decidable (barrierCapStep t P Q) := by unfold barrierCapStep; infer_instance

theorem barrierThreePath :
    Relation.ReflTransGen (barrierCapStep 3) (barrierPart 5) (barrierPart 7) := by
  have h53 : Relation.ReflTransGen (barrierCapStep 3) (barrierPart 5) (barrierPart 3) :=
    Relation.ReflTransGen.single (by decide)
  have h54 : Relation.ReflTransGen (barrierCapStep 3) (barrierPart 5) (barrierPart 4) :=
    h53.tail (by decide)
  have h52 : Relation.ReflTransGen (barrierCapStep 3) (barrierPart 5) (barrierPart 2) :=
    h54.tail (by decide)
  exact h52.tail (by decide)

theorem barrierExactSaddle :
    (¬ Relation.ReflTransGen (barrierCapStep 2) (barrierPart 5) (barrierPart 7)) ∧
      Relation.ReflTransGen (barrierCapStep 3) (barrierPart 5) (barrierPart 7) := by
  refine ⟨?_,barrierThreePath⟩
  intro h
  exact barrierNoCommonTwoDefect ⟨barrierPart 7,h,.refl⟩

theorem barrierZero_iff_rainbow (P : Finset (Finset (Fin 9))) :
    barrierDefect P=0 ↔ ∀ B ∈ P, (B.image barrierColour).card=3 := by
  unfold barrierDefect
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h B hB
    have hb := h B hB
    have hc := Finset.card_le_univ (B.image barrierColour)
    simp at hc
    omega
  · intro h B hB
    rw [h B hB,Nat.sub_self]

open NextRiemannChallenge.CampaignXXVII

/-- Add a third block of a duplicate basis to a rank-3 two-basis fiber.
A single legitimate quadratic move already mixes original labels into the buffer. -/
def bufferMixedState : PackState 3 3 :=
  Equiv.swap (0,0) (2,0)

def bufferOriginalCount (p : PackState 3 3) (c : Fin 3) : ℕ :=
  ((packBlock p c).filter fun x => x.1<2).card

theorem bufferMixed_valid (K : Type*) [Field K] :
    packValid (latinBases K 3) bufferMixedState := by
  apply (latinValid_iff_directions K _).mpr
  decide

theorem bufferMixed_move :
    twoBlockMove (Equiv.refl (Fin 3 × Fin 3)) bufferMixedState := by
  refine ⟨0,2,?_⟩
  decide

theorem bufferMixed_counts (c : Fin 3) :
    bufferOriginalCount bufferMixedState c = (![2,3,1] : Fin 3 → ℕ) c := by
  fin_cases c <;> decide

theorem bufferIdentity_counts (c : Fin 3) :
    bufferOriginalCount (Equiv.refl (Fin 3 × Fin 3)) c = (![3,3,0] : Fin 3 → ℕ) c := by
  fin_cases c <;> decide

/-- A valid path with unbuffered endpoints may have an intermediate state with
three nonempty partial original-label blocks (sizes 2,3,1). Thus simply erasing
the added basis labels cannot project all square paths to rank-3 two-block paths. -/
theorem bufferProjection_boundary (K : Type*) [Field K] :
    packStep (latinBases K 3) (Equiv.refl _) bufferMixedState ∧
    packStep (latinBases K 3) bufferMixedState (Equiv.refl _) ∧
    (∀ c : Fin 3, bufferOriginalCount bufferMixedState c≠0) ∧
    ¬ (∀ c : Fin 3, bufferOriginalCount bufferMixedState c=0 ∨
           bufferOriginalCount bufferMixedState c=3) := by
  have h : packStep (latinBases K 3) (Equiv.refl _) bufferMixedState :=
    ⟨packIdentity_valid _,bufferMixed_valid K,bufferMixed_move⟩
  refine ⟨h,packStep_symm h,?_,?_⟩
  · decide
  · decide

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open NextRiemannChallenge.CampaignXXVII

def bufferMixedState34 : PackState 4 4 :=
  Equiv.swap (0,0) (3,0)

def bufferOriginalCount34 (p : PackState 4 4) (c : Fin 4) : ℕ :=
  ((packBlock p c).filter fun x => x.1<3).card

theorem bufferMixed_valid34 (K : Type*) [Field K] :
    packValid (latinBases K 4) bufferMixedState34 := by
  apply (latinValid_iff_directions K _).mpr
  decide

theorem bufferMixed_move34 :
    twoBlockMove (Equiv.refl (Fin 4 × Fin 4)) bufferMixedState34 := by
  refine ⟨0,3,?_⟩
  decide

theorem bufferMixed_counts34 (c : Fin 4) :
    bufferOriginalCount34 bufferMixedState34 c = (![3,4,4,1] : Fin 4 → ℕ) c := by
  fin_cases c <;> decide

theorem bufferIdentity_counts34 (c : Fin 4) :
    bufferOriginalCount34 (Equiv.refl (Fin 4 × Fin 4)) c = (![4,4,4,0] : Fin 4 → ℕ) c := by
  fin_cases c <;> decide

/-- First nontrivial missing degree, k=3<r=4: valid square quadratic moves
can spread the original 12 labels over all four blocks. -/
theorem bufferProjection_boundary34 (K : Type*) [Field K] :
    packStep (latinBases K 4) (Equiv.refl _) bufferMixedState34 ∧
    packStep (latinBases K 4) bufferMixedState34 (Equiv.refl _) ∧
    (∀ c : Fin 4, bufferOriginalCount34 bufferMixedState34 c≠0) ∧
    ¬ (∀ c : Fin 4, bufferOriginalCount34 bufferMixedState34 c=0 ∨
           bufferOriginalCount34 bufferMixedState34 c=4) := by
  have h : packStep (latinBases K 4) (Equiv.refl _) bufferMixedState34 :=
    ⟨packIdentity_valid _,bufferMixed_valid34 K,bufferMixed_move34⟩
  refine ⟨h,packStep_symm h,?_,?_⟩ <;> decide

end NextRiemannChallenge.CampaignXXVIIPhaseTwo

namespace NextRiemannChallenge.CampaignXXVIIPhaseTwo
open CampaignXXVII

/-- Unconditional all-field rank-four normal form with zero excess,
including every defective starting packing and both Latin isotopy types. -/
theorem latin_rankFour_zeroExcessNormalForm (K : Type*) [Field K] :
    ∃ z : PackState 4 4, packValid (latinBases K 4) z ∧ packRainbow z ∧
      ∀ p : PackState 4 4, packValid (latinBases K 4) p →
        Relation.ReflTransGen (defectStep (latinBases K 4) (packDefect p)) p z :=
  latin_rankFour_zeroExcessNormalForm_of_descent K
    (fun p hp => latin_allRank_monotone_descent K p hp)

end NextRiemannChallenge.CampaignXXVIIPhaseTwo
