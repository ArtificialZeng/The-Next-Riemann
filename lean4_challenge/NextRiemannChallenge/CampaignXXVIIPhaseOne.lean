module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import NextRiemannChallenge.Challenge
public import NextRiemannChallenge.SanityCheck

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXVII
universe u v

/-- Occurrences, not vector values: repeated or parallel vectors retain
distinct source labels. The same type indexes destination block slots. -/
abbrev PackState (k r : ℕ) := Equiv.Perm (Fin k × Fin r)

def packValid {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p : PackState k r) : Prop :=
  ∀ c : Fin k, LinearIndependent K (fun j : Fin r => b (p (c,j)).1 (p (c,j)).2)

/-- A quadratic move can redistribute ALL occurrences of two blocks.
It is not restricted to a single symmetric exchange. Slot order is
immaterial, and arbitrary relabeling within the two blocks is permitted. -/
def twoBlockMove {k r : ℕ} (p q : PackState k r) : Prop :=
  ∃ a b : Fin k, ∀ x : Fin k × Fin r, x.1 ≠ a → x.1 ≠ b → p x = q x

def packStep {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) : Prop :=
  packValid b p ∧ packValid b q ∧ twoBlockMove p q

theorem packIdentity_valid {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) :
    packValid b (Equiv.refl _) := fun c => (b c).linearIndependent

theorem twoBlockMove_symm {k r : ℕ} {p q : PackState k r} (h : twoBlockMove p q) :
    twoBlockMove q p := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun x ha hb => (h x ha hb).symm⟩

theorem packStep_symm {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} {b : Fin k → Module.Basis (Fin r) K V} {p q : PackState k r}
    (h : packStep b p q) : packStep b q p :=
  ⟨h.2.1,h.1,twoBlockMove_symm h.2.2⟩

theorem packPath_reverse {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} {b : Fin k → Module.Basis (Fin r) K V} {p q : PackState k r}
    (h : Relation.ReflTransGen (packStep b) p q) :
    Relation.ReflTransGen (packStep b) q p := by
  induction h with
  | refl => exact .refl
  | tail hxy hyz ih => exact (Relation.ReflTransGen.single (packStep_symm hyz)).trans ih

def packRainbow {n : ℕ} (p : PackState n n) : Prop :=
  ∀ c : Fin n, Function.Bijective (fun j : Fin n => (p (c,j)).1)

def packColours {n : ℕ} (p : PackState n n) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin n => (p (c,j)).1

/-- Total missing colour incidences. It counts multiplicity defects by
blocks, not vector rank deficiency. All intermediate blocks remain bases. -/
def packDefect {n : ℕ} (p : PackState n n) : ℕ :=
  ∑ c : Fin n, (n - (packColours p c).card)

theorem packColours_card_le {n : ℕ} (p : PackState n n) (c : Fin n) :
    (packColours p c).card ≤ n := by
  unfold packColours
  exact Finset.card_image_le.trans (by simp)

theorem packColours_full_iff {n : ℕ} (p : PackState n n) (c : Fin n) :
    (packColours p c).card = n ↔ Function.Bijective (fun j : Fin n => (p (c,j)).1) := by
  classical
  constructor
  · intro h
    have hfull : packColours p c = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using h
    have hs : Function.Surjective (fun j : Fin n => (p (c,j)).1) := by
      intro i
      have hm : i ∈ packColours p c := by rw [hfull]; simp
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
      exact ⟨j,hj⟩
    exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  · intro h
    have he : packColours p c = Finset.univ := by
      ext i
      simp only [packColours,Finset.mem_image,Finset.mem_univ,true_and,iff_true]
      exact h.2 i
    simp [he]

theorem packDefect_zero_iff {n : ℕ} (p : PackState n n) :
    packDefect p = 0 ↔ packRainbow p := by
  classical
  unfold packDefect packRainbow
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h c
    have hc := h c (Finset.mem_univ c)
    exact (packColours_full_iff p c).mp (by have := packColours_card_le p c; omega)
  · intro h c _
    rw [(packColours_full_iff p c).mpr (h c),Nat.sub_self]

theorem packDefect_le_square {n : ℕ} (p : PackState n n) : packDefect p ≤ n*n := by
  unfold packDefect
  calc
    _ ≤ ∑ c : Fin n, n := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = n*n := by simp

/-- Rota's row-permutation arrangement gives an actual labelled packing.
The inverse reinterprets a source label as destination column and colour. -/
def rowPermutationPacking {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n)) : PackState n n where
  toFun x := (x.2, σ x.2 x.1)
  invFun x := ((σ x.1).symm x.2, x.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem rowPermutationPacking_rainbow {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n)) :
    packRainbow (rowPermutationPacking σ) := fun _ => Function.bijective_id

theorem rowPermutationPacking_valid {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (σ : Fin n → Equiv.Perm (Fin n))
    (h : ∀ c : Fin n, LinearIndependent K (fun r : Fin n => b r (σ r c))) :
    packValid b (rowPermutationPacking σ) := h

noncomputable def packColourEquiv {n : ℕ} (p : PackState n n) (h : packRainbow p)
    (c : Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun j : Fin n => (p (c,j)).1) (h c)

noncomputable def packLabel {n : ℕ} (p : PackState n n) (h : packRainbow p)
    (r c : Fin n) : Fin n :=
  (p (c,(packColourEquiv p h c).symm r)).2

theorem packColourEquiv_label {n : ℕ} (p : PackState n n) (h : packRainbow p)
    (r c : Fin n) : (p (c,(packColourEquiv p h c).symm r)).1 = r :=
  (packColourEquiv p h c).apply_symm_apply r

theorem packLabel_injective {n : ℕ} (p : PackState n n) (h : packRainbow p) (r : Fin n) :
    Function.Injective (packLabel p h r) := by
  intro c d he
  have hf : p (c,(packColourEquiv p h c).symm r) = p (d,(packColourEquiv p h d).symm r) := by
    apply Prod.ext
    · rw [packColourEquiv_label,packColourEquiv_label]
    · exact he
  exact congrArg Prod.fst (p.injective hf)

noncomputable def packRowPermutation {n : ℕ} (p : PackState n n) (h : packRainbow p)
    (r : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ ⟨packLabel_injective p h r,Finite.surjective_of_injective (packLabel_injective p h r)⟩

theorem rainbowPacking_to_rota {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (p : PackState n n)
    (hv : packValid b p) (hr : packRainbow p) :
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ c : Fin n,
      LinearIndependent K (fun r : Fin n => b r (σ r c)) := by
  refine ⟨packRowPermutation p hr,?_⟩
  intro c
  have h := (hv c).comp (packColourEquiv p hr c).symm (packColourEquiv p hr c).symm.injective
  change LinearIndependent K (fun r : Fin n =>
    b (p (c,(packColourEquiv p hr c).symm r)).1
      (p (c,(packColourEquiv p hr c).symm r)).2) at h
  have he : (fun r : Fin n => b (p (c,(packColourEquiv p hr c).symm r)).1
      (p (c,(packColourEquiv p hr c).symm r)).2) =
      fun r : Fin n => b r (packRowPermutation p hr r c) := by
    funext r
    rw [packColourEquiv_label]
    change b r (p (c,(packColourEquiv p hr c).symm r)).2 = b r (packLabel p hr r c)
    rfl
  rwa [he] at h

theorem rotaBasis_iff_rainbowPacking (K : Type u) (V : Type v)
    [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    RotaBasis K V n ↔ ∀ b : Fin n → Module.Basis (Fin n) K V,
      ∃ p : PackState n n, packValid b p ∧ packRainbow p := by
  constructor
  · intro h b
    obtain ⟨σ,hσ⟩ := h b
    exact ⟨rowPermutationPacking σ,rowPermutationPacking_valid b σ hσ,rowPermutationPacking_rainbow σ⟩
  · intro h b
    obtain ⟨p,hv,hr⟩ := h b
    exact rainbowPacking_to_rota b p hv hr

/-- Filtered quadratic graph: every block in every state is independent;
both ends of every edge are in the indicated colour-defect sublevel. -/
def defectStep {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) : Prop :=
  packStep b p q ∧ packDefect p ≤ B ∧ packDefect q ≤ B

theorem defectStep_symm {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} {B : ℕ} {p q : PackState n n}
    (h : defectStep b B p q) : defectStep b B q p :=
  ⟨packStep_symm h.1,h.2.2,h.2.1⟩

theorem defectPath_reverse {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} {B : ℕ} {p q : PackState n n}
    (h : Relation.ReflTransGen (defectStep b B) p q) :
    Relation.ReflTransGen (defectStep b B) q p := by
  induction h with
  | refl => exact .refl
  | tail _ hz ih => exact (Relation.ReflTransGen.single (defectStep_symm hz)).trans ih

theorem defectPath_mono {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} {B C : ℕ} {p q : PackState n n}
    (h : Relation.ReflTransGen (defectStep b B) p q) (hBC : B ≤ C) :
    Relation.ReflTransGen (defectStep b C) p q :=
  Relation.ReflTransGen.mono (r := defectStep b B) (p := defectStep b C)
    (fun _ _ h => ⟨h.1,h.2.1.trans hBC,h.2.2.trans hBC⟩) p q h

theorem defectPath_forget {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} {B : ℕ} {p q : PackState n n}
    (h : Relation.ReflTransGen (defectStep b B) p q) :
    Relation.ReflTransGen (packStep b) p q :=
  Relation.ReflTransGen.mono (r := defectStep b B) (p := packStep b)
    (fun _ _ h => h.1) p q h

theorem packPath_within_square {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} {p q : PackState n n}
    (h : Relation.ReflTransGen (packStep b) p q) :
    Relation.ReflTransGen (defectStep b (n*n)) p q :=
  Relation.ReflTransGen.mono (r := packStep b) (p := defectStep b (n*n))
    (fun x y h => ⟨h,packDefect_le_square x,packDefect_le_square y⟩) p q h

/-- ONE common rainbow normal form, accessible from each genuine
decomposition through quadratic exchanges with bounded excess defect.
In particular the requirement is not vacuous when no rainbow is known. -/
def RainbowNormalForm (slack : ℕ → ℕ) : Prop :=
  ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Fin n → Module.Basis (Fin n) K V),
    ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid b p →
        Relation.ReflTransGen (defectStep b (packDefect p + slack n)) p z

/-- The selected constant-excess quadratic rainbow normal-form law.
Its two-unit allowance is sharp in the rank-three Latin calibration. -/
def TwoDefectNormalForm : Prop := RainbowNormalForm.{u,v} (fun _ => 2)

/-- Quadratic, not the refuted one-element symmetric version of White.
This is the square disjoint-labelled representable basis fiber. -/
def SquareQuadraticConnectivity : Prop :=
  ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Fin n → Module.Basis (Fin n) K V) (p q : PackState n n),
      packValid b p → packValid b q → Relation.ReflTransGen (packStep b) p q

theorem normalForm_implies_rota {slack : ℕ → ℕ} (h : RainbowNormalForm.{u,v} slack) :
    RotaBasisConjecture.{u,v} := by
  intro K V _ _ _ n b
  obtain ⟨z,hv,hr,_⟩ := h K V n b
  exact rainbowPacking_to_rota b z hv hr

theorem normalForm_implies_squareQuadratic {slack : ℕ → ℕ} (h : RainbowNormalForm.{u,v} slack) :
    SquareQuadraticConnectivity.{u,v} := by
  intro K V _ _ _ n b p q hp hq
  obtain ⟨z,_,_,hz⟩ := h K V n b
  exact (defectPath_forget (hz p hp)).trans (packPath_reverse (defectPath_forget (hz q hq)))

theorem normalForm_pair_path {slack : ℕ → ℕ} (h : RainbowNormalForm.{u,v} slack)
    (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Fin n → Module.Basis (Fin n) K V) (p q : PackState n n)
    (hp : packValid b p) (hq : packValid b q) :
    ∃ z, packValid b z ∧ packRainbow z ∧
      Relation.ReflTransGen (defectStep b (max (packDefect p) (packDefect q)+slack n)) p z ∧
      Relation.ReflTransGen (defectStep b (max (packDefect p) (packDefect q)+slack n)) z q := by
  obtain ⟨z,hv,hr,hz⟩ := h K V n b
  refine ⟨z,hv,hr,?_,?_⟩
  · exact defectPath_mono (hz p hp) (Nat.add_le_add_right (le_max_left _ _) _)
  · exact defectPath_reverse (defectPath_mono (hz q hq) (Nat.add_le_add_right (le_max_right _ _) _))

theorem normalForm_rainbow_connected (h : TwoDefectNormalForm.{u,v})
    (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Fin n → Module.Basis (Fin n) K V) (p q : PackState n n)
    (hp : packValid b p) (hq : packValid b q) (hrp : packRainbow p) (hrq : packRainbow q) :
    Relation.ReflTransGen (defectStep b 2) p q := by
  obtain ⟨z,_,_,h1,h2⟩ := normalForm_pair_path h K V n b p q hp hq
  have h0 : max (packDefect p) (packDefect q) + 2 = 2 := by
    rw [(packDefect_zero_iff p).mpr hrp,(packDefect_zero_iff q).mpr hrq]
    decide
  rw [h0] at h1 h2
  exact h1.trans h2

/-- The exact anti-wrapper boundary: if the defect allowance is the
whole square, the common normal form is precisely Rota plus square
quadratic connectivity. This does NOT establish the constant law. -/
theorem normalForm_unrestricted_iff :
    RainbowNormalForm.{u,v} (fun n => n*n) ↔
      RotaBasisConjecture.{u,v} ∧ SquareQuadraticConnectivity.{u,v} := by
  constructor
  · intro h; exact ⟨normalForm_implies_rota h,normalForm_implies_squareQuadratic h⟩
  · rintro ⟨hr,hq⟩ K V _ _ _ n b
    obtain ⟨z,hv,hz⟩ := (rotaBasis_iff_rainbowPacking K V n).mp (hr K V n) b
    refine ⟨z,hv,hz,fun p hp => ?_⟩
    exact defectPath_mono (packPath_within_square (hq K V n b p z hp hv)) (by change n*n ≤ packDefect p+n*n; omega)

theorem twoDefect_implies_rota (h : TwoDefectNormalForm.{u,v}) : RotaBasisConjecture.{u,v} :=
  normalForm_implies_rota h

theorem twoDefect_implies_squareQuadratic (h : TwoDefectNormalForm.{u,v}) :
    SquareQuadraticConnectivity.{u,v} := normalForm_implies_squareQuadratic h

def packBlock {k r : ℕ} (p : PackState k r) (c : Fin k) : Finset (Fin k × Fin r) :=
  Finset.univ.image (fun j : Fin r => p (c,j))

theorem packBlock_card {k r : ℕ} (p : PackState k r) (c : Fin k) :
    (packBlock p c).card = r := by
  unfold packBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.snd (p.injective h)

theorem packBlock_mem_iff {k r : ℕ} (p : PackState k r) (c : Fin k) (x : Fin k × Fin r) :
    x ∈ packBlock p c ↔ (p.symm x).1=c := by
  unfold packBlock
  constructor
  · rintro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    refine Finset.mem_image.mpr ⟨(p.symm x).2,Finset.mem_univ _,?_⟩
    rw [← h,Prod.eta,Equiv.apply_symm_apply]

theorem packBlock_eq_iff {k r : ℕ} (p q : PackState k r) (c : Fin k) :
    packBlock p c = packBlock q c ↔
      ∀ j : Fin r, (q.symm (p (c,j))).1 = c := by
  constructor
  · intro h j
    have hp : p (c,j) ∈ packBlock p c :=
      Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [h] at hp
    exact (packBlock_mem_iff q c _).mp hp
  · intro h
    have hsub : packBlock p c ⊆ packBlock q c := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact (packBlock_mem_iff q c _).mpr (h j)
    apply Finset.eq_of_subset_of_card_le hsub
    rw [packBlock_card,packBlock_card]

theorem packBlock_disjoint {k r : ℕ} (p : PackState k r) {a b : Fin k} (h : a≠b) :
    Disjoint (packBlock p a) (packBlock p b) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have e := (packBlock_mem_iff p a x).mp hx
  have f := (packBlock_mem_iff p b x).mp hy
  exact h (e.symm.trans f)

theorem packBlock_union {k r : ℕ} (p : PackState k r) :
    Finset.univ.biUnion (packBlock p) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,iff_true]
  exact ⟨(p.symm x).1,(packBlock_mem_iff p _ x).mpr rfl⟩

/-- Preserve p on the unchanged rows and q on the selected rows, using
block-set equality on every unchanged row. This is a genuine permutation
of all labeled slots, not just an occupancy vector. -/
def alignRows {k r : ℕ} (p q : PackState k r) (S : Finset (Fin k))
    (hS : ∀ c ∉ S, packBlock p c = packBlock q c) : PackState k r where
  toFun x := if x.1 ∈ S then q x else p x
  invFun y := if (q.symm y).1 ∈ S then q.symm y else p.symm y
  left_inv := by
    intro x
    by_cases hx : x.1∈S
    · simp [hx]
    · have hq : (q.symm (p x)).1=x.1 := by
        exact (packBlock_eq_iff p q x.1).mp (hS x.1 hx) x.2
      simp [hx,hq]
  right_inv := by
    intro y
    by_cases hy : (q.symm y).1∈S
    · simp [hy]
    · have hp : (p.symm y).1=(q.symm y).1 := by
        have h := (packBlock_eq_iff q p (q.symm y).1).mp
          (hS _ hy).symm (q.symm y).2
        simpa using h
      simp [hy,hp]

theorem alignRows_apply_in {k r : ℕ} (p q : PackState k r) (S : Finset (Fin k))
    (hS : ∀ c ∉ S, packBlock p c = packBlock q c)
    (x : Fin k × Fin r) (hx : x.1∈S) : alignRows p q S hS x = q x := by
  simp [alignRows,hx]

theorem alignRows_apply_out {k r : ℕ} (p q : PackState k r) (S : Finset (Fin k))
    (hS : ∀ c ∉ S, packBlock p c = packBlock q c)
    (x : Fin k × Fin r) (hx : x.1∉S) : alignRows p q S hS x = p x := by
  simp [alignRows,hx]

theorem alignRows_valid {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r)
    (hp : packValid b p) (hq : packValid b q) (S : Finset (Fin k))
    (hS : ∀ c ∉ S, packBlock p c = packBlock q c) :
    packValid b (alignRows p q S hS) := by
  intro c
  by_cases hc : c ∈ S
  · simpa [alignRows,hc] using hq c
  · simpa [alignRows,hc] using hp c

theorem alignRows_block_eq {k r : ℕ} (p q : PackState k r) (S : Finset (Fin k))
    (hS : ∀ c ∉ S, packBlock p c = packBlock q c) (c : Fin k) :
    packBlock (alignRows p q S hS) c = packBlock q c := by
  by_cases hc : c∈S
  · simp [packBlock,alignRows,hc]
  · rw [← hS c hc]
    simp [packBlock,alignRows,hc]

theorem packBlock_twoMove {k r : ℕ} (p q : PackState k r) (h : twoBlockMove p q) :
    ∃ a b : Fin k, ∀ c : Fin k, c≠a → c≠b → packBlock p c = packBlock q c := by
  obtain ⟨a,b,hm⟩ := h
  refine ⟨a,b,fun c ha hb => ?_⟩
  unfold packBlock
  congr 1
  funext j
  exact hm (c,j) ha hb

/-- Every semantic two-block move lifts to an actual labeled-slot move after
aligning the untouched rows. -/
theorem packBlock_move_lift {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r)
    (hp : packValid b p) (hq : packValid b q) (a d : Fin k)
    (he : ∀ c : Fin k, c≠a → c≠d → packBlock p c=packBlock q c) :
    ∃ q' : PackState k r, packStep b p q' ∧ ∀ c, packBlock q' c=packBlock q c := by
  let S : Finset (Fin k) := {a,d}
  have hs : ∀ c ∉ S, packBlock p c = packBlock q c := by
    intro c hc
    exact he c (by simpa [S] using fun h : c=a => hc (by simp [S,h]))
      (by simpa [S] using fun h : c=d => hc (by simp [S,h]))
  refine ⟨alignRows p q S hs,⟨hp,alignRows_valid b p q hp hq S hs,?_⟩,
    alignRows_block_eq p q S hs⟩
  refine ⟨a,d,fun x ha hd => ?_⟩
  symm
  apply alignRows_apply_out
  simp [S,ha,hd]


theorem packBlock_move_union {k r : ℕ} (p q : PackState k r) (a d : Fin k)
    (he : ∀ c : Fin k, c≠a → c≠d → packBlock p c=packBlock q c) :
    packBlock p a ∪ packBlock p d = packBlock q a ∪ packBlock q d := by
  ext x
  simp only [Finset.mem_union,packBlock_mem_iff]
  have hs : ((p.symm x).1=a ∨ (p.symm x).1=d) →
      ((q.symm x).1=a ∨ (q.symm x).1=d) := by
    intro hp
    by_contra hq
    push Not at hq
    have hx : x ∈ packBlock q (q.symm x).1 := (packBlock_mem_iff q _ _).mpr rfl
    rw [← he _ hq.1 hq.2] at hx
    have hh := (packBlock_mem_iff p _ _).mp hx
    rw [hh] at hp
    exact hp.elim hq.1 hq.2
  refine ⟨hs,?_⟩
  intro hq
  by_contra hp
  push Not at hp
  have hx : x ∈ packBlock p (p.symm x).1 := (packBlock_mem_iff p _ _).mpr rfl
  rw [he _ hp.1 hp.2] at hx
  have hh := (packBlock_mem_iff q _ _).mp hx
  rw [hh] at hq
  exact hq.elim hp.1 hp.2

/-- Arbitrary within-block slot relabeling lies in the same connected component:
replace rows one by one, each requiring only a one-block move. -/
theorem packBlock_equal_path {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r)
    (hp : packValid b p) (hq : packValid b q)
    (he : ∀ c, packBlock p c = packBlock q c) :
    Relation.ReflTransGen (packStep b) p q := by
  let a (S : Finset (Fin k)) := alignRows p q S (fun c _ => he c)
  have ha : ∀ S : Finset (Fin k), Relation.ReflTransGen (packStep b) p (a S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h : a ∅ = p := by apply Equiv.ext; intro x; simp [a,alignRows]
      rw [h]
    | @insert c S hc ih =>
      apply ih.tail
      refine ⟨alignRows_valid b p q hp hq S _,alignRows_valid b p q hp hq (insert c S) _,?_⟩
      refine ⟨c,c,fun x hx _ => ?_⟩
      simp [a,alignRows,hx]
  have h : a Finset.univ = q := by apply Equiv.ext; intro x; simp [a,alignRows]
  simpa only [h] using ha Finset.univ


noncomputable def paddedBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (s : ℕ) :
    Fin k → Module.Basis (Fin (r+s)) K (V × (Fin s → K)) :=
  fun i => ((b i).prod (Pi.basisFun K (Fin s))).reindex finSumFinEquiv

theorem paddedBasis_original {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (s : ℕ) (i : Fin k) (j : Fin r) :
    paddedBasis b s i (Fin.castAdd s j) = (b i j,0) := by
  rw [← finSumFinEquiv_apply_left,paddedBasis,Module.Basis.reindex_apply,Equiv.symm_apply_apply]
  simp [Module.Basis.prod_apply,Function.comp_def]

theorem paddedBasis_extra {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (s : ℕ) (i : Fin k) (j : Fin s) :
    paddedBasis b s i (Fin.natAdd r j) = (0,Pi.basisFun K (Fin s) j) := by
  rw [← finSumFinEquiv_apply_right,paddedBasis,Module.Basis.reindex_apply,Equiv.symm_apply_apply]
  simp [Module.Basis.prod_apply,Function.comp_def]

abbrev paddedOriginalSlots {k r s : ℕ} (p : PackState k (r+s)) (c : Fin k) :=
  {j : Fin (r+s) // (p (c,j)).2.val<r}

abbrev paddedExtraSlots {k r s : ℕ} (p : PackState k (r+s)) (c : Fin k) :=
  {j : Fin (r+s) // ¬ (p (c,j)).2.val<r}

def paddedOriginalLabel {k r s : ℕ} (p : PackState k (r+s)) (c : Fin k)
    (j : paddedOriginalSlots p c) : Fin k × Fin r :=
  ((p (c,j.val)).1,⟨(p (c,j.val)).2.val,j.property⟩)

def paddedExtraTag {k r s : ℕ} (p : PackState k (r+s)) (c : Fin k)
    (j : paddedExtraSlots p c) : Fin s :=
  ⟨(p (c,j.val)).2.val-r,by have := (p (c,j.val)).2.isLt; have := j.property; omega⟩

theorem paddedOriginalSlot_value {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (c : Fin k) (j : paddedOriginalSlots p c) :
    paddedBasis b s (p (c,j.val)).1 (p (c,j.val)).2 =
      (b (paddedOriginalLabel p c j).1 (paddedOriginalLabel p c j).2,0) := by
  have he : (p (c,j.val)).2 = Fin.castAdd s (paddedOriginalLabel p c j).2 := by
    apply Fin.ext
    rfl
  rw [he,paddedBasis_original]
  rfl

theorem paddedExtraSlot_value {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (c : Fin k) (j : paddedExtraSlots p c) :
    paddedBasis b s (p (c,j.val)).1 (p (c,j.val)).2 =
      (0,Pi.basisFun K (Fin s) (paddedExtraTag p c j)) := by
  have he : (p (c,j.val)).2 = Fin.natAdd r (paddedExtraTag p c j) := by
    apply Fin.ext
    simp only [Fin.val_natAdd,paddedExtraTag]
    have := j.property
    omega
  rw [he,paddedBasis_extra]

theorem paddedOriginalSlot_independent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p) (c : Fin k) :
    LinearIndependent K (fun j : paddedOriginalSlots p c =>
      b (paddedOriginalLabel p c j).1 (paddedOriginalLabel p c j).2) := by
  apply LinearIndependent.of_comp (LinearMap.inl K V (Fin s → K))
  have hli := (hp c).comp (fun j : paddedOriginalSlots p c => j.val) Subtype.val_injective
  convert hli using 1
  funext j
  exact (paddedOriginalSlot_value b p c j).symm

theorem paddedExtraTag_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p) (c : Fin k) :
    Function.Injective (paddedExtraTag p c) := by
  intro j j' h
  apply Subtype.ext
  apply (hp c).injective
  change paddedBasis b s (p (c,j.val)).1 (p (c,j.val)).2 =
    paddedBasis b s (p (c,j'.val)).1 (p (c,j'.val)).2
  rw [paddedExtraSlot_value b p c j,paddedExtraSlot_value b p c j',h]

theorem paddedOriginalSlot_card {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p) (c : Fin k) :
    Fintype.card (paddedOriginalSlots p c) = r := by
  classical
  let : FiniteDimensional K V := (b c).finiteDimensional_of_finite
  have hO := (paddedOriginalSlot_independent b p hp c).fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis (b c),Fintype.card_fin] at hO
  have hE := Fintype.card_le_of_injective _ (paddedExtraTag_injective b p hp c)
  rw [Fintype.card_fin] at hE
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (r+s)))) (fun j => (p (c,j)).2.val<r)
  rw [← Fintype.card_subtype,← Fintype.card_subtype,Finset.card_univ,Fintype.card_fin] at hsum
  change Fintype.card (paddedOriginalSlots p c) + Fintype.card (paddedExtraSlots p c) = r+s at hsum
  omega


def paddedLabel {k r : ℕ} (s : ℕ) (x : Fin k × Fin r) : Fin k × Fin (r+s) :=
  (x.1,Fin.castAdd s x.2)

theorem paddedLabel_original {k r s : ℕ} (p : PackState k (r+s)) (c : Fin k)
    (j : paddedOriginalSlots p c) : paddedLabel s (paddedOriginalLabel p c j) = p (c,j.val) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext; rfl

noncomputable def paddedOriginalEnum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p) (c : Fin k) :
    Fin r ≃ paddedOriginalSlots p c :=
  (Fintype.equivFinOfCardEq (paddedOriginalSlot_card b p hp c)).symm

noncomputable def paddedProjectFn {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p)
    (x : Fin k × Fin r) : Fin k × Fin r :=
  paddedOriginalLabel p x.1 (paddedOriginalEnum b p hp x.1 x.2)

theorem paddedProjectFn_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p) :
    Function.Injective (paddedProjectFn b p hp) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  have H := congrArg (paddedLabel s) h
  change paddedLabel s (paddedOriginalLabel p c (paddedOriginalEnum b p hp c i)) =
    paddedLabel s (paddedOriginalLabel p d (paddedOriginalEnum b p hp d j)) at H
  rw [paddedLabel_original,paddedLabel_original] at H
  have H' := p.injective H
  have he : c=d := congrArg Prod.fst H'
  subst d
  have he2 : i=j := (paddedOriginalEnum b p hp c).injective
    (Subtype.ext (congrArg Prod.snd H'))
  rw [he2]

noncomputable def paddedProject {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p) : PackState k r :=
  Equiv.ofBijective (paddedProjectFn b p hp)
    ⟨paddedProjectFn_injective b p hp,Finite.injective_iff_surjective.mp
      (paddedProjectFn_injective b p hp)⟩

theorem paddedProject_valid {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p) :
    packValid b (paddedProject b p hp) := by
  intro c
  exact (paddedOriginalSlot_independent b p hp c).comp
    (paddedOriginalEnum b p hp c) (paddedOriginalEnum b p hp c).injective

theorem paddedProject_block_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p : PackState k (r+s)) (hp : packValid (paddedBasis b s) p)
    (c : Fin k) (x : Fin k × Fin r) :
    x ∈ packBlock (paddedProject b p hp) c ↔ paddedLabel s x ∈ packBlock p c := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    change paddedLabel s (paddedOriginalLabel p c (paddedOriginalEnum b p hp c j)) ∈ packBlock p c
    rw [paddedLabel_original]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  · intro h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    have hj : (p (c,j)).2.val<r := by rw [he]; exact x.2.isLt
    let J : paddedOriginalSlots p c := ⟨j,hj⟩
    let i := (paddedOriginalEnum b p hp c).symm J
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    change paddedOriginalLabel p c (paddedOriginalEnum b p hp c i) = x
    rw [show paddedOriginalEnum b p hp c i=J by exact Equiv.apply_symm_apply _ _]
    apply Prod.ext
    · change (p (c,j)).1 = x.1
      exact congrArg (fun u : Fin k × Fin (r+s) => u.1) he
    · apply Fin.ext
      exact congrArg (fun y : Fin k × Fin (r+s) => y.2.val) he

theorem paddedProject_path_step {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p q : PackState k (r+s)) (hp : packValid (paddedBasis b s) p)
    (hq : packValid (paddedBasis b s) q) (h : twoBlockMove p q) :
    Relation.ReflTransGen (packStep b) (paddedProject b p hp) (paddedProject b q hq) := by
  obtain ⟨a,d,he⟩ := packBlock_twoMove p q h
  have He : ∀ c : Fin k, c≠a → c≠d →
      packBlock (paddedProject b p hp) c=packBlock (paddedProject b q hq) c := by
    intro c ha hd
    ext x
    rw [paddedProject_block_mem,paddedProject_block_mem,he c ha hd]
  obtain ⟨q',hh,hq'⟩ := packBlock_move_lift b _ _
    (paddedProject_valid b p hp) (paddedProject_valid b q hq) a d He
  exact (Relation.ReflTransGen.single hh).trans
    (packBlock_equal_path b q' _ hh.2.1 (paddedProject_valid b q hq) hq')


def paddedSlotEquiv (k r s : ℕ) :
    (Fin k × Fin (r+s)) ≃ ((Fin k × Fin r) ⊕ (Fin k × Fin s)) :=
  (Equiv.prodCongr (Equiv.refl (Fin k)) finSumFinEquiv.symm).trans
    (Equiv.prodSumDistrib (Fin k) (Fin r) (Fin s))

def paddedLift {k r : ℕ} (s : ℕ) (p : PackState k r) : PackState k (r+s) :=
  ((paddedSlotEquiv k r s).trans (Equiv.sumCongr p (Equiv.refl (Fin k × Fin s)))).trans
    (paddedSlotEquiv k r s).symm

theorem paddedLift_original {k r : ℕ} (s : ℕ) (p : PackState k r) (x : Fin k × Fin r) :
    paddedLift s p (paddedLabel s x) = paddedLabel s (p x) := by
  simp [paddedLift,paddedSlotEquiv,paddedLabel,finSumFinEquiv_symm_apply_castAdd]

theorem paddedLift_extra {k r : ℕ} (s : ℕ) (p : PackState k r) (c : Fin k) (j : Fin s) :
    paddedLift s p (c,Fin.natAdd r j) = (c,Fin.natAdd r j) := by
  simp [paddedLift,paddedSlotEquiv,finSumFinEquiv_symm_apply_natAdd]

theorem paddedLift_valid {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (s : ℕ)
    (p : PackState k r) (hp : packValid b p) :
    packValid (paddedBasis b s) (paddedLift s p) := by
  intro c
  let : FiniteDimensional K V := (b c).finiteDimensional_of_finite
  let row := fun j : Fin r => b (p (c,j)).1 (p (c,j)).2
  have hcard : Fintype.card (Fin r)=Module.finrank K V := (Module.finrank_eq_card_basis (b c)).symm
  let rb := basisOfLinearIndependentOfCardEqFinrank' row (hp c) hcard
  have hrb : ∀ j : Fin r, rb j = row j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' row (hp c) hcard)
  let extBasis := (rb.prod (Pi.basisFun K (Fin s))).reindex finSumFinEquiv
  have he : (fun j : Fin (r+s) =>
      paddedBasis b s (paddedLift s p (c,j)).1 (paddedLift s p (c,j)).2) = extBasis := by
    funext j
    obtain ⟨j',rfl⟩ := finSumFinEquiv.surjective j
    cases j' with
    | inl a =>
      rw [finSumFinEquiv_apply_left,show (c,Fin.castAdd s a)=paddedLabel s (c,a) by rfl,
        paddedLift_original]
      change paddedBasis b s (p (c,a)).1 (Fin.castAdd s (p (c,a)).2)=_
      rw [paddedBasis_original]
      simp [extBasis,Module.Basis.reindex_apply,finSumFinEquiv_symm_apply_castAdd,
        Module.Basis.prod_apply,Function.comp_def,hrb,row]
    | inr a =>
      rw [finSumFinEquiv_apply_right,paddedLift_extra,paddedBasis_extra]
      simp [extBasis,Module.Basis.reindex_apply,finSumFinEquiv_symm_apply_natAdd,
        Module.Basis.prod_apply,Function.comp_def]
  rw [he]
  exact extBasis.linearIndependent

theorem paddedLift_block_mem {k r : ℕ} (s : ℕ) (p : PackState k r)
    (c : Fin k) (x : Fin k × Fin r) :
    paddedLabel s x ∈ packBlock (paddedLift s p) c ↔ x∈packBlock p c := by
  constructor
  · intro hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hx
    obtain ⟨j',rfl⟩ := finSumFinEquiv.surjective j
    cases j' with
    | inl a =>
      rw [finSumFinEquiv_apply_left,show (c,Fin.castAdd s a)=paddedLabel s (c,a) by rfl,
        paddedLift_original] at he
      have hx' : p (c,a)=x := by
        apply Prod.ext
        · exact congrArg (fun u : Fin k × Fin (r+s) => u.1) he
        · apply Fin.ext
          exact congrArg (fun u : Fin k × Fin (r+s) => u.2.val) he
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,hx'⟩
    | inr a =>
      rw [finSumFinEquiv_apply_right,paddedLift_extra] at he
      have hval := congrArg (fun u : Fin k × Fin (r+s) => u.2.val) he
      change r+a.val=x.2.val at hval
      have := x.2.isLt
      omega
  · intro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨Fin.castAdd s j,Finset.mem_univ _,?_⟩
    exact paddedLift_original s p (c,j)

theorem paddedProject_lift_block {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (s : ℕ)
    (p : PackState k r) (hp : packValid b p) (c : Fin k) :
    packBlock (paddedProject b (paddedLift s p) (paddedLift_valid b s p hp)) c=packBlock p c := by
  ext x
  rw [paddedProject_block_mem,paddedLift_block_mem]

/-- All moves on the padded fiber project to paths on the original fiber.
A padded edge may require additional within-block relabelings, which are legal
one-block moves. -/
theorem paddedProject_path {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r s : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (p q : PackState k (r+s)) (hp : packValid (paddedBasis b s) p)
    (hq : packValid (paddedBasis b s) q)
    (h : Relation.ReflTransGen (packStep (paddedBasis b s)) p q) :
    Relation.ReflTransGen (packStep b) (paddedProject b p hp) (paddedProject b q hq) := by
  induction h with
  | refl => exact .refl
  | tail h₁ h₂ ih =>
    exact (ih h₂.1).trans (paddedProject_path_step b _ _ h₂.1 h₂.2.1 h₂.2.2)

/-- Rectangular original fiber connectivity follows from connectivity of its
rank-padded fiber, with no assumptions about the direction of the path. -/
theorem rank_padding_connectivity {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (s : ℕ)
    (hpad : ∀ p q : PackState k (r+s), packValid (paddedBasis b s) p →
      packValid (paddedBasis b s) q →
      Relation.ReflTransGen (packStep (paddedBasis b s)) p q)
    (p q : PackState k r) (hp : packValid b p) (hq : packValid b q) :
    Relation.ReflTransGen (packStep b) p q := by
  have hp' := paddedLift_valid b s p hp
  have hq' := paddedLift_valid b s q hq
  have hpp := packBlock_equal_path b p (paddedProject b (paddedLift s p) hp') hp
    (paddedProject_valid b _ hp') (fun c => (paddedProject_lift_block b s p hp c).symm)
  have hpq := paddedProject_path b (paddedLift s p) (paddedLift s q) hp' hq'
    (hpad _ _ hp' hq')
  have hqq := packBlock_equal_path b (paddedProject b (paddedLift s q) hq') q
    (paddedProject_valid b _ hq') hq (paddedProject_lift_block b s q hq)
  exact hpp.trans (hpq.trans hqq)


theorem packColours_eq_block_image {n : ℕ} (p : PackState n n) (c : Fin n) :
    packColours p c = (packBlock p c).image Prod.fst := by
  simp [packColours,packBlock,Finset.image_image,Function.comp_def]

theorem packBlock_equal_defect {n : ℕ} (p q : PackState n n)
    (he : ∀ c, packBlock p c=packBlock q c) : packDefect p=packDefect q := by
  unfold packDefect
  apply Finset.sum_congr rfl
  intro c _
  rw [packColours_eq_block_image,packColours_eq_block_image,he c]

theorem packBlock_equal_defect_path {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n B : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (p q : PackState n n)
    (hp : packValid b p) (hq : packValid b q)
    (he : ∀ c, packBlock p c = packBlock q c) (hB : packDefect p ≤ B) :
    Relation.ReflTransGen (defectStep b B) p q := by
  let a (S : Finset (Fin n)) := alignRows p q S (fun c _ => he c)
  have hd (S : Finset (Fin n)) : packDefect (a S) ≤ B := by
    rw [packBlock_equal_defect _ q (alignRows_block_eq p q S _),
      ← packBlock_equal_defect p q he]
    exact hB
  have ha : ∀ S : Finset (Fin n), Relation.ReflTransGen (defectStep b B) p (a S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h : a ∅ = p := by apply Equiv.ext; intro x; simp [a,alignRows]
      rw [h]
    | @insert c S hc ih =>
      apply ih.tail
      refine ⟨⟨alignRows_valid b p q hp hq S _,alignRows_valid b p q hp hq (insert c S) _,?_⟩,
        hd S,hd (insert c S)⟩
      refine ⟨c,c,fun x hx _ => ?_⟩
      simp [a,alignRows,hx]
  have h : a Finset.univ = q := by apply Equiv.ext; intro x; simp [a,alignRows]
  simpa only [h] using ha Finset.univ

/-- Square quadratic connectivity entails every rectangular fiber with at least
as many input bases as dimension. The product module has universe max u v. -/
theorem squareQuadratic_implies_rectangular {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    (h : SquareQuadraticConnectivity.{u,max u v}) {k r : ℕ} (hrk : r≤k)
    (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r)
    (hp : packValid b p) (hq : packValid b q) :
    Relation.ReflTransGen (packStep b) p q := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hrk
  exact rank_padding_connectivity b s (h K (V × (Fin s → K)) (r+s) (paddedBasis b s)) p q hp hq

end NextRiemannChallenge.CampaignXXVII


namespace NextRiemannChallenge.CampaignXXVII
open scoped BigOperators

/-- Ordered vectors, with rows the three bases and columns their current ordering.
The example is uniform over every field, including characteristic two. -/
def greedyVectors (K : Type*) [Field K] : Fin 3 → Fin 3 → (Fin 3 → K) :=
  ![![![1,0,0],![0,1,0],![0,0,1]],
    ![![0,0,1],![0,1,0],![1,0,0]],
    ![![0,1,1],![0,1,0],![1,0,0]]]

theorem greedyVectors_row_independent (K : Type*) [Field K] (r : Fin 3) :
    LinearIndependent K (greedyVectors K r) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  fin_cases r <;>
    simp [Fin.sum_univ_three,greedyVectors,Pi.smul_apply,Finset.sum_apply] at h0 h1 h2 <;>
    fin_cases i <;> (first | change g 0 = 0 | change g 1 = 0 | change g 2 = 0)
  all_goals first
    | assumption
    | linear_combination h1-h2

noncomputable def greedyBasis (K : Type*) [Field K] (r : Fin 3) :
    Module.Basis (Fin 3) K (Fin 3 → K) :=
  Module.Basis.mk (greedyVectors_row_independent K r)
    (by
      apply le_of_eq
      symm
      apply (greedyVectors_row_independent K r).span_eq_top_of_card_eq_finrank
      simp)

theorem greedyBasis_apply (K : Type*) [Field K] (r i : Fin 3) :
    greedyBasis K r i = greedyVectors K r i := by
  simp [greedyBasis]

/-- The tempting first transversal is itself a genuine vector-space basis. -/
theorem greedy_first_independent (K : Type*) [Field K] :
    LinearIndependent K (fun r : Fin 3 => greedyBasis K r 0) := by
  classical
  simp_rw [greedyBasis_apply]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [Fin.sum_univ_three,greedyVectors,Pi.smul_apply,Finset.sum_apply] at h0 h1 h2
  fin_cases i <;> (first | change g 0 = 0 | change g 1 = 0 | change g 2 = 0)
  all_goals first
    | assumption
    | linear_combination h2-h1

/-- The first greedy choice cannot be extended to a full set of rainbow bases.
The column carrying the first row's e₂ has another vector from {e₁,e₂} in each
of its remaining two rows, so two rows coincide. -/
theorem greedy_first_deadEnd (K : Type*) [Field K]
    (σ : Fin 3 → Equiv.Perm (Fin 3))
    (hσ : ∀ r, σ r 0 = 0) :
    ¬ ∀ c : Fin 3, LinearIndependent K (fun r : Fin 3 => greedyBasis K r (σ r c)) := by
  classical
  intro h
  let j := (σ 0).symm 1
  have hj : σ 0 j = 1 := (σ 0).apply_symm_apply 1
  have hj0 : j ≠ 0 := by
    intro e
    rw [e,hσ] at hj
    exact (by decide : (0 : Fin 3) ≠ 1) hj
  have hn (r : Fin 3) : σ r j ≠ 0 := by
    intro e
    apply hj0
    exact (σ r).injective (e.trans (hσ r).symm)
  have hs (r : Fin 3) : σ r j = 1 ∨ σ r j = 2 := by
    have he := hn r
    generalize σ r j = v at he ⊢
    fin_cases v <;> simp_all
  have hi := (h j).injective
  rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2
  · have e := hi (a₁:=0) (a₂:=1) (by simp [greedyBasis_apply,greedyVectors,hj,h1])
    exact (by decide : (0 : Fin 3) ≠ 1) e
  · have e := hi (a₁:=0) (a₂:=1) (by simp [greedyBasis_apply,greedyVectors,hj,h1])
    exact (by decide : (0 : Fin 3) ≠ 1) e
  · have e := hi (a₁:=0) (a₂:=2) (by simp [greedyBasis_apply,greedyVectors,hj,h2])
    exact (by decide : (0 : Fin 3) ≠ 2) e
  · have e := hi (a₁:=1) (a₂:=2) (by simp [greedyBasis_apply,greedyVectors,h1,h2])
    exact (by decide : (1 : Fin 3) ≠ 2) e

/-- Reassign two rows; this yields a complete rainbow basis tuple. -/
def greedySuccess : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1]

theorem greedy_success_independent (K : Type*) [Field K] (c : Fin 3) :
    LinearIndependent K (fun r : Fin 3 => greedyBasis K r (greedySuccess r c)) := by
  classical
  simp_rw [greedyBasis_apply]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  fin_cases c <;>
    simp [Fin.sum_univ_three,greedyVectors,greedySuccess,Equiv.swap_apply_def,Pi.smul_apply,Finset.sum_apply]
      at h0 h1 h2 <;>
    fin_cases i <;> (first | change g 0 = 0 | change g 1 = 0 | change g 2 = 0)
  all_goals first
    | assumption
    | linear_combination h1-h2

def GreedyCalibration (K : Type*) [Field K] : Prop :=
    (∃ b : Fin 3 → Module.Basis (Fin 3) K (Fin 3 → K),
      LinearIndependent K (fun r => b r 0) ∧
      (∀ σ : Fin 3 → Equiv.Perm (Fin 3), (∀ r, σ r 0 = 0) →
        ¬ ∀ c : Fin 3, LinearIndependent K (fun r => b r (σ r c))) ∧
      (∃ σ : Fin 3 → Equiv.Perm (Fin 3),
        ∀ c : Fin 3, LinearIndependent K (fun r => b r (σ r c))))

theorem greedy_actual_rainbow_calibration (K : Type*) [Field K] :
    GreedyCalibration K :=
  ⟨greedyBasis K, greedy_first_independent K, greedy_first_deadEnd K,
    greedySuccess,greedy_success_independent K⟩

theorem greedy_ZMod2_calibration : GreedyCalibration (ZMod 2) := greedy_actual_rainbow_calibration (ZMod 2)
theorem greedy_rat_calibration : GreedyCalibration ℚ := greedy_actual_rainbow_calibration ℚ

end NextRiemannChallenge.CampaignXXVII


namespace NextRiemannChallenge.CampaignXXVII

/-- The seven nonzero binary vectors, also interpreted over arbitrary coefficient rings. -/
def fanoColumns (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 7) R :=
  !![1,0,0,1,1,0,1;
     0,1,0,1,0,1,1;
     0,0,1,0,1,1,1]

def fanoMinor (R : Type*) [Zero R] [One R] (i j k : Fin 7) :
    Matrix (Fin 3) (Fin 3) R := fun a b => fanoColumns R a (![i,j,k] b)

/-- The six characteristic-independent lines of the binary incidence pattern. -/
def fanoSixLines (i j k : Fin 7) : Prop :=
  (i=0 ∧ j=1 ∧ k=3) ∨ (i=0 ∧ j=2 ∧ k=4) ∨
  (i=1 ∧ j=2 ∧ k=5) ∨ (i=0 ∧ j=5 ∧ k=6) ∨
  (i=1 ∧ j=4 ∧ k=6) ∨ (i=2 ∧ j=3 ∧ k=6)

def fanoSeventhLine (i j k : Fin 7) : Prop := i=3 ∧ j=4 ∧ k=5

theorem fanoBasis_det (R : Type*) [CommRing R] :
    (fanoMinor R 0 1 2).det=1 := by
  simp [fanoMinor,fanoColumns,Matrix.det_fin_three]

theorem fanoSeventh_det (R : Type*) [CommRing R] :
    (fanoMinor R 3 4 5).det = -(2:R) := by
  norm_num [fanoMinor,fanoColumns,Matrix.det_fin_three]

/-- The unsigned six-term permanent, explicitly typed on genuine 3×3 matrices. -/
def permanent3 {R : Type*} [CommSemiring R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 +
  A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
  A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0

theorem fanoSeventh_permanent (R : Type*) [CommSemiring R] :
    permanent3 (fanoMinor R 3 4 5) = 2 := by
  simp [permanent3,fanoMinor,fanoColumns]
  norm_num

theorem fanoMinor_cast (R : Type*) [CommRing R] (i j k : Fin 7) :
    (fanoMinor ℤ i j k).map (Int.castRingHom R) = fanoMinor R i j k := by
  have h (a : Fin 3) (b : Fin 7) :
      (fanoColumns ℤ a b:R)=fanoColumns R a b := by
    fin_cases a <;> fin_cases b <;> norm_num [fanoColumns]
  ext a b
  exact h a (![i,j,k] b)

theorem fanoMinor_det_cast (R : Type*) [CommRing R] (i j k : Fin 7) :
    (fanoMinor R i j k).det=((fanoMinor ℤ i j k).det:R) := by
  rw [← fanoMinor_cast R i j k]
  exact ((Int.castRingHom R).map_det (fanoMinor ℤ i j k)).symm

set_option maxHeartbeats 4000000 in
/-- Complete increasing-triple classification, separating six universally singular lines,
one determinant −2 line, and twenty-eight unimodular bases. -/
theorem fanoMinor_integer_profile (i j k : Fin 7) (hij : i<j) (hjk : j<k) :
    (fanoSixLines i j k ∧ (fanoMinor ℤ i j k).det=0) ∨
    (fanoSeventhLine i j k ∧ (fanoMinor ℤ i j k).det = -2) ∨
    (¬fanoSixLines i j k ∧ ¬fanoSeventhLine i j k ∧
      ((fanoMinor ℤ i j k).det=1 ∨ (fanoMinor ℤ i j k).det = -1)) := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> fin_cases k <;> norm_num at hjk <;>
    norm_num [fanoSixLines,fanoSeventhLine,fanoMinor,fanoColumns,Matrix.det_fin_three]

theorem fanoLines_disjoint (i j k : Fin 7) :
    ¬ (fanoSixLines i j k ∧ fanoSeventhLine i j k) := by
  rintro ⟨h,hs⟩
  rcases hs with ⟨rfl,rfl,rfl⟩
  norm_num [fanoSixLines] at h

theorem fanoMinor_singular_iff (K : Type*) [Field K]
    (i j k : Fin 7) (hij : i<j) (hjk : j<k) :
    (fanoMinor K i j k).det=0 ↔
      fanoSixLines i j k ∨ (fanoSeventhLine i j k ∧ (2:K)=0) := by
  rw [fanoMinor_det_cast]
  rcases fanoMinor_integer_profile i j k hij hjk with ⟨h,hd⟩|⟨h,hd⟩|⟨h1,h2,hd|hd⟩
  · simp [h,hd]
  · have hn : ¬fanoSixLines i j k := fun he => fanoLines_disjoint i j k ⟨he,h⟩
    simp [h,hd,hn]
  · simp [h1,h2,hd]
  · simp [h1,h2,hd]

theorem fanoSeventh_singular_char2 :
    (fanoMinor (ZMod 2) 3 4 5).det=0 := by
  rw [fanoSeventh_det]
  decide

theorem fanoSeventh_nonsingular_char3 :
    (fanoMinor (ZMod 3) 3 4 5).det ≠ 0 := by
  rw [fanoSeventh_det]
  decide

theorem fanoSeventh_nonsingular_rat :
    (fanoMinor ℚ 3 4 5).det ≠ 0 := by
  rw [fanoSeventh_det]
  norm_num

/-- The nonzero-coordinate Fano incidence constraints, after normalizing the initial
basis to e₁,e₂,e₃, force characteristic two. No matrix-search hypothesis is used. -/
theorem fanoNormalized_incidence_forces_two (K : Type*) [Field K]
    (a b c d e f g h i : K)
    (ha : a≠0) (hd : d≠0) (he : e≠0)
    (hg : g≠0) (hh : h≠0) (hi : i≠0)
    (h0 : a*h=b*g) (h1 : d*g=c*i) (h2 : e*i=f*h)
    (h3 : a*d*e+b*c*f=0) : (2:K)=0 := by
  have hp : (a*d*e)*(g*h*i)=(b*c*f)*(g*h*i) := by
    calc
      _ = (a*h)*(d*g)*(e*i) := by ring
      _ = (b*g)*(c*i)*(f*h) := by rw [h0,h1,h2]
      _ = _ := by ring
  have hcancel := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hg hh) hi) hp
  have ht : (2:K)*(a*d*e)=0 := by linear_combination h3 + hcancel
  exact (mul_eq_zero.mp ht).resolve_right (mul_ne_zero (mul_ne_zero ha hd) he)

theorem det_permanent_defect3 (R : Type*) [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    A.det - permanent3 A =
      -(2:R)*(A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2 +
        A 0 2 * A 1 1 * A 2 0) := by
  rw [Matrix.det_fin_three]
  unfold permanent3
  ring

theorem det_eq_permanent3_of_two_zero (R : Type*) [CommRing R]
    (h : (2:R)=0) (A : Matrix (Fin 3) (Fin 3) R) :
    A.det = permanent3 A := by
  apply sub_eq_zero.mp
  rw [det_permanent_defect3,h,neg_zero,zero_mul]

/-- Explicit normalized representation of the Fano incidence configuration. -/
def fanoNormalizedColumns {K : Type*} [Zero K] [One K]
    (a b c d e f g h i : K) : Matrix (Fin 3) (Fin 7) K :=
  !![1,0,0,a,c,0,g;0,1,0,b,0,e,h;0,0,1,0,d,f,i]

def fanoSelectTriple {K : Type*} (A : Matrix (Fin 3) (Fin 7) K)
    (i j k : Fin 7) : Matrix (Fin 3) (Fin 3) K := fun u v => A u (![i,j,k] v)

theorem fanoNormalized_matrix_forces_two (K : Type*) [Field K]
    (a b c d e f g h i : K)
    (ha : a≠0) (hd : d≠0) (he : e≠0)
    (hg : g≠0) (hh : h≠0) (hi : i≠0)
    (h0 : (fanoSelectTriple (fanoNormalizedColumns a b c d e f g h i) 2 3 6).det=0)
    (h1 : (fanoSelectTriple (fanoNormalizedColumns a b c d e f g h i) 1 4 6).det=0)
    (h2 : (fanoSelectTriple (fanoNormalizedColumns a b c d e f g h i) 0 5 6).det=0)
    (h3 : (fanoSelectTriple (fanoNormalizedColumns a b c d e f g h i) 3 4 5).det=0) :
    (2:K)=0 := by
  simp [fanoSelectTriple,fanoNormalizedColumns,Matrix.det_fin_three] at h0 h1 h2 h3
  apply fanoNormalized_incidence_forces_two K a b c d e f g h i ha hd he hg hh hi
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2
  · linear_combination -h3

theorem fanoMinor_li_iff (K : Type*) [Field K]
    (i j k : Fin 7) (hij : i<j) (hjk : j<k) :
    LinearIndependent K (fanoMinor K i j k).col ↔
      ¬ (fanoSixLines i j k ∨ (fanoSeventhLine i j k ∧ (2:K)=0)) := by
  rw [Matrix.linearIndependent_col_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact not_congr (fanoMinor_singular_iff K i j k hij hjk)

theorem fanoSeventh_dependent_char2 :
    ¬LinearIndependent (ZMod 2) (fanoMinor (ZMod 2) 3 4 5).col := by
  rw [Matrix.linearIndependent_col_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  simp [fanoSeventh_singular_char2]

theorem fanoSeventh_li_char3 :
    LinearIndependent (ZMod 3) (fanoMinor (ZMod 3) 3 4 5).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero fanoSeventh_nonsingular_char3

theorem fanoSeventh_li_rat :
    LinearIndependent ℚ (fanoMinor ℚ 3 4 5).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero fanoSeventh_nonsingular_rat

theorem fanoBasis_li (K : Type*) [Field K] :
    LinearIndependent K (fanoMinor K 0 1 2).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero (by rw [fanoBasis_det]; exact one_ne_zero)

set_option maxHeartbeats 4000000 in
theorem fanoPair_extend_unimodular (i j : Fin 7) (h : i≠j) :
    ∃ k : Fin 7, (fanoMinor ℤ i j k).det=1 ∨ (fanoMinor ℤ i j k).det = -1 := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    first
    | refine ⟨0,?_⟩; norm_num [fanoMinor,fanoColumns,Matrix.det_fin_three]; done
    | refine ⟨1,?_⟩; norm_num [fanoMinor,fanoColumns,Matrix.det_fin_three]; done
    | refine ⟨2,?_⟩; norm_num [fanoMinor,fanoColumns,Matrix.det_fin_three]

theorem fanoPair_li (K : Type*) [Field K] (i j : Fin 7) (h : i≠j) :
    LinearIndependent K (fun t : Fin 2 => (fanoColumns K).col (![i,j] t)) := by
  obtain ⟨k,hk⟩ := fanoPair_extend_unimodular i j h
  have hd : (fanoMinor K i j k).det ≠0 := by
    rw [fanoMinor_det_cast]
    rcases hk with hk|hk <;> simp [hk]
  let emb : Fin 2 → Fin 3 := fun t => ⟨t.val,by omega⟩
  have he : Function.Injective emb := fun a b h => Fin.ext (congrArg (fun x : Fin 3 => x.val) h)
  have H := (Matrix.linearIndependent_cols_of_det_ne_zero hd).comp emb he
  have hEq : (fun t : Fin 2 => (fanoMinor K i j k).col (emb t)) =
      (fun t : Fin 2 => (fanoColumns K).col (![i,j] t)) := by
    funext t
    fin_cases t <;> rfl
  exact hEq ▸ H

theorem fanoSelectTriple_mul {K : Type*} [CommRing K]
    (P : Matrix (Fin 3) (Fin 3) K) (A : Matrix (Fin 3) (Fin 7) K) (i j k : Fin 7) :
    fanoSelectTriple (P*A) i j k = P*fanoSelectTriple A i j k := by
  ext u v
  rfl

/-- Arbitrary field representations of the full Fano incidence profile force
characteristic two, not just the displayed binary coordinates. -/
theorem arbitraryFano_requires_two (K : Type*) [Field K]
    (A : Matrix (Fin 3) (Fin 7) K)
    (h : ∀ i j k : Fin 7, i<j → j<k →
      ((fanoSelectTriple A i j k).det=0 ↔ fanoSixLines i j k ∨ fanoSeventhLine i j k)) :
    (2:K)=0 := by
  let B := fanoSelectTriple A 0 1 2
  have hB : B.det≠0 := by
    intro hz
    have H := (h 0 1 2 (by decide) (by decide)).mp hz
    norm_num [fanoSixLines,fanoSeventhLine] at H
  let N : Matrix (Fin 3) (Fin 7) K := B⁻¹*A
  have hbase : fanoSelectTriple N 0 1 2 = 1 := by
    change fanoSelectTriple (B⁻¹*A) 0 1 2 = 1
    rw [fanoSelectTriple_mul]
    exact Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hN (i j k : Fin 7) (hij : i<j) (hjk : j<k) :
      (fanoSelectTriple N i j k).det=0 ↔ fanoSixLines i j k ∨ fanoSeventhLine i j k := by
    change (fanoSelectTriple (B⁻¹*A) i j k).det=0 ↔ _
    rw [fanoSelectTriple_mul,Matrix.det_mul,mul_eq_zero]
    have hInv : B⁻¹.det≠0 :=
      (Matrix.isUnit_nonsing_inv_det B (isUnit_iff_ne_zero.mpr hB)).ne_zero
    simp only [hInv,false_or,h i j k hij hjk]
  have n0 (r : Fin 3) : N r 0=(1 : Matrix (Fin 3) (Fin 3) K) r 0 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M r 0) hbase
  have n1 (r : Fin 3) : N r 1=(1 : Matrix (Fin 3) (Fin 3) K) r 1 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M r 1) hbase
  have n2 (r : Fin 3) : N r 2=(1 : Matrix (Fin 3) (Fin 3) K) r 2 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M r 2) hbase
  have line013 := (hN 0 1 3 (by decide) (by decide)).mpr (by norm_num [fanoSixLines])
  have line024 := (hN 0 2 4 (by decide) (by decide)).mpr (by norm_num [fanoSixLines])
  have line125 := (hN 1 2 5 (by decide) (by decide)).mpr (by norm_num [fanoSixLines])
  have z23 : N 2 3=0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n0,n1,Matrix.one_apply] using line013
  have z14 : N 1 4=0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n0,n2,Matrix.one_apply] using line024
  have z05 : N 0 5=0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n1,n2,Matrix.one_apply] using line125
  have nz123 : (fanoSelectTriple N 1 2 3).det ≠0 := by
    intro hz
    have H := (hN 1 2 3 (by decide) (by decide)).mp hz
    norm_num [fanoSixLines,fanoSeventhLine] at H
  have nz014 : (fanoSelectTriple N 0 1 4).det ≠0 := by
    intro hz
    have H := (hN 0 1 4 (by decide) (by decide)).mp hz
    norm_num [fanoSixLines,fanoSeventhLine] at H
  have nz025 : (fanoSelectTriple N 0 2 5).det ≠0 := by
    intro hz
    have H := (hN 0 2 5 (by decide) (by decide)).mp hz
    norm_num [fanoSixLines,fanoSeventhLine] at H
  have nz126 : (fanoSelectTriple N 1 2 6).det ≠0 := by
    intro hz
    have H := (hN 1 2 6 (by decide) (by decide)).mp hz
    norm_num [fanoSixLines,fanoSeventhLine] at H
  have nz026 : (fanoSelectTriple N 0 2 6).det ≠0 := by
    intro hz
    have H := (hN 0 2 6 (by decide) (by decide)).mp hz
    norm_num [fanoSixLines,fanoSeventhLine] at H
  have nz016 : (fanoSelectTriple N 0 1 6).det ≠0 := by
    intro hz
    have H := (hN 0 1 6 (by decide) (by decide)).mp hz
    norm_num [fanoSixLines,fanoSeventhLine] at H
  have na : N 0 3≠0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n1,n2,Matrix.one_apply] using nz123
  have nd : N 2 4≠0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n0,n1,Matrix.one_apply] using nz014
  have ne : N 1 5≠0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n0,n2,Matrix.one_apply] using nz025
  have ng : N 0 6≠0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n1,n2,Matrix.one_apply] using nz126
  have nh : N 1 6≠0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n0,n2,Matrix.one_apply] using nz026
  have ni : N 2 6≠0 := by
    simpa [fanoSelectTriple,Matrix.det_fin_three,n0,n1,Matrix.one_apply] using nz016
  have hshape : N = fanoNormalizedColumns (N 0 3) (N 1 3) (N 0 4) (N 2 4)
      (N 1 5) (N 2 5) (N 0 6) (N 1 6) (N 2 6) := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [fanoNormalizedColumns,n0,n1,n2,z23,z14,z05]
  apply fanoNormalized_matrix_forces_two K _ _ _ _ _ _ _ _ _ na nd ne ng nh ni
  · rw [← hshape]
    exact (hN 2 3 6 (by decide) (by decide)).mpr (by norm_num [fanoSixLines])
  · rw [← hshape]
    exact (hN 1 4 6 (by decide) (by decide)).mpr (by norm_num [fanoSixLines])
  · rw [← hshape]
    exact (hN 0 5 6 (by decide) (by decide)).mpr (by norm_num [fanoSixLines])
  · rw [← hshape]
    exact (hN 3 4 5 (by decide) (by decide)).mpr (by norm_num [fanoSeventhLine])

theorem fanoRepresentation_iff (K : Type*) [Field K] :
    (∃ A : Matrix (Fin 3) (Fin 7) K,
      ∀ i j k : Fin 7, i<j → j<k →
        ((fanoSelectTriple A i j k).det=0 ↔ fanoSixLines i j k ∨ fanoSeventhLine i j k)) ↔
      (2:K)=0 := by
  constructor
  · rintro ⟨A,hA⟩
    exact arbitraryFano_requires_two K A hA
  · intro h
    refine ⟨fanoColumns K,fun i j k hij hjk => ?_⟩
    change (fanoMinor K i j k).det=0 ↔ _
    simpa [h] using fanoMinor_singular_iff K i j k hij hjk

theorem nonFano_explicit_profile (K : Type*) [Field K] (h : (2:K)≠0)
    (i j k : Fin 7) (hij : i<j) (hjk : j<k) :
    (fanoSelectTriple (fanoColumns K) i j k).det=0 ↔ fanoSixLines i j k := by
  change (fanoMinor K i j k).det=0 ↔ _
  simpa [h] using fanoMinor_singular_iff K i j k hij hjk

end NextRiemannChallenge.CampaignXXVII


namespace NextRiemannChallenge.CampaignXXVII
universe u v

/-- Conservation of labelled occurrences prevents exactly one bad block
when all the other blocks are already rainbow. -/
theorem packRainbow_of_other_blocks {n : ℕ} (p : PackState n n) (c : Fin n)
    (h : ∀ d : Fin n, d ≠ c → Function.Bijective (fun j : Fin n => (p (d,j)).1)) :
    packRainbow p := by
  intro d
  by_cases hd : d=c
  · subst d
    suffices hs : Function.Surjective (fun j : Fin n => (p (c,j)).1) from
      ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
    intro r
    by_contra hr
    push Not at hr
    let f : Fin n → Fin n := fun j => (p.symm (r,j)).1
    have hf (j : Fin n) : f j ≠ c := by
      intro he
      apply hr (p.symm (r,j)).2
      have hp := p.apply_symm_apply (r,j)
      have hh : p.symm (r,j) = (c,(p.symm (r,j)).2) := Prod.ext he rfl
      rw [hh] at hp
      exact congrArg Prod.fst hp
    have hfi : Function.Injective f := by
      intro i j hij
      let a := p.symm (r,i)
      let b := p.symm (r,j)
      have ha : p a = (r,i) := p.apply_symm_apply _
      have hb : p b = (r,j) := p.apply_symm_apply _
      have he : a.1=b.1 := hij
      have hs : a.2=b.2 := (h a.1 (hf i)).1 (by
        have ha' := congrArg Prod.fst ha
        have hb' := congrArg Prod.fst hb
        change (p (a.1,a.2)).1 = r at ha'
        change (p (b.1,b.2)).1 = r at hb'
        change (p (a.1,a.2)).1 = (p (a.1,b.2)).1
        rw [ha',he,hb'])
      have hab : a=b := Prod.ext he hs
      have hval := congrArg p hab
      rw [ha,hb] at hval
      exact congrArg Prod.snd hval
    obtain ⟨j,hj⟩ := (Finite.surjective_of_injective hfi) c
    exact hf j hj
  · exact h d hd

theorem packDefect_two_terms {n : ℕ} (p : PackState n n) (c d : Fin n) (hcd : c≠d) :
    (n-(packColours p c).card) + (n-(packColours p d).card) ≤ packDefect p := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun c : Fin n => n-(packColours p c).card)
    (s := {c,d}) (t := Finset.univ) (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [hcd,packDefect] using h

theorem packDefect_le_one_rainbow {n : ℕ} (p : PackState n n) (h : packDefect p≤1) :
    packRainbow p := by
  classical
  by_contra hr
  unfold packRainbow at hr
  push Not at hr
  obtain ⟨c,hc⟩ := hr
  have hcc : 0 < n-(packColours p c).card := by
    have hh := packColours_card_le p c
    have hne : (packColours p c).card ≠ n := fun he => hc ((packColours_full_iff p c).mp he)
    omega
  have ho : ∀ d : Fin n, d≠c → Function.Bijective (fun j : Fin n => (p (d,j)).1) := by
    intro d hdc
    have ht := packDefect_two_terms p c d hdc.symm
    have hd := packColours_card_le p d
    exact (packColours_full_iff p d).mp (by omega)
  exact hc (packRainbow_of_other_blocks p c ho c)

theorem packDefect_ne_one {n : ℕ} (p : PackState n n) : packDefect p ≠ 1 := by
  intro h
  have h0 := (packDefect_zero_iff p).mpr (packDefect_le_one_rainbow p (by omega))
  omega

theorem defectPath_one_to_zero {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {b : Fin n → Module.Basis (Fin n) K V} {p q : PackState n n}
    (h : Relation.ReflTransGen (defectStep b 1) p q) :
    Relation.ReflTransGen (defectStep b 0) p q := by
  apply Relation.ReflTransGen.mono (r := defectStep b 1) (p := defectStep b 0) ?_ p q h
  intro x y hxy
  exact ⟨hxy.1, Nat.le_of_eq ((packDefect_zero_iff x).mpr (packDefect_le_one_rainbow x hxy.2.1)),
    Nat.le_of_eq ((packDefect_zero_iff y).mpr (packDefect_le_one_rainbow y hxy.2.2))⟩

/-- Identical standard bases are the Latin-square submodel. Direction
labels, not repeated vector values, determine linear independence. -/
noncomputable def latinBases (K : Type u) [Field K] (n : ℕ) :
    Fin n → Module.Basis (Fin n) K (Fin n → K) := fun _ => Pi.basisFun K (Fin n)

theorem latinValid_iff_directions (K : Type u) [Field K] {n : ℕ} (p : PackState n n) :
    packValid (latinBases K n) p ↔
      ∀ c : Fin n, Function.Injective (fun j : Fin n => (p (c,j)).2) := by
  constructor
  · intro h c i j hij
    apply (h c).injective
    change Pi.basisFun K (Fin n) (p (c,i)).2 = Pi.basisFun K (Fin n) (p (c,j)).2
    change (p (c,i)).2 = (p (c,j)).2 at hij
    rw [hij]
  · intro h c
    exact (Pi.basisFun K (Fin n)).linearIndependent.comp _ (h c)

def latinCyclic : PackState 3 3 where
  toFun x := (x.2,x.1+x.2)
  invFun x := (x.2-x.1,x.1)
  left_inv := by decide
  right_inv := by decide

def latinFirst : PackState 3 3 :=
  latinCyclic.trans (Equiv.swap (0,0) (2,0))

def latinSecond : PackState 3 3 :=
  latinFirst.trans (Equiv.swap (2,2) (0,2))

def latinThird : PackState 3 3 :=
  latinSecond.trans (Equiv.swap (0,1) (2,1))

def cyclicPacking (p : PackState 3 3) : Prop :=
  ∀ c : Fin 3, ∃ a : Fin 3, ∀ j : Fin 3, (p (c,j)).2 = (p (c,j)).1+a

theorem latinCyclic_cyclic : cyclicPacking latinCyclic := by
  unfold cyclicPacking
  decide

theorem latinThird_not_cyclic : ¬ cyclicPacking latinThird := by
  unfold cyclicPacking
  decide

theorem latinCyclic_valid (K : Type u) [Field K] : packValid (latinBases K 3) latinCyclic := by
  rw [latinValid_iff_directions]
  decide

theorem latinFirst_valid (K : Type u) [Field K] : packValid (latinBases K 3) latinFirst := by
  rw [latinValid_iff_directions]
  decide

theorem latinSecond_valid (K : Type u) [Field K] : packValid (latinBases K 3) latinSecond := by
  rw [latinValid_iff_directions]
  decide

theorem latinThird_valid (K : Type u) [Field K] : packValid (latinBases K 3) latinThird := by
  rw [latinValid_iff_directions]
  decide

theorem latin_path_defects :
    packDefect latinCyclic=0 ∧ packDefect latinFirst=2 ∧
    packDefect latinSecond=2 ∧ packDefect latinThird=0 := by decide

theorem latin_move_first : twoBlockMove latinCyclic latinFirst := by
  refine ⟨0,1,?_⟩
  decide

theorem latin_move_second : twoBlockMove latinFirst latinSecond := by
  refine ⟨0,2,?_⟩
  decide

theorem latin_move_third : twoBlockMove latinSecond latinThird := by
  refine ⟨1,2,?_⟩
  decide

theorem latin_two_defect_path (K : Type u) [Field K] :
    Relation.ReflTransGen (defectStep (latinBases K 3) 2) latinCyclic latinThird := by
  have h1 : defectStep (latinBases K 3) 2 latinCyclic latinFirst :=
    ⟨⟨latinCyclic_valid K,latinFirst_valid K,latin_move_first⟩,by decide,by decide⟩
  have h2 : defectStep (latinBases K 3) 2 latinFirst latinSecond :=
    ⟨⟨latinFirst_valid K,latinSecond_valid K,latin_move_second⟩,by decide,by decide⟩
  have h3 : defectStep (latinBases K 3) 2 latinSecond latinThird :=
    ⟨⟨latinSecond_valid K,latinThird_valid K,latin_move_third⟩,by decide,by decide⟩
  exact ((Relation.ReflTransGen.single h1).tail h2).tail h3

/-- A three-point permutation avoiding a given cyclic shift is another
cyclic shift. This exhausts 3×3 finite function assignments, not matroid
oracle outputs, and is checked directly by kernel reduction. -/
theorem fin3_avoid_shift :
    ∀ (a : Fin 3) (f : Fin 3 → Fin 3), Function.Injective f →
      (∀ i, f i ≠ i+a) → ∃ b : Fin 3, ∀ i, f i=i+b := by decide

theorem fin3_third_block (a b : Fin 3) : ∃ c : Fin 3, c≠a ∧ c≠b := by
  fin_cases a <;> fin_cases b <;> decide

theorem cyclicPacking_preserved_zero_move (K : Type u) [Field K]
    {p q : PackState 3 3} (hp : cyclicPacking p)
    (hq : packValid (latinBases K 3) q) (hr : packRainbow q)
    (hm : twoBlockMove p q) : cyclicPacking q := by
  classical
  obtain ⟨a,b,hm⟩ := hm
  obtain ⟨c,hca,hcb⟩ := fin3_third_block a b
  obtain ⟨d,hd⟩ := hp c
  have hc (j : Fin 3) : (q (c,j)).2 = (q (c,j)).1+d := by
    rw [← hm (c,j) hca hcb]
    exact hd j
  intro u
  by_cases hu : u=c
  · subst u; exact ⟨d,hc⟩
  · let e := packColourEquiv q hr u
    let f : Fin 3 → Fin 3 := fun r => (q (u,e.symm r)).2
    have hi : Function.Injective f :=
      ((latinValid_iff_directions K q).mp hq u).comp e.symm.injective
    have ha : ∀ r, f r ≠ r+d := by
      intro r he
      obtain ⟨j,hj⟩ := (hr c).2 r
      change (q (c,j)).1 = r at hj
      have he' : (q (u,e.symm r)).2 = r+d := he
      have hd' : (q (u,e.symm r)).1 = r := packColourEquiv_label q hr r u
      have hh : q (u,e.symm r)=q (c,j) := Prod.ext (hd'.trans hj.symm) (by rw [hc j,hj]; exact he')
      exact hu (congrArg Prod.fst (q.injective hh))
    obtain ⟨a,ha⟩ := fin3_avoid_shift d f hi ha
    refine ⟨a,fun j => ?_⟩
    have h := ha (e j)
    change (q (u,e.symm (e j))).2 = e j+a at h
    rw [Equiv.symm_apply_apply] at h
    exact h

theorem cyclicPacking_preserved_zero_path (K : Type u) [Field K] {p q : PackState 3 3}
    (hp : cyclicPacking p)
    (h : Relation.ReflTransGen (defectStep (latinBases K 3) 0) p q) :
    cyclicPacking q := by
  induction h with
  | refl => exact hp
  | tail _ hstep ih =>
    exact cyclicPacking_preserved_zero_move K ih hstep.1.2.1
      ((packDefect_zero_iff _).mp (Nat.eq_zero_of_le_zero hstep.2.2)) hstep.1.2.2

theorem latin_no_zero_defect_path (K : Type u) [Field K] :
    ¬ Relation.ReflTransGen (defectStep (latinBases K 3) 0) latinCyclic latinThird :=
  fun h => latinThird_not_cyclic (cyclicPacking_preserved_zero_path K latinCyclic_cyclic h)

theorem latin_no_one_defect_path (K : Type u) [Field K] :
    ¬ Relation.ReflTransGen (defectStep (latinBases K 3) 1) latinCyclic latinThird :=
  fun h => latin_no_zero_defect_path K (defectPath_one_to_zero h)

/-- The lower allowance is refuted even for parallel-copy standard
bases over every field. This does not refute the selected +2 law. -/
theorem oneDefectNormalForm_refuted :
    ¬ RainbowNormalForm.{0,0} (fun _ => 1) := by
  intro h
  obtain ⟨z,_,_,hp,hq⟩ := normalForm_pair_path h ℚ (Fin 3 → ℚ) 3
    (latinBases ℚ 3) latinCyclic latinThird (latinCyclic_valid ℚ) (latinThird_valid ℚ)
  have he : max (packDefect latinCyclic) (packDefect latinThird) + (fun _ : ℕ => 1) 3 = 1 := by decide
  rw [he] at hp hq
  exact latin_no_one_defect_path ℚ (hp.trans hq)

end NextRiemannChallenge.CampaignXXVII


namespace NextRiemannChallenge.CampaignXXVII
universe u

/-- Six permutations in the lexicographic order of their image triples. -/
def perm3Catalogue (i : Fin 6) : Equiv.Perm (Fin 3) :=
  if i=0 then Equiv.refl _ else
  if i=1 then Equiv.swap 1 2 else
  if i=2 then Equiv.swap 0 1 else
  if i=3 then (Equiv.swap 0 1).trans (Equiv.swap 0 2) else
  if i=4 then (Equiv.swap 0 2).trans (Equiv.swap 0 1) else Equiv.swap 0 2

theorem perm3Catalogue_complete : ∀ e : Equiv.Perm (Fin 3), ∃ i, perm3Catalogue i=e := by
  decide

def latinCodeDigit (i : Fin 216) (d : Fin 3) : Fin 6 :=
  ⟨i.val / 6^d.val % 6, Nat.mod_lt _ (by decide)⟩

def latinCodeState (i : Fin 216) : PackState 3 3 where
  toFun x := (perm3Catalogue (latinCodeDigit i x.2) x.1,x.2)
  invFun x := ((perm3Catalogue (latinCodeDigit i x.2)).symm x.1,x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem latinCodeState_valid (K : Type u) [Field K] (i : Fin 216) :
    packValid (latinBases K 3) (latinCodeState i) := by
  rw [latinValid_iff_directions]
  intro c
  exact Function.injective_id

def latinCodeRoot : Fin 216 := 22

theorem latinCodeRoot_rainbow : packRainbow (latinCodeState latinCodeRoot) :=
  (packDefect_zero_iff _).mp (by decide)

def latinParentTable : List (Fin 216) :=
  [1,13,8,9,10,11,8,10,10,8,22,10,13,16,16,13,22,16,19,22,22,9,22,22,25,13,8,9,10,11,31,19,20,27,22,23,38,39,39,51,38,39,54,7,8,9,10,11,53,13,51,15,16,17,48,19,20,51,22,23,48,25,26,27,52,29,54,31,32,33,34,41,73,75,75,81,73,75,83,81,8,9,10,11,90,13,14,15,16,17,78,19,20,81,22,23,78,25,26,27,82,29,90,31,32,33,34,77,109,73,38,39,40,41,78,109,110,81,82,83,48,109,110,51,52,53,54,91,56,57,58,59,60,97,62,63,118,65,66,103,68,69,70,113,145,73,38,39,40,41,78,145,146,81,82,83,48,145,146,51,52,53,54,91,56,153,58,59,60,97,62,63,64,65,66,103,68,69,70,149,181,109,110,147,112,113,114,181,8,9,10,11,120,13,182,15,16,17,162,19,20,189,22,23,132,25,26,27,190,29,138,31,32,33,34,35]

def latinCostTable : List (ℕ) :=
  [6,4,4,3,3,4,4,4,2,2,2,2,4,2,4,2,2,2,3,2,2,3,0,2,3,2,2,2,3,2,4,2,2,2,2,4,4,4,2,2,2,2,4,6,3,4,4,3,2,3,3,2,2,2,2,4,2,4,2,2,2,4,2,2,4,2,2,3,2,2,2,3,4,2,4,2,2,2,2,3,3,2,2,2,4,3,6,4,4,3,2,2,4,4,2,2,2,2,4,2,4,2,2,2,3,2,2,3,3,2,2,3,2,2,2,4,2,4,2,2,2,2,4,4,2,2,3,4,4,6,3,4,2,2,2,3,3,2,2,2,2,4,2,4,3,2,2,2,3,2,2,4,2,2,4,2,2,2,4,2,4,2,2,2,2,3,3,2,3,4,4,3,6,4,2,2,2,2,4,4,4,2,2,2,2,4,2,3,2,2,2,3,2,2,3,2,2,3,2,2,2,4,2,4,2,2,2,2,4,4,4,3,3,4,4,6]

def latinOrderTable : List (ℕ) :=
  [210,156,157,120,121,158,159,160,2,3,1,4,161,6,162,7,5,8,122,9,10,123,0,11,124,12,13,14,125,15,163,16,17,18,19,164,165,166,22,21,23,24,167,211,126,168,169,127,27,128,129,20,25,26,28,170,29,171,30,31,32,172,33,34,173,35,36,130,37,38,39,131,174,42,175,41,43,44,47,132,133,40,45,46,176,134,212,177,178,135,48,49,179,180,50,51,52,53,181,54,182,55,56,57,136,58,59,137,138,60,61,139,62,63,64,183,65,184,66,67,68,69,185,186,70,71,140,187,188,213,141,189,72,73,74,142,143,75,76,77,78,190,79,191,144,80,81,82,145,83,84,192,85,86,193,87,88,89,194,90,195,91,92,93,94,146,147,95,148,196,197,149,214,198,96,97,98,99,199,200,201,100,101,102,103,202,104,150,105,106,107,151,108,109,152,110,111,153,112,113,114,203,115,204,116,117,118,119,205,206,207,154,155,208,209,215]


def latinParent (i : Fin 216) : Fin 216 := latinParentTable.getD i.val latinCodeRoot
def latinCost (i : Fin 216) : ℕ := latinCostTable.getD i.val 0
def latinOrder (i : Fin 216) : ℕ := latinOrderTable.getD i.val 0

/- A complete finite spanning certificate on the 216 direction-normal
states. The parent, cost and decreasing order are explicit data. Kernel
checking of this statement certifies every edge and every defect bound;
there is no reliance on the search algorithm that proposed the table. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem latinCode_certificate : ∀ i : Fin 216,
    packDefect (latinCodeState i) ≤ latinCost i ∧
    latinCost i ≤ packDefect (latinCodeState i)+2 ∧
    (i=latinCodeRoot ∨ (latinOrder (latinParent i)<latinOrder i ∧
      latinCost (latinParent i)≤latinCost i ∧
      twoBlockMove (latinCodeState i) (latinCodeState (latinParent i)))) := by
  unfold twoBlockMove
  decide

theorem latinCode_path (K : Type u) [Field K] (i : Fin 216) :
    Relation.ReflTransGen (defectStep (latinBases K 3) (latinCost i))
      (latinCodeState i) (latinCodeState latinCodeRoot) := by
  have aux : ∀ t : ℕ, ∀ j : Fin 216, latinOrder j=t →
      Relation.ReflTransGen (defectStep (latinBases K 3) (latinCost j))
        (latinCodeState j) (latinCodeState latinCodeRoot) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro j hj
      obtain ⟨hd,_,hroot⟩ := latinCode_certificate j
      rcases hroot with hroot | ⟨ho,hc,hm⟩
      · subst j
        exact .refl
      · have ho' : latinOrder (latinParent j)<t := by omega
        have hp := ih _ ho' (latinParent j) rfl
        have hDP := (latinCode_certificate (latinParent j)).1.trans hc
        have he : defectStep (latinBases K 3) (latinCost j)
            (latinCodeState j) (latinCodeState (latinParent j)) :=
          ⟨⟨latinCodeState_valid K _,latinCodeState_valid K _,hm⟩,hd,hDP⟩
        exact (Relation.ReflTransGen.single he).trans (defectPath_mono hp hc)
  exact aux _ i rfl

theorem latinCode_access (K : Type u) [Field K] (i : Fin 216) :
    Relation.ReflTransGen (defectStep (latinBases K 3) (packDefect (latinCodeState i)+2))
      (latinCodeState i) (latinCodeState latinCodeRoot) :=
  defectPath_mono (latinCode_path K i) (latinCode_certificate i).2.1

/-- The finite coding is surjective onto all direction-normal states. -/
theorem latinCodeDigit_surj (f : Fin 3 → Fin 6) : ∃ i : Fin 216, ∀ d, latinCodeDigit i d=f d := by
  let i : Fin 216 := ⟨(f 0).val+6*(f 1).val+36*(f 2).val,by
    have h0 := (f 0).isLt
    have h1 := (f 1).isLt
    have h2 := (f 2).isLt
    omega⟩
  refine ⟨i,fun d => Fin.ext ?_⟩
  fin_cases d <;> simp [latinCodeDigit,i] <;> omega

theorem latinCode_normal_surj (p : PackState 3 3)
    (h : ∀ c j : Fin 3, (p (c,j)).2=j) : ∃ i : Fin 216, p=latinCodeState i := by
  classical
  have hi (d : Fin 3) : Function.Injective (fun c : Fin 3 => (p (c,d)).1) := by
    intro c e he
    change (p (c,d)).1=(p (e,d)).1 at he
    have hEq : p (c,d)=p (e,d) := Prod.ext he (by rw [h c d,h e d])
    exact congrArg Prod.fst (p.injective hEq)
  let e (d : Fin 3) : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective (fun c => (p (c,d)).1) (Finite.injective_iff_bijective.mp (hi d))
  choose f hf using fun d : Fin 3 => perm3Catalogue_complete (e d)
  obtain ⟨i,hi⟩ := latinCodeDigit_surj f
  refine ⟨i,Equiv.ext fun x => Prod.ext ?_ ?_⟩
  · change (p x).1 = perm3Catalogue (latinCodeDigit i x.2) x.1
    rw [hi,hf]
    change (p x).1 = (p (x.1,x.2)).1
    rfl
  · exact h x.1 x.2

end NextRiemannChallenge.CampaignXXVII


namespace NextRiemannChallenge.CampaignXXVII
universe u v

noncomputable def latinDirectionEquiv (K : Type u) [Field K] (p : PackState 3 3)
    (hv : packValid (latinBases K 3) p) (c : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ((latinValid_iff_directions K p).mp hv c))

noncomputable def latinSlotEquiv (K : Type u) [Field K] (p : PackState 3 3)
    (hv : packValid (latinBases K 3) p) : PackState 3 3 where
  toFun x := (x.1,(latinDirectionEquiv K p hv x.1).symm x.2)
  invFun x := (x.1,latinDirectionEquiv K p hv x.1 x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

noncomputable def latinNormalize (K : Type u) [Field K] (p : PackState 3 3)
    (hv : packValid (latinBases K 3) p) : PackState 3 3 :=
  (latinSlotEquiv K p hv).trans p

theorem latinNormalize_directions (K : Type u) [Field K] (p : PackState 3 3)
    (hv : packValid (latinBases K 3) p) (c j : Fin 3) :
    (latinNormalize K p hv (c,j)).2=j := by
  change (latinDirectionEquiv K p hv c) ((latinDirectionEquiv K p hv c).symm j)=j
  exact Equiv.apply_symm_apply _ _

theorem latinNormalize_blocks (K : Type u) [Field K] (p : PackState 3 3)
    (hv : packValid (latinBases K 3) p) (c : Fin 3) :
    packBlock p c=packBlock (latinNormalize K p hv) c := by
  apply (packBlock_eq_iff _ _ _).mpr
  intro j
  simp [latinNormalize,latinSlotEquiv]

/-- Universal rank-three positive normal-form calibration for identical
basis rows, over ANY field. The normalization preserves the vector blocks
and their exact defect, then the verified 216-state certificate applies. -/
theorem latin_rankThree_normalForm (K : Type u) [Field K] :
    ∃ z : PackState 3 3, packValid (latinBases K 3) z ∧ packRainbow z ∧
      ∀ p : PackState 3 3, packValid (latinBases K 3) p →
        Relation.ReflTransGen (defectStep (latinBases K 3) (packDefect p+2)) p z := by
  refine ⟨latinCodeState latinCodeRoot,latinCodeState_valid K _,latinCodeRoot_rainbow,?_⟩
  intro p hv
  let q := latinNormalize K p hv
  have hn : ∀ c j : Fin 3, (q (c,j)).2=j := latinNormalize_directions K p hv
  have hB : ∀ c, packBlock p c=packBlock q c := latinNormalize_blocks K p hv
  have hD : packDefect p=packDefect q := packBlock_equal_defect _ _ hB
  obtain ⟨i,hi⟩ := latinCode_normal_surj q hn
  have hq : packValid (latinBases K 3) q := hi ▸ latinCodeState_valid K i
  have hpq := packBlock_equal_defect_path (latinBases K 3) p q hv hq hB
    (B := packDefect p+2) (by omega)
  have hqr := latinCode_access K i
  rw [← hi,← hD] at hqr
  exact hpq.trans hqr

theorem rankTwo_normalForm (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (b : Fin 2 → Module.Basis (Fin 2) K V) :
    ∃ z : PackState 2 2, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState 2 2, packValid b p →
        Relation.ReflTransGen (defectStep b (packDefect p+2)) p z := by
  obtain ⟨z,hv,hr⟩ := (rotaBasis_iff_rainbowPacking K V 2).mp (rota_two (K:=K) (V:=V)) b
  refine ⟨z,hv,hr,fun p hp => Relation.ReflTransGen.single ?_⟩
  have hD := (packDefect_zero_iff z).mpr hr
  refine ⟨⟨hp,hv,⟨0,1,?_⟩⟩,by omega,by omega⟩
  intro x h0 h1
  have hc : x.1=0 ∨ x.1=1 := by
    have h := x.1.isLt
    omega
  rcases hc with h|h <;> contradiction

end NextRiemannChallenge.CampaignXXVII


namespace NextRiemannChallenge.CampaignXXVII
universe u v w

/-- Equal multiplicity of every actual ground label gives a bijection
of occurrences, even when different labels have parallel vector values. -/
theorem occurrence_matching {A : Type u} {G : Type w} [Fintype A] [DecidableEq G]
    (src dst : A → G)
    (h : ∀ g, Fintype.card {x // src x=g}=Fintype.card {x // dst x=g}) :
    ∃ p : Equiv.Perm A, ∀ x, src (p x)=dst x := by
  let e (g : G) : {x // dst x=g} ≃ {x // src x=g} :=
    Fintype.equivOfCardEq (h g).symm
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

def labelTupleValid {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (vec : G → V) (a : Fin k × Fin r → G) : Prop :=
  ∀ c : Fin k, LinearIndependent K (fun j : Fin r => vec (a (c,j)))

/-- Ordinary quadratic moves written on actual ground labels and
multiplicities. The permutation witnesses that no label is created,
dropped, or replaced by a parallel vector of different identity. -/
def labelQuadStep {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (vec : G → V) (a b : Fin k × Fin r → G) : Prop :=
  labelTupleValid (K:=K) vec a ∧ labelTupleValid (K:=K) vec b ∧
  ∃ p : PackState k r, twoBlockMove (Equiv.refl _) p ∧ ∀ x, b x=a (p x)

noncomputable def labelBases {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k r : ℕ} (vec : G → V) (a : Fin k × Fin r → G)
    (ha : labelTupleValid (K:=K) vec a) (hr : Module.finrank K V=r) :
    Fin k → Module.Basis (Fin r) K V :=
  fun c => basisOfLinearIndependentOfCardEqFinrank' _ (ha c) (by simp [hr])

theorem labelBases_apply {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k r : ℕ} (vec : G → V) (a : Fin k × Fin r → G)
    (ha : labelTupleValid (K:=K) vec a) (hr : Module.finrank K V=r) (c : Fin k) (j : Fin r) :
    labelBases vec a ha hr c j=vec (a (c,j)) := by
  change (basisOfLinearIndependentOfCardEqFinrank' _ (ha c) _) j = _
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem labelBases_packValid_iff {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k r : ℕ} (vec : G → V) (a : Fin k × Fin r → G)
    (ha : labelTupleValid (K:=K) vec a) (hr : Module.finrank K V=r) (p : PackState k r) :
    packValid (labelBases vec a ha hr) p ↔ labelTupleValid (K:=K) vec (a ∘ p) := by
  unfold packValid labelTupleValid
  simp only [labelBases_apply,Function.comp_apply,Prod.eta]

theorem labelQuadStep_of_packStep {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k r : ℕ} (vec : G → V) (a : Fin k × Fin r → G)
    (ha : labelTupleValid (K:=K) vec a) (hr : Module.finrank K V=r)
    (p q : PackState k r) (h : packStep (labelBases vec a ha hr) p q) :
    labelQuadStep (K:=K) vec (a ∘ p) (a ∘ q) := by
  refine ⟨(labelBases_packValid_iff vec a ha hr p).mp h.1,
    (labelBases_packValid_iff vec a ha hr q).mp h.2.1,q.trans p.symm,?_,?_⟩
  · obtain ⟨c,d,hd⟩ := h.2.2
    refine ⟨c,d,fun x hc hd' => ?_⟩
    change x=p.symm (q x)
    rw [← hd x hc hd',p.symm_apply_apply]
  · intro x
    simp [Function.comp_apply]

theorem labelQuadPath_of_packPath {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k r : ℕ} (vec : G → V) (a : Fin k × Fin r → G)
    (ha : labelTupleValid (K:=K) vec a) (hr : Module.finrank K V=r)
    (p q : PackState k r) (h : Relation.ReflTransGen (packStep (labelBases vec a ha hr)) p q) :
    Relation.ReflTransGen (labelQuadStep (K:=K) vec) (a ∘ p) (a ∘ q) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (labelQuadStep_of_packStep vec a ha hr _ _ he)

/-- The second pillar is not a slot-encoding proxy: above the rank
threshold k≥r the square law implies genuine uncoloured quadratic
connectivity for any represented ground labels with equal multiplicity. -/
theorem squareQuadratic_implies_label_multiset {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq G]
    (h : SquareQuadraticConnectivity.{u,max u v}) {k r : ℕ} (hkr : r≤k)
    (hr : Module.finrank K V=r) (vec : G → V) (a b : Fin k × Fin r → G)
    (ha : labelTupleValid (K:=K) vec a) (hb : labelTupleValid (K:=K) vec b)
    (hm : ∀ g, Fintype.card {x // a x=g}=Fintype.card {x // b x=g}) :
    Relation.ReflTransGen (labelQuadStep (K:=K) vec) a b := by
  obtain ⟨p,hp⟩ := occurrence_matching a b hm
  have he : a ∘ p=b := funext hp
  let bases := labelBases vec a ha hr
  have hpv : packValid bases p := (labelBases_packValid_iff vec a ha hr p).mpr (he.symm ▸ hb)
  have hpath := squareQuadratic_implies_rectangular h hkr bases (Equiv.refl _) p
    (packIdentity_valid bases) hpv
  have hh := labelQuadPath_of_packPath vec a ha hr (Equiv.refl _) p hpath
  change Relation.ReflTransGen (labelQuadStep (K:=K) vec) a (a ∘ p) at hh
  rwa [he] at hh

theorem twoDefect_implies_label_multiset {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq G]
    (h : TwoDefectNormalForm.{u,max u v}) {k r : ℕ} (hkr : r≤k)
    (hr : Module.finrank K V=r) (vec : G → V) (a b : Fin k × Fin r → G)
    (ha : labelTupleValid (K:=K) vec a) (hb : labelTupleValid (K:=K) vec b)
    (hm : ∀ g, Fintype.card {x // a x=g}=Fintype.card {x // b x=g}) :
    Relation.ReflTransGen (labelQuadStep (K:=K) vec) a b :=
  squareQuadratic_implies_label_multiset (twoDefect_implies_squareQuadratic h) hkr hr vec a b ha hb hm

end NextRiemannChallenge.CampaignXXVII

namespace NextRiemannChallenge.CampaignXXVII
universe u v

theorem greedy_ZMod3_calibration : GreedyCalibration (ZMod 3) :=
  greedy_actual_rainbow_calibration (ZMod 3)

theorem identityPacking_defect {n : ℕ} (hn : 0<n) :
    packDefect (Equiv.refl (Fin n × Fin n)) = n*(n-1) := by
  have h (c : Fin n) : packColours (Equiv.refl (Fin n × Fin n)) c = {c} := by
    ext r
    constructor
    · intro hr
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hr
      exact Finset.mem_singleton.mpr hj.symm
    · intro hr
      have hr' := Finset.mem_singleton.mp hr
      subst r
      exact Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,rfl⟩
  unfold packDefect
  simp [h]

theorem normalForm_slack_mono {a b : ℕ → ℕ} (h : RainbowNormalForm.{u,v} a)
    (hab : ∀ n, a n≤b n) : RainbowNormalForm.{u,v} b := by
  intro K V _ _ _ n bases
  obtain ⟨z,hv,hr,hz⟩ := h K V n bases
  exact ⟨z,hv,hr,fun p hp => defectPath_mono (hz p hp) (Nat.add_le_add_left (hab n) _)⟩

/-- Even the unrestricted two-block operation needs allowance at least two
at rank three. This lower bound is exact for the identical-basis family. -/
theorem normalForm_requires_two_at_three {a : ℕ → ℕ}
    (h : RainbowNormalForm.{0,0} a) : 2≤a 3 := by
  by_contra hh
  have ha : a 3≤1 := by omega
  obtain ⟨z,_,_,hp,hq⟩ := normalForm_pair_path h ℚ (Fin 3 → ℚ) 3
    (latinBases ℚ 3) latinCyclic latinThird (latinCyclic_valid ℚ) (latinThird_valid ℚ)
  have hD : max (packDefect latinCyclic) (packDefect latinThird) = 0 := by decide
  rw [hD,Nat.zero_add] at hp hq
  exact latin_no_one_defect_path ℚ (defectPath_mono (hp.trans hq) ha)

end NextRiemannChallenge.CampaignXXVII
