module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.TwoDefectNormalForm
public import NextRiemannChallenge.CampaignXXVIIPhaseThree
public import Mathlib.LinearAlgebra.Basis.SMul

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.TwoDefectNormalForm
universe u v w

theorem standalone_instance_iff_frozen {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) :
    InstanceNormalForm b ↔ CampaignXXVIIPhaseTwo.instanceNormalForm b := Iff.rfl

theorem standalone_rainbowNormalForm_iff_frozen (slack : ℕ → ℕ) :
    RainbowNormalForm.{u,v} slack ↔ CampaignXXVII.RainbowNormalForm.{u,v} slack := Iff.rfl

theorem standalone_twoDefectNormalForm_iff_frozen :
    TwoDefectNormalForm.{u,v} ↔ CampaignXXVII.TwoDefectNormalForm.{u,v} := Iff.rfl

theorem standalone_squareQuadratic_iff_frozen :
    SquareQuadraticConnectivity.{u,v} ↔ CampaignXXVII.SquareQuadraticConnectivity.{u,v} := Iff.rfl

theorem twoDefectNormalForm_implies_rota (h : TwoDefectNormalForm.{u,v}) : RotaBasisConjecture.{u,v} := CampaignXXVII.twoDefect_implies_rota h

theorem twoDefectNormalForm_implies_white_multiset_ge {K : Type u} {V : Type v} {G : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq G]
    (h : TwoDefectNormalForm.{u,max u v}) {k r : ℕ} (hkr : r≤k)
    (hr : Module.finrank K V=r) (vec : G → V) (a b : Fin k × Fin r → G)
    (ha : CampaignXXVII.labelTupleValid (K:=K) vec a)
    (hb : CampaignXXVII.labelTupleValid (K:=K) vec b)
    (hm : ∀ g, Fintype.card {x // a x=g}=Fintype.card {x // b x=g}) :
    Relation.ReflTransGen (CampaignXXVII.labelQuadStep (K:=K) vec) a b :=
  CampaignXXVII.twoDefect_implies_label_multiset h hkr hr vec a b ha hb hm

theorem oneDefectNormalForm_refuted :
    ¬ RainbowNormalForm.{0,0} (fun _ => 1) := @CampaignXXVII.oneDefectNormalForm_refuted

theorem unrestrictedNormalForm_iff :
    RainbowNormalForm.{u,v} (fun n => n*n) ↔
      RotaBasisConjecture.{u,v} ∧ SquareQuadraticConnectivity.{u,v} := @CampaignXXVII.normalForm_unrestricted_iff

theorem latin_allRank_twoDefectNormalForm (K : Type u) [Field K] (n : ℕ) :
    InstanceNormalForm (CampaignXXVII.latinBases K n) := CampaignXXVIIPhaseThree.latin_allRank_twoDefectNormalForm K n

theorem latin_allRank_pair_path_counted (K : Type u) [Field K] {n : ℕ}
    (p q : PackState n n) (hp : packValid (CampaignXXVII.latinBases K n) p) (hq : packValid (CampaignXXVII.latinBases K n) q) :
    ∃ k≤4*n*n+packDefect p+packDefect q+2*n,
      CampaignXXVIIPhaseThree.LatinCountedPath (defectStep (CampaignXXVII.latinBases K n) (max (max (packDefect p) (packDefect q)) 2)) k p q := CampaignXXVIIPhaseThree.latin_allRank_pair_path_counted K p q hp hq

theorem instanceNormalForm_failure_dichotomy {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) :
    ¬ InstanceNormalForm b ↔
      (∃ p : PackState n n, packValid b p ∧ 0<packDefect p ∧
        ∀ q : PackState n n, packValid b q → packDefect q<packDefect p →
          ¬ Relation.ReflTransGen (defectStep b (packDefect p+2)) p q) ∨
      (∃ p q : PackState n n, packValid b p ∧ packValid b q ∧ packRainbow p ∧ packRainbow q ∧
        ¬ Relation.ReflTransGen (defectStep b 2) p q) := CampaignXXVIIPhaseTwo.normalForm_failure_dichotomy b

theorem peakRankFive_shortest_vs_bounded (K : Type*) [Field K] :
    (∃ z, packStep (CampaignXXVII.latinBases K 5) CampaignXXVIIPhaseThree.peakP z ∧ packStep (CampaignXXVII.latinBases K 5) z CampaignXXVIIPhaseThree.peakR) ∧
    (¬∃ z, defectStep (CampaignXXVII.latinBases K 5) 6 CampaignXXVIIPhaseThree.peakP z ∧ defectStep (CampaignXXVII.latinBases K 5) 6 z CampaignXXVIIPhaseThree.peakR) ∧
    defectStep (CampaignXXVII.latinBases K 5) 4 CampaignXXVIIPhaseThree.peakP CampaignXXVIIPhaseThree.peakL1 ∧
    defectStep (CampaignXXVII.latinBases K 5) 4 CampaignXXVIIPhaseThree.peakL1 CampaignXXVIIPhaseThree.peakL2 ∧
    defectStep (CampaignXXVII.latinBases K 5) 4 CampaignXXVIIPhaseThree.peakL2 CampaignXXVIIPhaseThree.peakR := CampaignXXVIIPhaseThree.peakRankFive_shortest_vs_bounded K

theorem rainbow_twoStep_zero_compress {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (p q r : PackState n n)
    (hp : packRainbow p) (hr : packRainbow r)
    (h1 : packStep b p q) (h2 : packStep b q r) :
    defectStep b 0 p r ∨
      (defectStep b 0 p q ∧ defectStep b 0 q r) := CampaignXXVIIPhaseThree.rainbow_twoStep_zero_compress b p q r hp hr h1 h2

theorem nonMatroid_saddle_three_barrier :
    (¬ Relation.ReflTransGen (CampaignXXVIIPhaseTwo.barrierCapStep 2) (CampaignXXVIIPhaseTwo.barrierPart 5) (CampaignXXVIIPhaseTwo.barrierPart 7)) ∧
      Relation.ReflTransGen (CampaignXXVIIPhaseTwo.barrierCapStep 3) (CampaignXXVIIPhaseTwo.barrierPart 5) (CampaignXXVIIPhaseTwo.barrierPart 7) := @CampaignXXVIIPhaseTwo.barrierExactSaddle

end NextRiemannChallenge.TwoDefectNormalForm

namespace NextRiemannChallenge.TwoDefectNormalForm
open scoped BigOperators

/-- The actual labelled validity predicate, including any representation
over a different coefficient field, determines the whole defect graph. -/
def PackValidityEquivalent {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {k r : ℕ}
    (b : Fin k → Module.Basis (Fin r) K V)
    (c : Fin k → Module.Basis (Fin r) L W) : Prop :=
  ∀ p : PackState k r, packValid b p ↔ packValid c p

theorem equivalent_packStep {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {k r : ℕ}
    {b : Fin k → Module.Basis (Fin r) K V}
    {c : Fin k → Module.Basis (Fin r) L W}
    (he : PackValidityEquivalent b c) (p q : PackState k r) :
    packStep b p q ↔ packStep c p q := by
  unfold packStep
  rw [he p,he q]

theorem equivalent_defectStep {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {n : ℕ}
    {b : Fin n → Module.Basis (Fin n) K V}
    {c : Fin n → Module.Basis (Fin n) L W}
    (he : PackValidityEquivalent b c) (B : ℕ) (p q : PackState n n) :
    defectStep b B p q ↔ defectStep c B p q := by
  unfold defectStep
  rw [equivalent_packStep he]

theorem equivalent_packPath {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {k r : ℕ}
    {b : Fin k → Module.Basis (Fin r) K V}
    {c : Fin k → Module.Basis (Fin r) L W}
    (he : PackValidityEquivalent b c) (p q : PackState k r) :
    Relation.ReflTransGen (packStep b) p q ↔ Relation.ReflTransGen (packStep c) p q := by
  constructor
  · exact Relation.ReflTransGen.mono (fun x y h => (equivalent_packStep he x y).mp h) p q
  · exact Relation.ReflTransGen.mono (fun x y h => (equivalent_packStep he x y).mpr h) p q

theorem equivalent_defectPath {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {n : ℕ}
    {b : Fin n → Module.Basis (Fin n) K V}
    {c : Fin n → Module.Basis (Fin n) L W}
    (he : PackValidityEquivalent b c) (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep b B) p q ↔
      Relation.ReflTransGen (defectStep c B) p q := by
  constructor
  · exact Relation.ReflTransGen.mono (fun x y h =>
      (equivalent_defectStep he B x y).mp h) p q
  · exact Relation.ReflTransGen.mono (fun x y h =>
      (equivalent_defectStep he B x y).mpr h) p q

theorem equivalent_instanceNormalForm {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {n : ℕ}
    {b : Fin n → Module.Basis (Fin n) K V}
    {c : Fin n → Module.Basis (Fin n) L W}
    (he : PackValidityEquivalent b c) :
    InstanceNormalForm b ↔ InstanceNormalForm c := by
  constructor
  · rintro ⟨z,hv,hr,hpath⟩
    exact ⟨z,(he z).mp hv,hr,fun p hp =>
      (equivalent_defectPath he _ p z).mp (hpath p ((he p).mpr hp))⟩
  · rintro ⟨z,hv,hr,hpath⟩
    exact ⟨z,(he z).mpr hv,hr,fun p hp =>
      (equivalent_defectPath he _ p z).mpr (hpath p ((he p).mp hp))⟩

/-- The stronger max(D,2) root transport, with the very same root state. -/
theorem equivalent_commonRootMax {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {n : ℕ}
    {b : Fin n → Module.Basis (Fin n) K V}
    {c : Fin n → Module.Basis (Fin n) L W}
    (he : PackValidityEquivalent b c) (z : PackState n n) :
    (packValid b z ∧ packRainbow z ∧
      ∀ p, packValid b p →
        Relation.ReflTransGen (defectStep b (max (packDefect p) 2)) p z) ↔
    (packValid c z ∧ packRainbow z ∧
      ∀ p, packValid c p →
        Relation.ReflTransGen (defectStep c (max (packDefect p) 2)) p z) := by
  constructor
  · rintro ⟨hv,hr,hpath⟩
    exact ⟨(he z).mp hv,hr,fun p hp =>
      (equivalent_defectPath he _ p z).mp (hpath p ((he p).mpr hp))⟩
  · rintro ⟨hv,hr,hpath⟩
    exact ⟨(he z).mpr hv,hr,fun p hp =>
      (equivalent_defectPath he _ p z).mpr (hpath p ((he p).mp hp))⟩

/-- Any common linear equivalence on the ambient space maps actual bases
and preserves all labelled packing constraints, in both directions. -/
noncomputable def mapBasisFamily {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {k r : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin k → Module.Basis (Fin r) K V) :
    Fin k → Module.Basis (Fin r) K W := fun i => (b i).map e

theorem linearIndependent_equiv_transport {K V W ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype ι] (e : V ≃ₗ[K] W) (v : ι → V) :
    LinearIndependent K (fun i => e (v i)) ↔ LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  constructor
  · intro h a ha i
    apply h a _ i
    have he := congrArg e ha
    simpa using he
  · intro h a ha i
    apply h a _ i
    apply e.injective
    simpa using ha

theorem mapBasisFamily_equivalent {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {k r : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin k → Module.Basis (Fin r) K V) :
    PackValidityEquivalent b (mapBasisFamily e b) := by
  intro p
  unfold packValid
  simp only [mapBasisFamily,Module.Basis.map_apply,linearIndependent_equiv_transport]

/-- Independent nonzero scalar rescalings of each occurrence preserve
independence. The scalar field may have any characteristic. -/
theorem linearIndependent_unitScale_iff {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι]
    (u : ι → Kˣ) (v : ι → V) :
    LinearIndependent K (fun i => (u i : K) • v i) ↔ LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  constructor
  · intro h a ha i
    let a' : ι → K := fun j => a j * (↑((u j)⁻¹) : K)
    have h' : ∑ j, a' j • ((u j : K) • v j) = 0 := by
      calc
        _ = ∑ j, a j • v j := by
          apply Finset.sum_congr rfl
          intro j _
          simp [a',smul_smul]
        _ = 0 := ha
    have he := h a' h' i
    change a i * (↑((u i)⁻¹) : K) = 0 at he
    exact (mul_eq_zero.mp he).resolve_right (Units.ne_zero _)
  · intro h a ha i
    let a' : ι → K := fun j => a j * ↑(u j)
    have h' : ∑ j, a' j • v j = 0 := by
      simpa [a',smul_smul] using ha
    have he := h a' h' i
    change a i * (u i : K)=0 at he
    exact (mul_eq_zero.mp he).resolve_right (Units.ne_zero _)

noncomputable def unitScaleBasisFamily {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ} (u : Fin k → Fin r → Kˣ)
    (b : Fin k → Module.Basis (Fin r) K V) :
    Fin k → Module.Basis (Fin r) K V := fun i => (b i).unitsSMul (u i)

theorem unitScaleBasisFamily_equivalent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ} (u : Fin k → Fin r → Kˣ)
    (b : Fin k → Module.Basis (Fin r) K V) :
    PackValidityEquivalent b (unitScaleBasisFamily u b) := by
  intro p
  unfold packValid
  constructor <;> intro h c
  · have h' := (linearIndependent_unitScale_iff
      (fun j => u (p (c,j)).1 (p (c,j)).2)
      (fun j => b (p (c,j)).1 (p (c,j)).2)).mpr (h c)
    simpa [unitScaleBasisFamily,Module.Basis.unitsSMul_apply,Units.smul_def] using h'
  · apply (linearIndependent_unitScale_iff
      (fun j => u (p (c,j)).1 (p (c,j)).2)
      (fun j => b (p (c,j)).1 (p (c,j)).2)).mp
    simpa [unitScaleBasisFamily,Module.Basis.unitsSMul_apply,Units.smul_def] using h c

/-- A direct representation comparison on every finite ordered selected
label family automatically specializes to the packing predicate. -/
theorem equivalent_of_label_independence {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {k r : ℕ}
    {b : Fin k → Module.Basis (Fin r) K V}
    {c : Fin k → Module.Basis (Fin r) L W}
    (h : ∀ f : Fin r → Fin k × Fin r, Function.Injective f →
      (LinearIndependent K (fun j => b (f j).1 (f j).2) ↔
        LinearIndependent L (fun j => c (f j).1 (f j).2))) :
    PackValidityEquivalent b c := by
  intro p
  constructor <;> intro hv i
  · exact (h (fun j => p (i,j))
      (fun j l hjl => congrArg Prod.snd (p.injective hjl))).mp (hv i)
  · exact (h (fun j => p (i,j))
      (fun j l hjl => congrArg Prod.snd (p.injective hjl))).mpr (hv i)

theorem mapBasisFamily_instanceNormalForm {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {n : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin n → Module.Basis (Fin n) K V) :
    InstanceNormalForm b ↔ InstanceNormalForm (mapBasisFamily e b) :=
  equivalent_instanceNormalForm (mapBasisFamily_equivalent e b)

theorem unitScaleBasisFamily_instanceNormalForm {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} (u : Fin n → Fin n → Kˣ)
    (b : Fin n → Module.Basis (Fin n) K V) :
    InstanceNormalForm b ↔ InstanceNormalForm (unitScaleBasisFamily u b) :=
  equivalent_instanceNormalForm (unitScaleBasisFamily_equivalent u b)

noncomputable def nonzeroScaleBasisFamily {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (a : Fin k → Fin r → K) (ha : ∀ i j,a i j≠0)
    (b : Fin k → Module.Basis (Fin r) K V) :
    Fin k → Module.Basis (Fin r) K V :=
  unitScaleBasisFamily (fun i j => Units.mk0 (a i j) (ha i j)) b

theorem nonzeroScaleBasisFamily_apply {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (a : Fin k → Fin r → K) (ha : ∀ i j,a i j≠0)
    (b : Fin k → Module.Basis (Fin r) K V) (i : Fin k) (j : Fin r) :
    nonzeroScaleBasisFamily a ha b i j = a i j • b i j := by
  simp [nonzeroScaleBasisFamily,unitScaleBasisFamily,Module.Basis.unitsSMul_apply,Units.smul_def]

theorem nonzeroScaleBasisFamily_equivalent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (a : Fin k → Fin r → K) (ha : ∀ i j,a i j≠0)
    (b : Fin k → Module.Basis (Fin r) K V) :
    PackValidityEquivalent b (nonzeroScaleBasisFamily a ha b) :=
  unitScaleBasisFamily_equivalent _ b

theorem mapBasisFamily_packValid {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {k r : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin k → Module.Basis (Fin r) K V) (p : PackState k r) :
    packValid b p ↔ packValid (mapBasisFamily e b) p :=
  (mapBasisFamily_equivalent e b) p

theorem mapBasisFamily_packStep {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {k r : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) :
    packStep b p q ↔ packStep (mapBasisFamily e b) p q :=
  equivalent_packStep (mapBasisFamily_equivalent e b) p q

theorem mapBasisFamily_packPath {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {k r : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) :
    Relation.ReflTransGen (packStep b) p q ↔
      Relation.ReflTransGen (packStep (mapBasisFamily e b)) p q :=
  equivalent_packPath (mapBasisFamily_equivalent e b) p q

theorem mapBasisFamily_defectStep {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {n : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) :
    defectStep b B p q ↔ defectStep (mapBasisFamily e b) B p q :=
  equivalent_defectStep (mapBasisFamily_equivalent e b) B p q

theorem mapBasisFamily_defectPath {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {n : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep b B) p q ↔
      Relation.ReflTransGen (defectStep (mapBasisFamily e b) B) p q :=
  equivalent_defectPath (mapBasisFamily_equivalent e b) B p q

theorem unitScaleBasisFamily_packValid {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (u : Fin k → Fin r → Kˣ) (b : Fin k → Module.Basis (Fin r) K V) (p : PackState k r) :
    packValid b p ↔ packValid (unitScaleBasisFamily u b) p :=
  (unitScaleBasisFamily_equivalent u b) p

theorem unitScaleBasisFamily_packStep {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (u : Fin k → Fin r → Kˣ) (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) :
    packStep b p q ↔ packStep (unitScaleBasisFamily u b) p q :=
  equivalent_packStep (unitScaleBasisFamily_equivalent u b) p q

theorem unitScaleBasisFamily_packPath {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (u : Fin k → Fin r → Kˣ) (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) :
    Relation.ReflTransGen (packStep b) p q ↔
      Relation.ReflTransGen (packStep (unitScaleBasisFamily u b)) p q :=
  equivalent_packPath (unitScaleBasisFamily_equivalent u b) p q

theorem unitScaleBasisFamily_defectStep {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (u : Fin n → Fin n → Kˣ) (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) :
    defectStep b B p q ↔ defectStep (unitScaleBasisFamily u b) B p q :=
  equivalent_defectStep (unitScaleBasisFamily_equivalent u b) B p q

theorem unitScaleBasisFamily_defectPath {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (u : Fin n → Fin n → Kˣ) (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep b B) p q ↔
      Relation.ReflTransGen (defectStep (unitScaleBasisFamily u b) B) p q :=
  equivalent_defectPath (unitScaleBasisFamily_equivalent u b) B p q

theorem nonzeroScaleBasisFamily_packValid {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (a : Fin k → Fin r → K) (ha : ∀ i j,a i j≠0) (b : Fin k → Module.Basis (Fin r) K V) (p : PackState k r) :
    packValid b p ↔ packValid (nonzeroScaleBasisFamily a ha b) p :=
  (nonzeroScaleBasisFamily_equivalent a ha b) p

theorem nonzeroScaleBasisFamily_packStep {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (a : Fin k → Fin r → K) (ha : ∀ i j,a i j≠0) (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) :
    packStep b p q ↔ packStep (nonzeroScaleBasisFamily a ha b) p q :=
  equivalent_packStep (nonzeroScaleBasisFamily_equivalent a ha b) p q

theorem nonzeroScaleBasisFamily_packPath {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (a : Fin k → Fin r → K) (ha : ∀ i j,a i j≠0) (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) :
    Relation.ReflTransGen (packStep b) p q ↔
      Relation.ReflTransGen (packStep (nonzeroScaleBasisFamily a ha b)) p q :=
  equivalent_packPath (nonzeroScaleBasisFamily_equivalent a ha b) p q

theorem nonzeroScaleBasisFamily_defectStep {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (a : Fin n → Fin n → K) (ha : ∀ i j,a i j≠0) (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) :
    defectStep b B p q ↔ defectStep (nonzeroScaleBasisFamily a ha b) B p q :=
  equivalent_defectStep (nonzeroScaleBasisFamily_equivalent a ha b) B p q

theorem nonzeroScaleBasisFamily_defectPath {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (a : Fin n → Fin n → K) (ha : ∀ i j,a i j≠0) (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep b B) p q ↔
      Relation.ReflTransGen (defectStep (nonzeroScaleBasisFamily a ha b) B) p q :=
  equivalent_defectPath (nonzeroScaleBasisFamily_equivalent a ha b) B p q

theorem nonzeroScaleBasisFamily_instanceNormalForm {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (a : Fin n → Fin n → K) (ha : ∀ i j,a i j≠0) (b : Fin n → Module.Basis (Fin n) K V) :
    InstanceNormalForm b ↔ InstanceNormalForm (nonzeroScaleBasisFamily a ha b) :=
  equivalent_instanceNormalForm (nonzeroScaleBasisFamily_equivalent a ha b)

end NextRiemannChallenge.TwoDefectNormalForm

namespace NextRiemannChallenge.TwoDefectNormalForm
open scoped BigOperators
universe u v

/-- New source labels to old source labels. The slot permutation can depend
on the new colour. Neither destination blocks nor their slots are changed. -/
def sourceLabelPerm {k r : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin k → Equiv.Perm (Fin r)) : Equiv.Perm (Fin k × Fin r) where
  toFun x := (σ x.1, τ x.1 x.2)
  invFun y := (σ.symm y.1, (τ (σ.symm y.1)).symm y.2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

noncomputable def reindexBases {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → Equiv.Perm (Fin r)) :
    Fin k → Module.Basis (Fin r) K V :=
  fun c => (b (σ c)).reindex (τ c).symm

theorem reindexBases_apply {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → Equiv.Perm (Fin r))
    (c : Fin k) (i : Fin r) :
    reindexBases b σ τ c i = b (σ c) (τ c i) := by
  simp [reindexBases,Module.Basis.reindex_apply]

/-- Actual bijective map on the frozen permutation-valued state type. -/
def reindexPackEquiv {k r : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin k → Equiv.Perm (Fin r)) : PackState k r ≃ PackState k r where
  toFun p := p.trans (sourceLabelPerm σ τ).symm
  invFun p := p.trans (sourceLabelPerm σ τ)
  left_inv := by
    intro p
    apply Equiv.ext
    intro x
    exact (sourceLabelPerm σ τ).apply_symm_apply (p x)
  right_inv := by
    intro p
    apply Equiv.ext
    intro x
    exact (sourceLabelPerm σ τ).symm_apply_apply (p x)

abbrev reindexPack {k r : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin k → Equiv.Perm (Fin r)) (p : PackState k r) : PackState k r :=
  reindexPackEquiv σ τ p

theorem reindexPack_apply {k r : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin k → Equiv.Perm (Fin r)) (p : PackState k r) (x : Fin k × Fin r) :
    reindexPack σ τ p x = (sourceLabelPerm σ τ).symm (p x) := rfl

theorem reindexPack_colour {k r : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin k → Equiv.Perm (Fin r)) (p : PackState k r) (x : Fin k × Fin r) :
    (reindexPack σ τ p x).1 = σ.symm (p x).1 := rfl

theorem reindexPack_valid_iff {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → Equiv.Perm (Fin r)) (p : PackState k r) :
    packValid (reindexBases b σ τ) (reindexPack σ τ p) ↔ packValid b p := by
  have h : ∀ x : Fin k × Fin r,
      reindexBases b σ τ (reindexPack σ τ p x).1 (reindexPack σ τ p x).2 =
        b (p x).1 (p x).2 := by
    intro x
    rw [reindexBases_apply,reindexPack_apply]
    change b ((sourceLabelPerm σ τ) ((sourceLabelPerm σ τ).symm (p x))).1
      ((sourceLabelPerm σ τ) ((sourceLabelPerm σ τ).symm (p x))).2 = _
    rw [Equiv.apply_symm_apply]
  unfold packValid
  simp_rw [h]

theorem reindexPack_twoBlockMove_iff {k r : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin k → Equiv.Perm (Fin r)) (p q : PackState k r) :
    twoBlockMove (reindexPack σ τ p) (reindexPack σ τ q) ↔ twoBlockMove p q := by
  unfold twoBlockMove
  simp only [reindexPack_apply, Equiv.apply_eq_iff_eq]

theorem reindexPack_step_iff {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → Equiv.Perm (Fin r)) (p q : PackState k r) :
    packStep (reindexBases b σ τ) (reindexPack σ τ p) (reindexPack σ τ q) ↔
      packStep b p q := by
  unfold packStep
  rw [reindexPack_valid_iff,reindexPack_valid_iff,reindexPack_twoBlockMove_iff]

theorem reindexPack_rainbow_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (Fin n)) (p : PackState n n) :
    packRainbow (reindexPack σ τ p) ↔ packRainbow p := by
  unfold packRainbow
  simp only [reindexPack_colour]
  constructor
  · intro h c
    have hs := σ.bijective.comp (h c)
    exact (by simpa [Function.comp_def] using hs)
  · intro h c
    exact σ.symm.bijective.comp (h c)

theorem reindexPack_colours {n : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (Fin n)) (p : PackState n n) (c : Fin n) :
    packColours (reindexPack σ τ p) c = (packColours p c).map σ.symm.toEmbedding := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    refine Finset.mem_map.mpr ⟨(p (c,j)).1,
      Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    change σ.symm (p (c,j)).1 = i
    simpa only [reindexPack_colour] using hj
  · intro hi
    obtain ⟨x,hx,hxi⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
    rw [reindexPack_colour,hj]
    exact hxi

theorem reindexPack_defect {n : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (Fin n)) (p : PackState n n) :
    packDefect (reindexPack σ τ p) = packDefect p := by
  unfold packDefect
  simp only [reindexPack_colours,Finset.card_map]

theorem reindexPack_defectStep_iff {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V)
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin n)) (B : ℕ) (p q : PackState n n) :
    defectStep (reindexBases b σ τ) B (reindexPack σ τ p) (reindexPack σ τ q) ↔
      defectStep b B p q := by
  unfold defectStep
  rw [reindexPack_step_iff,reindexPack_defect,reindexPack_defect]

/-- Any equivalence preserving adjacency reflects and transports finite
paths, with no loss of length-independent resources. -/
theorem reindex_path_iff {α β : Type*} (e : α ≃ β)
    (R : α → α → Prop) (S : β → β → Prop)
    (h : ∀ p q, S (e p) (e q) ↔ R p q) (p q : α) :
    Relation.ReflTransGen S (e p) (e q) ↔ Relation.ReflTransGen R p q := by
  constructor
  · intro H
    have h' : ∀ x y, S x y → R (e.symm x) (e.symm y) := by
      intro x y hx
      apply (h _ _).mp
      simpa using hx
    have H' := Relation.ReflTransGen.lift e.symm h' (e p) (e q) H
    change Relation.ReflTransGen R (e.symm (e p)) (e.symm (e q)) at H'
    simpa using H'
  · intro H
    exact Relation.ReflTransGen.lift e (fun _ _ H => (h _ _).mpr H) p q H

theorem reindexPack_path_iff {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (σ : Equiv.Perm (Fin k)) (τ : Fin k → Equiv.Perm (Fin r)) (p q : PackState k r) :
    Relation.ReflTransGen (packStep (reindexBases b σ τ)) (reindexPack σ τ p) (reindexPack σ τ q) ↔
      Relation.ReflTransGen (packStep b) p q :=
  reindex_path_iff (reindexPackEquiv σ τ) _ _ (reindexPack_step_iff b σ τ) p q

theorem reindexPack_defectPath_iff {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V)
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin n)) (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep (reindexBases b σ τ) B)
      (reindexPack σ τ p) (reindexPack σ τ q) ↔
        Relation.ReflTransGen (defectStep b B) p q :=
  reindex_path_iff (reindexPackEquiv σ τ) _ _ (reindexPack_defectStep_iff b σ τ B) p q

/-- Transfer with an arbitrary cap function of the starting defect. In
particular this is exact for D+2 and max(D,2), not just cap monotonicity. -/
theorem reindexBases_commonRoot_iff {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V)
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin n)) (cap : ℕ → ℕ) :
    (∃ z : PackState n n, packValid (reindexBases b σ τ) z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid (reindexBases b σ τ) p →
        Relation.ReflTransGen (defectStep (reindexBases b σ τ) (cap (packDefect p))) p z) ↔
    (∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid b p →
        Relation.ReflTransGen (defectStep b (cap (packDefect p))) p z) := by
  constructor
  · rintro ⟨z,hv,hr,hpath⟩
    obtain ⟨z,rfl⟩ := (reindexPackEquiv σ τ).surjective z
    refine ⟨z,(reindexPack_valid_iff b σ τ z).mp hv,
      (reindexPack_rainbow_iff σ τ z).mp hr,?_⟩
    intro p hp
    have h := hpath (reindexPack σ τ p) ((reindexPack_valid_iff b σ τ p).mpr hp)
    rw [reindexPack_defect] at h
    exact (reindexPack_defectPath_iff b σ τ _ p z).mp h
  · rintro ⟨z,hv,hr,hpath⟩
    refine ⟨reindexPack σ τ z,(reindexPack_valid_iff b σ τ z).mpr hv,
      (reindexPack_rainbow_iff σ τ z).mpr hr,?_⟩
    intro p hp
    obtain ⟨p,rfl⟩ := (reindexPackEquiv σ τ).surjective p
    rw [reindexPack_defect]
    exact (reindexPack_defectPath_iff b σ τ _ p z).mpr
      (hpath p ((reindexPack_valid_iff b σ τ p).mp hp))

theorem reindexBases_InstanceNormalForm_iff {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V)
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin n)) :
    InstanceNormalForm (reindexBases b σ τ) ↔ InstanceNormalForm b :=
  reindexBases_commonRoot_iff b σ τ (fun d => d+2)

theorem reindexBases_commonRoot_max_iff {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V)
    (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin n)) :
    (∃ z : PackState n n, packValid (reindexBases b σ τ) z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid (reindexBases b σ τ) p →
        Relation.ReflTransGen (defectStep (reindexBases b σ τ) (max (packDefect p) 2)) p z) ↔
    (∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid b p →
        Relation.ReflTransGen (defectStep b (max (packDefect p) 2)) p z) :=
  reindexBases_commonRoot_iff b σ τ (fun d => max d 2)

end NextRiemannChallenge.TwoDefectNormalForm

namespace NextRiemannChallenge.TwoDefectNormalForm
open CampaignXXVIIPhaseThree
open scoped BigOperators
universe u v

def HasCommonCompleteFlag {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) : Prop :=
  ∃ (F : Fin (n+1) → Submodule K V) (e : Fin n → Equiv.Perm (Fin n)),
    F 0 = ⊥ ∧ Monotone F ∧ (∀ k, Module.finrank K (F k)=k.val) ∧
    ∀ c j, b c (e c j) ∈ F j.succ ∧ b c (e c j) ∉ F j.castSucc

theorem flag_prefix_span {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (F : Fin (n+1) → Submodule K V) (ref : Module.Basis (Fin n) K V)
    (hmono : Monotone F) (hdim : ∀ k, Module.finrank K (F k)=k.val)
    (hmem : ∀ j, ref j ∈ F j.succ) (k : Fin (n+1)) :
    Submodule.span K (Set.range (fun i : Fin k.val => ref (Fin.castLE (by omega) i))) = F k := by
  let : FiniteDimensional K V := Module.Finite.of_basis ref
  have hkn : k.val ≤ n := by omega
  have hspan : Submodule.span K (Set.range (fun i : Fin k.val => ref (Fin.castLE hkn i))) ≤ F k := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply hmono (a := (Fin.castLE hkn i).succ) (b := k) _ (hmem _)
    change i.val+1 ≤ k.val
    omega
  apply Submodule.eq_of_le_of_finrank_le hspan
  have hli : LinearIndependent K (fun i : Fin k.val => ref (Fin.castLE hkn i)) :=
    ref.linearIndependent.comp _ (Fin.castLE_injective _)
  rw [hdim k,finrank_span_eq_card hli, Fintype.card_fin]

theorem flag_repr_zero {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (F : Fin (n+1) → Submodule K V) (ref : Module.Basis (Fin n) K V)
    (hmono : Monotone F) (hdim : ∀ k, Module.finrank K (F k)=k.val)
    (hmem : ∀ j, ref j ∈ F j.succ) {x : V} {k : Fin (n+1)}
    (hx : x ∈ F k) (i : Fin n) (hi : k.val ≤ i.val) : ref.repr x i = 0 := by
  have hkn : k.val ≤ n := by omega
  rw [← flag_prefix_span F ref hmono hdim hmem k] at hx
  have hsub : Submodule.span K (Set.range (fun j : Fin k.val => ref (Fin.castLE hkn j))) ≤
      LinearMap.ker (ref.coord i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ref.coord i (ref (Fin.castLE hkn j)) = 0
    rw [Module.Basis.coord_apply,Module.Basis.repr_self_apply]
    have hne : Fin.castLE hkn j ≠ i := by
      intro h
      have hh := congrArg Fin.val h
      change j.val = i.val at hh
      omega
    simp [hne]
  exact LinearMap.mem_ker.mp (hsub hx)

theorem flag_repr_pivot {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (F : Fin (n+1) → Submodule K V) (ref : Module.Basis (Fin n) K V)
    (hmono : Monotone F) (hdim : ∀ k, Module.finrank K (F k)=k.val)
    (hmem : ∀ j, ref j ∈ F j.succ) {x : V} {j : Fin n}
    (hx : x ∈ F j.succ) (hn : x ∉ F j.castSucc) : ref.repr x j ≠ 0 := by
  intro hz
  apply hn
  rw [← ref.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i < j
  · apply Submodule.smul_mem
    exact hmono (show i.succ ≤ j.castSucc from by change i.val+1 ≤ j.val; omega) (hmem i)
  · have hzero : ref.repr x i=0 := by
      by_cases he : i=j
      · simpa [he] using hz
      · apply flag_repr_zero F ref hmono hdim hmem hx
        have hlt : j < i := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm he)
        exact Nat.succ_le_of_lt hlt
    simp [hzero]

theorem intrinsicAligned_coordinates {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (ref : Module.Basis (Fin n) K V)
    (F : Fin (n+1) → Submodule K V) (hmono : Monotone F)
    (hdim : ∀ k, Module.finrank K (F k)=k.val)
    (href : ∀ j, ref j ∈ F j.succ)
    (hb : ∀ c j, b c j ∈ F j.succ ∧ b c j ∉ F j.castSucc) :
    CommonFlagAligned K (fun c => (b c).map ref.equivFun) := by
  constructor
  · intro c j i h
    rw [Module.Basis.map_apply,Module.Basis.equivFun_apply]
    exact flag_repr_zero F ref hmono hdim href (hb c j).1 i (Nat.succ_le_of_lt h)
  · intro c j
    rw [Module.Basis.map_apply,Module.Basis.equivFun_apply]
    exact flag_repr_pivot F ref hmono hdim href (hb c j).1 (hb c j).2


/-- Literal intrinsic complete flags, with no assumption that original slots
are ordered or that the chosen ambient coordinates are adapted. -/
theorem commonCompleteFlag_common_root_max {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (h : HasCommonCompleteFlag b) :
    ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p, packValid b p →
        Relation.ReflTransGen (defectStep b (max (packDefect p) 2)) p z := by
  by_cases hn : n=0
  · subst n
    refine ⟨Equiv.refl _,?_,?_,?_⟩
    · intro c; exact Fin.elim0 c
    · intro c; exact Fin.elim0 c
    · intro p _
      have hp : p=Equiv.refl _ := by
        apply Equiv.ext
        intro x
        exact Fin.elim0 x.1
      subst p
      exact Relation.ReflTransGen.refl
  obtain ⟨F,e,_,hm,hd,hb⟩ := h
  let b' := reindexBases b (Equiv.refl _) e
  have hb' (c j : Fin n) : b' c j ∈ F j.succ ∧ b' c j ∉ F j.castSucc := by
    simpa [b',reindexBases_apply] using hb c j
  let c₀ : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  let ref := b' c₀
  let b'' := mapBasisFamily ref.equivFun b'
  have htr : CommonFlagAligned K b'' :=
    intrinsicAligned_coordinates b' ref F hm hd (fun j => (hb' c₀ j).1) hb'
  have hc := flagAligned_allRank_common_root_max K b'' htr
  obtain ⟨z,hz,hr,hp⟩ := hc
  have hroot : packValid b'' z ∧ packRainbow z ∧
      ∀ p, packValid b'' p →
        Relation.ReflTransGen (defectStep b'' (max (packDefect p) 2)) p z := ⟨hz,hr,hp⟩
  have hroot' := (equivalent_commonRootMax (mapBasisFamily_equivalent ref.equivFun b') z).mpr hroot
  exact (reindexBases_commonRoot_max_iff b (Equiv.refl _) e).mp ⟨z,hroot'⟩

theorem commonCompleteFlag_instanceNormalForm {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (h : HasCommonCompleteFlag b) :
    InstanceNormalForm b := by
  obtain ⟨z,hz,hr,hp⟩ := commonCompleteFlag_common_root_max b h
  refine ⟨z,hz,hr,fun p hv => ?_⟩
  exact Relation.ReflTransGen.mono (fun x y hxy =>
    ⟨hxy.1,hxy.2.1.trans (by omega),hxy.2.2.trans (by omega)⟩)
    p z (hp p hv)

end NextRiemannChallenge.TwoDefectNormalForm

namespace NextRiemannChallenge.TwoDefectNormalForm
open CampaignXXVIIPhaseThree

/-- The standard coordinate prefix is a submodule, not a set of
coordinate labels: every vector vanishes at indices at least k. -/
def coordinatePrefix (K : Type*) [Field K] {n : ℕ} (k : Fin (n+1)) :
    Submodule K (Fin n → K) where
  carrier := {v | ∀ i : Fin n, k.val ≤ i.val → v i=0}
  zero_mem' := by simp
  add_mem' hx hy := by
    intro i hi
    simp [hx i hi,hy i hi]
  smul_mem' a x hx := by
    intro i hi
    simp [hx i hi]

theorem mem_coordinatePrefix {K : Type*} [Field K] {n : ℕ}
    (k : Fin (n+1)) (v : Fin n → K) :
    v ∈ coordinatePrefix K k ↔ ∀ i : Fin n, k.val ≤ i.val → v i=0 := Iff.rfl

theorem coordinatePrefix_zero (K : Type*) [Field K] (n : ℕ) :
    coordinatePrefix K (0 : Fin (n+1)) = ⊥ := by
  ext v
  rw [mem_coordinatePrefix,Submodule.mem_bot]
  constructor
  · intro h
    funext i
    exact h i (by simp)
  · rintro rfl
    simp

theorem coordinatePrefix_monotone (K : Type*) [Field K] (n : ℕ) :
    Monotone (coordinatePrefix K (n:=n)) := by
  intro k l h v hv
  rw [mem_coordinatePrefix] at hv ⊢
  intro i hi
  exact hv i (le_trans h hi)

noncomputable def coordinatePrefixEquiv (K : Type*) [Field K] {n : ℕ}
    (k : Fin (n+1)) : coordinatePrefix K k ≃ₗ[K] (Fin k.val → K) where
  toFun v j := v.1 (Fin.castLE (by omega : k.val≤n) j)
  invFun w := ⟨fun i => if hi : i.val<k.val then w ⟨i.val,hi⟩ else 0,
    (mem_coordinatePrefix k _).mpr (by
      intro i hi
      simp [not_lt_of_ge hi])⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val<k.val
    · simp [hi]
    · have hz := (mem_coordinatePrefix k v.1).mp v.2 i (Nat.le_of_not_gt hi)
      simp [hi,hz]
  right_inv w := by
    funext j
    simp [j.isLt]
  map_add' v w := by rfl
  map_smul' a v := by rfl

theorem coordinatePrefix_finrank (K : Type*) [Field K] {n : ℕ}
    (k : Fin (n+1)) : Module.finrank K (coordinatePrefix K k)=k.val := by
  rw [LinearEquiv.finrank_eq (coordinatePrefixEquiv K k)]
  simp

theorem commonFlagAligned_implies_intrinsic (K : Type*) [Field K] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K (Fin n → K))
    (hb : CommonFlagAligned K b) : HasCommonCompleteFlag b := by
  refine ⟨coordinatePrefix K,fun _ => Equiv.refl _,coordinatePrefix_zero K n,
    coordinatePrefix_monotone K n,coordinatePrefix_finrank K,?_⟩
  intro c j
  constructor
  · rw [mem_coordinatePrefix]
    intro i hi
    exact hb.1 c j i (by
      change j.val < i.val
      simp only [Fin.val_succ] at hi
      omega)
  · intro h
    exact hb.2 c j ((mem_coordinatePrefix j.castSucc _).mp h j (by simp))

theorem intrinsicFlag_mapLinearEquiv {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {n : ℕ}
    (e : V ≃ₗ[K] W) (b : Fin n → Module.Basis (Fin n) K V)
    (hb : HasCommonCompleteFlag b) :
    HasCommonCompleteFlag (fun c => (b c).map e) := by
  obtain ⟨F,σ,h0,hm,hd,hb⟩ := hb
  refine ⟨fun k => (F k).map e.toLinearMap, σ, ?_,?_,?_,?_⟩
  · change (F 0).map e.toLinearMap=⊥
    rw [h0,Submodule.map_bot]
  · intro a c hac
    exact Submodule.map_mono (hm hac)
  · intro k
    rw [e.finrank_map_eq,hd]
  · intro c j
    simp only [Module.Basis.map_apply]
    constructor
    · exact Submodule.mem_map.mpr ⟨_,(hb c j).1,rfl⟩
    · intro h
      obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp h
      have hv' : v=b c (σ c j) := e.injective he
      exact (hb c j).2 (hv' ▸ hv)

theorem intrinsicFlag_reindexSlots {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (σ : Fin n → Equiv.Perm (Fin n)) (b : Fin n → Module.Basis (Fin n) K V)
    (hb : HasCommonCompleteFlag b) :
    HasCommonCompleteFlag (fun c => (b c).reindex (σ c)) := by
  obtain ⟨F,e,h0,hm,hd,hb⟩ := hb
  refine ⟨F,fun c => (e c).trans (σ c),h0,hm,hd,?_⟩
  intro c j
  simpa [Module.Basis.reindex_apply] using hb c j

def intrinsicFlagShear (K : Type*) [Field K] :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun x := ![x 0, x 1+x 0]
  invFun x := ![x 0, x 1-x 0]
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv x := by
    funext i
    fin_cases i <;> simp
  map_add' x y := by
    funext i
    fin_cases i <;> simp [add_assoc,add_comm,add_left_comm]
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [mul_add]

def intrinsicFlagWitnessSlots (c : Fin 2) : Equiv.Perm (Fin 2) :=
  if c=0 then Equiv.refl _ else Equiv.swap 0 1

noncomputable def intrinsicFlagWitness (K : Type*) [Field K] (c : Fin 2) :
    Module.Basis (Fin 2) K (Fin 2 → K) :=
  ((flagWitnessBases K c).map (intrinsicFlagShear K)).reindex (intrinsicFlagWitnessSlots c)

theorem intrinsicFlag_witness_hasCommonCompleteFlag (K : Type*) [Field K] :
    HasCommonCompleteFlag (intrinsicFlagWitness K) :=
  intrinsicFlag_reindexSlots intrinsicFlagWitnessSlots
    (fun c => (flagWitnessBases K c).map (intrinsicFlagShear K))
    (intrinsicFlag_mapLinearEquiv (intrinsicFlagShear K) (flagWitnessBases K)
      (commonFlagAligned_implies_intrinsic K _ (flagWitness_aligned K)))

theorem intrinsicFlag_witness_not_commonFlagAligned (K : Type*) [Field K] :
    HasCommonCompleteFlag (intrinsicFlagWitness K) ∧
      ¬ CommonFlagAligned K (intrinsicFlagWitness K) := by
  refine ⟨intrinsicFlag_witness_hasCommonCompleteFlag K,?_⟩
  intro h
  have hz := h.1 0 0 1 (by decide)
  simp [intrinsicFlagWitness,intrinsicFlagWitnessSlots,
    Module.Basis.map_apply,intrinsicFlagShear,flagWitnessBases_apply,flagWitnessVectors] at hz

end NextRiemannChallenge.TwoDefectNormalForm

namespace NextRiemannChallenge.TwoDefectNormalForm
open CampaignXXVIIPhaseThree

/-- The shear vector in the first basis spans a line in neither direction
of the second basis, over every field, including characteristic two.
Consequently no common ambient change of coordinates, source-slot
permutations and occurrence-wise unit scalings can make them identical. -/
theorem flagWitness_nonaligned_lines (K : Type*) [Field K] (j : Fin 2) (a : K) :
    flagWitnessBases K 0 1 ≠ a • flagWitnessBases K 1 j := by
  intro h
  fin_cases j
  · have hh := congrFun h 1
    simp [flagWitnessBases_apply,flagWitnessVectors] at hh
  · have hh := congrFun h 0
    simp [flagWitnessBases_apply,flagWitnessVectors] at hh


theorem flagWitness_not_rescaled_reordered_identical
    (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    (E : (Fin 2 → K) ≃ₗ[K] W)
    (s t : Equiv.Perm (Fin 2)) (u v : Fin 2 → Kˣ) :
    ¬ ∀ j : Fin 2,
      E ((u j : K) • flagWitnessBases K 0 (s j)) =
        E ((v j : K) • flagWitnessBases K 1 (t j)) := by
  intro h
  let j := s.symm 1
  have hj : s j = 1 := s.apply_symm_apply 1
  have he := E.injective (h j)
  rw [hj] at he
  have hh := congrArg (fun x : Fin 2 → K => (↑((u j)⁻¹) : K) • x) he
  simp only [smul_smul,← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hh
  exact flagWitness_nonaligned_lines K (t j) _ hh

end NextRiemannChallenge.TwoDefectNormalForm

namespace NextRiemannChallenge.TwoDefectNormalForm

/-- Two representations of the same labelled matroid may even use
different scalar fields. Equality of independent subsets is enough;
no projective-equivalence hypothesis is imposed. -/
def LabelIndependenceEquivalent {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {k r : ℕ}
    (b : Fin k → Module.Basis (Fin r) K V)
    (c : Fin k → Module.Basis (Fin r) L W) : Prop :=
  ∀ S : Finset (Fin k × Fin r),
    LinearIndependent K (fun x : S => b x.1.1 x.1.2) ↔
    LinearIndependent L (fun x : S => c x.1.1 x.1.2)

noncomputable def packBlockIndexEquiv {k r : ℕ} (p : PackState k r) (i : Fin k) :
    Fin r ≃ (packBlock p i) :=
  Equiv.ofBijective (fun j => ⟨p (i,j),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · intro a b h
      exact congrArg Prod.snd (p.injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp x.2
      exact ⟨j,Subtype.ext hj⟩)

theorem packBlockIndexEquiv_apply {k r : ℕ} (p : PackState k r) (i : Fin k) (j : Fin r) :
    (packBlockIndexEquiv p i j).1 = p (i,j) := rfl

theorem packBlock_independent_iff {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {k r : ℕ}
    (b : Fin k → Module.Basis (Fin r) K V) (p : PackState k r) (i : Fin k) :
    LinearIndependent K (fun j : Fin r => b (p (i,j)).1 (p (i,j)).2) ↔
      LinearIndependent K (fun x : packBlock p i => b x.1.1 x.1.2) := by
  let e := packBlockIndexEquiv p i
  constructor
  · intro h
    have hh := h.comp e.symm e.symm.injective
    have he (x : packBlock p i) : p (i,e.symm x)=x.1 := by
      rw [← packBlockIndexEquiv_apply p i (e.symm x)]
      exact congrArg Subtype.val (e.apply_symm_apply x)
    change LinearIndependent K (fun x : packBlock p i =>
      b (p (i,e.symm x)).1 (p (i,e.symm x)).2) at hh
    simpa only [he] using hh
  · intro h
    have hh := h.comp e e.injective
    change LinearIndependent K (fun j : Fin r =>
      b (e j).1.1 (e j).1.2) at hh
    have he (j : Fin r) : (e j).1=p (i,j) := packBlockIndexEquiv_apply p i j
    simpa only [he] using hh

theorem labelIndependenceEquivalent_packValidity {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {k r : ℕ}
    {b : Fin k → Module.Basis (Fin r) K V}
    {c : Fin k → Module.Basis (Fin r) L W}
    (he : LabelIndependenceEquivalent b c) : PackValidityEquivalent b c := by
  intro p
  unfold packValid
  simp_rw [packBlock_independent_iff]
  exact forall_congr' (fun i => he (packBlock p i))

theorem instanceNormalForm_labelIndependence {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] {n : ℕ}
    {b : Fin n → Module.Basis (Fin n) K V}
    {c : Fin n → Module.Basis (Fin n) L W}
    (he : LabelIndependenceEquivalent b c) : InstanceNormalForm b ↔ InstanceNormalForm c :=
  equivalent_instanceNormalForm (labelIndependenceEquivalent_packValidity he)

end NextRiemannChallenge.TwoDefectNormalForm

namespace NextRiemannChallenge.TwoDefectNormalForm
universe u v w

/-- Exact carrier-level checks supplement the four proposition equivalences. -/
theorem standalone_packValid_iff_frozen {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p : PackState k r) :
    packValid b p ↔ CampaignXXVII.packValid b p := Iff.rfl

theorem standalone_twoBlockMove_iff_frozen {k r : ℕ} (p q : PackState k r) :
    twoBlockMove p q ↔ CampaignXXVII.twoBlockMove p q := Iff.rfl

theorem standalone_packStep_iff_frozen {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) :
    packStep b p q ↔ CampaignXXVII.packStep b p q := Iff.rfl

theorem standalone_packRainbow_iff_frozen {n : ℕ} (p : PackState n n) :
    packRainbow p ↔ CampaignXXVII.packRainbow p := Iff.rfl

theorem standalone_packColours_eq_frozen {n : ℕ} (p : PackState n n) (c : Fin n) :
    packColours p c = CampaignXXVII.packColours p c := rfl

theorem standalone_packDefect_eq_frozen {n : ℕ} (p : PackState n n) :
    packDefect p = CampaignXXVII.packDefect p := rfl

theorem standalone_defectStep_iff_frozen {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V)
    (B : ℕ) (p q : PackState n n) :
    defectStep b B p q ↔ CampaignXXVII.defectStep b B p q := Iff.rfl

theorem nonMatroid_saddle_three_not_matroid :
    (0 : Fin 9) ∈ CampaignXXVIIPhaseTwo.barrierBlock 0 ∧
    (0 : Fin 9) ∉ CampaignXXVIIPhaseTwo.barrierBlock 1 ∧
    ∀ y ∈ CampaignXXVIIPhaseTwo.barrierBlock 1,
      y∉CampaignXXVIIPhaseTwo.barrierBlock 0 →
      insert y ((CampaignXXVIIPhaseTwo.barrierBlock 0).erase 0) ∉
        CampaignXXVIIPhaseTwo.barrierAllowed :=
  CampaignXXVIIPhaseTwo.barrierNonMatroid

theorem instanceNormalForm_mapLinearEquiv {K : Type u} {V : Type v} {W : Type w}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (e : V ≃ₗ[K] W) :
    InstanceNormalForm b ↔ InstanceNormalForm (fun c => (b c).map e) :=
  mapBasisFamily_instanceNormalForm e b

theorem instanceNormalForm_unitsSMul {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (a : Fin n → Fin n → Kˣ) :
    InstanceNormalForm b ↔ InstanceNormalForm (fun c => (b c).unitsSMul (a c)) :=
  unitScaleBasisFamily_instanceNormalForm a b

theorem reindexBases_colors_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (π : Equiv.Perm (Fin k)) :
    reindexBases b π (fun _ => Equiv.refl _) = b ∘ π := by
  funext c
  change (b (π c)).reindex (Equiv.refl (Fin r)).symm=b (π c)
  simp

theorem reindexBases_slots_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V)
    (σ : Fin k → Equiv.Perm (Fin r)) :
    reindexBases b (Equiv.refl _) (fun c => (σ c).symm) =
      fun c => (b c).reindex (σ c) := by
  funext c
  change (b c).reindex ((σ c).symm).symm=(b c).reindex (σ c)
  rw [Equiv.symm_symm]

theorem instanceNormalForm_reindexColors {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (π : Equiv.Perm (Fin n)) :
    InstanceNormalForm b ↔ InstanceNormalForm (b ∘ π) := by
  simpa only [reindexBases_colors_eq] using
    (reindexBases_InstanceNormalForm_iff b π (fun _ => Equiv.refl _)).symm

theorem instanceNormalForm_reindexSlots {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (σ : Fin n → Equiv.Perm (Fin n)) :
    InstanceNormalForm b ↔ InstanceNormalForm (fun c => (b c).reindex (σ c)) := by
  simpa only [reindexBases_slots_eq] using
    (reindexBases_InstanceNormalForm_iff b (Equiv.refl _) (fun c => (σ c).symm)).symm

theorem packDefect_reindexColors {n : ℕ} (π : Equiv.Perm (Fin n)) (p : PackState n n) :
    packDefect (reindexPack π (fun _ => Equiv.refl _) p)=packDefect p :=
  reindexPack_defect π (fun _ => Equiv.refl _) p

theorem packRainbow_reindexColors {n : ℕ} (π : Equiv.Perm (Fin n)) (p : PackState n n) :
    packRainbow (reindexPack π (fun _ => Equiv.refl _) p) ↔ packRainbow p :=
  reindexPack_rainbow_iff π (fun _ => Equiv.refl _) p

theorem defectStep_reindexColors {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (π : Equiv.Perm (Fin n))
    (B : ℕ) (p q : PackState n n) :
    defectStep (b ∘ π) B (reindexPack π (fun _ => Equiv.refl _) p)
        (reindexPack π (fun _ => Equiv.refl _) q) ↔ defectStep b B p q := by
  simpa only [reindexBases_colors_eq] using
    reindexPack_defectStep_iff b π (fun _ => Equiv.refl _) B p q

theorem defectPath_reindexColors {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (π : Equiv.Perm (Fin n))
    (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep (b ∘ π) B) (reindexPack π (fun _ => Equiv.refl _) p)
        (reindexPack π (fun _ => Equiv.refl _) q) ↔
      Relation.ReflTransGen (defectStep b B) p q := by
  simpa only [reindexBases_colors_eq] using
    reindexPack_defectPath_iff b π (fun _ => Equiv.refl _) B p q

theorem packDefect_reindexSlots {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n)) (p : PackState n n) :
    packDefect (reindexPack (Equiv.refl _) (fun c => (σ c).symm) p)=packDefect p :=
  reindexPack_defect (Equiv.refl _) (fun c => (σ c).symm) p

theorem packRainbow_reindexSlots {n : ℕ} (σ : Fin n → Equiv.Perm (Fin n)) (p : PackState n n) :
    packRainbow (reindexPack (Equiv.refl _) (fun c => (σ c).symm) p) ↔ packRainbow p :=
  reindexPack_rainbow_iff (Equiv.refl _) (fun c => (σ c).symm) p

theorem defectStep_reindexSlots {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (σ : Fin n → Equiv.Perm (Fin n))
    (B : ℕ) (p q : PackState n n) :
    defectStep (fun c => (b c).reindex (σ c)) B
      (reindexPack (Equiv.refl _) (fun c => (σ c).symm) p)
      (reindexPack (Equiv.refl _) (fun c => (σ c).symm) q) ↔ defectStep b B p q := by
  simpa only [reindexBases_slots_eq] using
    reindexPack_defectStep_iff b (Equiv.refl _) (fun c => (σ c).symm) B p q

theorem defectPath_reindexSlots {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (σ : Fin n → Equiv.Perm (Fin n))
    (B : ℕ) (p q : PackState n n) :
    Relation.ReflTransGen (defectStep (fun c => (b c).reindex (σ c)) B)
      (reindexPack (Equiv.refl _) (fun c => (σ c).symm) p)
      (reindexPack (Equiv.refl _) (fun c => (σ c).symm) q) ↔
    Relation.ReflTransGen (defectStep b B) p q := by
  simpa only [reindexBases_slots_eq] using
    reindexPack_defectPath_iff b (Equiv.refl _) (fun c => (σ c).symm) B p q

theorem intrinsicCompleteFlag_common_root_max {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (h : HasCommonCompleteFlag b) :
    ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid b p →
        Relation.ReflTransGen (defectStep b (max (packDefect p) 2)) p z :=
  commonCompleteFlag_common_root_max b h

theorem intrinsicCompleteFlag_twoDefectNormalForm {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Fin n → Module.Basis (Fin n) K V) (h : HasCommonCompleteFlag b) :
    InstanceNormalForm b := commonCompleteFlag_instanceNormalForm b h

end NextRiemannChallenge.TwoDefectNormalForm
