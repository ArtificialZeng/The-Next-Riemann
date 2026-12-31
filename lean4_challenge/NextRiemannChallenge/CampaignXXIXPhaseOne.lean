module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace NextRiemannChallenge.CampaignXXIX
open scoped BigOperators
open Finset
abbrev Cube (n : ℕ) := Fin n → ZMod 2
variable {n : ℕ}
def weight (x : Cube n) : ℕ := (univ.filter fun i => x i ≠ 0).card
def dot (a x : Cube n) : ZMod 2 := ∑ i, a i * x i
def chi (a x : Cube n) : ℝ := if dot a x = 0 then 1 else -1
def signFn (f : Cube n → Bool) (x : Cube n) : ℝ := if f x then -1 else 1
def walsh (g : Cube n → ℝ) (a : Cube n) : ℝ := (∑ x, g x * chi a x) / (2:ℝ)^n
def influence (f : Cube n → Bool) : ℝ := ∑ a, (weight a : ℝ) * (walsh (signFn f) a)^2
def sparsity (f : Cube n → Bool) : ℕ := (univ.filter fun a => walsh (signFn f) a ≠ 0).card
def unitBit (i : Fin n) : Cube n := Pi.single i 1
def majority (x : Cube n) : Bool := decide (n < 2 * weight x)
def codim (U : Submodule (ZMod 2) (Cube n)) : ℕ := n - Module.finrank (ZMod 2) U


/-- Binary dot product and real character multiplication. -/
theorem dot_add_right (a x y : Cube n) : dot a (x+y)=dot a x+dot a y := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot_symm (a x : Cube n) : dot a x=dot x a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem chi_symm (a x : Cube n) : chi a x=chi x a := by
  unfold chi
  rw [dot_symm]

theorem zmod2_value (z : ZMod 2) : z=0 ∨ z=1 := by
  have hlt := ZMod.val_lt z
  have h : z.val=0 ∨ z.val=1 := by omega
  rcases h with h|h
  · left; exact ZMod.val_injective 2 (by simpa using h)
  · right; exact ZMod.val_injective 2 (by simpa [show (1:ZMod 2).val=1 by decide] using h)

theorem binary_sign_add (a b : ZMod 2) :
    (if a+b=0 then (1:ℝ) else -1)=
      (if a=0 then 1 else -1)*(if b=0 then 1 else -1) := by
  rcases zmod2_value a with rfl|rfl <;> rcases zmod2_value b with rfl|rfl <;>
    simp [show (1+1:ZMod 2)=0 by decide,show (1:ZMod 2)≠0 by decide]

theorem chi_add_right (a x y : Cube n) : chi a (x+y)=chi a x*chi a y := by
  unfold chi
  rw [dot_add_right]
  exact binary_sign_add (dot a x) (dot a y)

theorem chi_add_left (a b x : Cube n) : chi (a+b) x=chi a x*chi b x := by
  rw [chi_symm (a+b) x,chi_add_right,chi_symm x a,chi_symm x b]

theorem chi_zero_left (x : Cube n) : chi 0 x=1 := by simp [chi,dot]
theorem chi_zero_right (a : Cube n) : chi a 0=1 := by simp [chi,dot]

theorem chi_sq (a x : Cube n) : (chi a x)^2=1 := by
  unfold chi
  split_ifs <;> norm_num

theorem dot_unitBit (a : Cube n) (i : Fin n) : dot a (unitBit i)=a i := by
  unfold dot unitBit
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem chi_unitBit (a : Cube n) (i : Fin n) :
    chi a (unitBit i) = if a i=0 then 1 else -1 := by
  unfold chi
  rw [dot_unitBit]

theorem cube_card (n : ℕ) : Fintype.card (Cube n)=2^n := by
  simp [Cube,ZMod.card]

theorem cube_card_real (n : ℕ) : (Fintype.card (Cube n):ℝ)=(2:ℝ)^n := by
  rw [cube_card]
  push_cast
  rfl

theorem cube_add_self (a : Cube n) : a+a=0 := by
  funext i
  change a i+a i=0
  rcases zmod2_value (a i) with h|h <;> rw [h] <;> decide

theorem cube_add_zero_iff (a b : Cube n) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    calc
      a = a+0 := by simp
      _ = a+(b+b) := by rw [cube_add_self]
      _ = b := by rw [←add_assoc,h,zero_add]
  · intro h; rw [h,cube_add_self]

/-- The unnormalized character sum vanishes off the zero index. -/
theorem chi_sum (a : Cube n) :
    (∑ x, chi a x)=if a=0 then (2:ℝ)^n else 0 := by
  classical
  by_cases ha:a=0
  · subst a
    simp [chi_zero_left]
  · have hex : ∃ i, a i≠0 := by
      by_contra! hn
      exact ha (funext hn)
    obtain ⟨i,hi⟩ := hex
    have hneg (x:Cube n) : chi a (x+unitBit i) = -chi a x := by
      rw [chi_add_right,chi_unitBit,ite_eq_right hi,mul_neg_one]
    have hsum : (∑ x,chi a (x+unitBit i))=∑x,chi a x :=
      Equiv.sum_comp (Equiv.addRight (unitBit i)) (chi a)
    simp_rw [hneg] at hsum
    rw [Finset.sum_neg_distrib] at hsum
    rw [ite_eq_right ha]
    linarith

theorem chi_orthogonal (a b : Cube n) :
    (∑ x,chi a x*chi b x)=if a=b then (2:ℝ)^n else 0 := by
  simp_rw [←chi_add_left]
  rw [chi_sum]
  by_cases h:a=b
  · simp [h,cube_add_self]
  · have hn : a+b≠0 := fun h'=>h ((cube_add_zero_iff a b).mp h')
    simp [h,hn]

/-- Native Walsh inversion, with the full finite cube and exact real
normalization. No Boolean restriction is needed on the input function. -/
theorem walsh_inversion (g : Cube n→ℝ) (x : Cube n) :
    (∑ a,walsh g a*chi a x)=g x := by
  classical
  have hN : (2:ℝ)^n≠0 := pow_ne_zero _ (by norm_num)
  calc
    _ = (∑ a,∑ y,g y*chi a y*chi a x)/(2:ℝ)^n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      unfold walsh
      rw [←Finset.sum_mul,div_mul_eq_mul_div]
    _ = (∑ y,g y*∑ a,chi a y*chi a x)/(2:ℝ)^n := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = (∑ y, if y=x then g y*(2:ℝ)^n else 0)/(2:ℝ)^n := by
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      have h : (∑ a,chi a y*chi a x)=if y=x then (2:ℝ)^n else 0 := by
        calc
          _ = ∑ a,chi y a*chi x a := by
            apply Finset.sum_congr rfl
            intro a _
            rw [chi_symm a y,chi_symm a x]
          _ = _ := chi_orthogonal y x
      rw [h]
      split_ifs <;> simp
    _ = g x := by simp [hN]

theorem walsh_parseval (g : Cube n→ℝ) :
    (∑ a,(walsh g a)^2)=(∑ x,(g x)^2)/(2:ℝ)^n := by
  calc
    _ = (∑ a,∑ x,g x*chi a x*walsh g a)/(2:ℝ)^n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_two,←Finset.sum_mul]
      conv_lhs => lhs; unfold walsh
      rw [div_mul_eq_mul_div]
    _ = (∑ x,g x*∑ a,walsh g a*chi a x)/(2:ℝ)^n := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by simp [walsh_inversion,pow_two]

theorem walsh_shift (g : Cube n→ℝ) (u a : Cube n) :
    walsh (fun x=>g (x+u)) a=chi a u*walsh g a := by
  unfold walsh
  have h : (∑ x,g (x+u)*chi a x)=chi a u*∑ x,g x*chi a x := by
    rw [←Equiv.sum_comp (Equiv.addRight u) (fun x=>g x*chi a x),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change g (x+u)*chi a x=chi a u*(g (x+u)*chi a (x+u))
    rw [chi_add_right]
    calc
      _ = g (x+u)*chi a x*(chi a u)^2 := by rw [chi_sq,mul_one]
      _ = _ := by ring
  rw [h,mul_div_assoc]

theorem walsh_half_difference (g h : Cube n→ℝ) (a:Cube n) :
    walsh (fun x=>(g x-h x)/2) a=(walsh g a-walsh h a)/2 := by
  unfold walsh
  simp_rw [div_mul_eq_mul_div,sub_mul,←Finset.sum_div,Finset.sum_sub_distrib]
  ring

noncomputable def flipDiff (f:Cube n→Bool) (i:Fin n) (x:Cube n) : ℝ :=
  (signFn f x-signFn f (x+unitBit i))/2

theorem walsh_flipDiff (f:Cube n→Bool) (i:Fin n) (a:Cube n) :
    walsh (flipDiff f i) a=if a i≠0 then walsh (signFn f) a else 0 := by
  unfold flipDiff
  rw [walsh_half_difference,walsh_shift,chi_unitBit]
  by_cases h:a i=0 <;> simp [h]

theorem flipDiff_sq (f:Cube n→Bool) (i:Fin n) (x:Cube n) :
    (flipDiff f i x)^2=if f x≠f (x+unitBit i) then (1:ℝ) else 0 := by
  cases h:f x <;> cases h':f (x+unitBit i) <;> norm_num [flipDiff,signFn,h,h']

theorem influence_flip_identity (f:Cube n→Bool) :
    influence f=∑ i,(∑ x,if f x≠f (x+unitBit i) then (1:ℝ) else 0)/(2:ℝ)^n := by
  calc
    _ = ∑ a,∑ i,if a i≠0 then (walsh (signFn f) a)^2 else 0 := by
      unfold influence
      apply Finset.sum_congr rfl
      intro a _
      rw [←Finset.sum_filter]
      simp [weight,nsmul_eq_mul]
    _ = ∑ i,∑ a,(walsh (flipDiff f i) a)^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [walsh_flipDiff]
      split_ifs <;> simp
    _ = _ := by simp_rw [walsh_parseval,flipDiff_sq]

theorem signFn_sq (f:Cube n→Bool) (x:Cube n) : (signFn f x)^2=1 := by
  cases h:f x <;> norm_num [signFn,h]

theorem signFn_parseval (f : Cube n→Bool) : (∑ a,(walsh (signFn f) a)^2)=1 := by
  rw [walsh_parseval]
  simp [signFn_sq]

theorem walsh_character (a b:Cube n) (c:ℝ) :
    walsh (fun x=>c*chi a x) b=if a=b then c else 0 := by
  unfold walsh
  calc
    _ = (c*∑ x,chi a x*chi b x)/(2:ℝ)^n := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [chi_orthogonal]
      by_cases h:a=b <;> simp [h,ne_of_gt (by positivity : 0<(2:ℝ)^n)]

theorem sparsity_positive (f:Cube n→Bool) : 0<sparsity f := by
  by_contra! h
  have he : (univ.filter fun a=>walsh (signFn f) a≠0)=∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hz (a:Cube n) : walsh (signFn f) a=0 := by
    by_contra hh
    have hm : a∈(univ.filter fun a=>walsh (signFn f) a≠0) := by simp [hh]
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  have hP := signFn_parseval f
  simp [hz] at hP

/-- At most one Fourier coefficient is nonzero precisely for a signed
parity, including the constant functions when the parity index is zero. -/
theorem sparsity_le_one_iff_signed_parity (f:Cube n→Bool) :
    sparsity f≤1 ↔ ∃ a:Cube n,∀ x,signFn f x=signFn f 0*chi a x := by
  constructor
  · intro hs
    let A := univ.filter fun a=>walsh (signFn f) a≠0
    have hcard : A.card=1 := by
      have hp := sparsity_positive f
      change 0<A.card at hp
      change A.card≤1 at hs
      omega
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
    have hzero (b:Cube n) (hb:b≠a) : walsh (signFn f) b=0 := by
      by_contra h
      have hm : b∈A := by simp [A,h]
      rw [ha,Finset.mem_singleton] at hm
      exact hb hm
    have hi (x:Cube n) : signFn f x=walsh (signFn f) a*chi a x := by
      rw [←walsh_inversion (signFn f) x]
      exact Finset.sum_eq_single a (fun b _ hb=>by rw [hzero b hb,zero_mul])
        (fun h=>False.elim (h (Finset.mem_univ _)))
    have hcoef : walsh (signFn f) a=signFn f 0 := by
      simpa [chi_zero_right] using (hi 0).symm
    exact ⟨a,fun x=>by rw [hi x,hcoef]⟩
  · rintro ⟨a,ha⟩
    have hfun : signFn f = fun x=>signFn f 0*chi a x := funext ha
    unfold sparsity
    have hsub : (univ.filter fun b=>walsh (signFn f) b≠0)⊆{a} := by
      intro b hb
      have hne := (Finset.mem_filter.mp hb).2
      rw [hfun,walsh_character] at hne
      by_contra hn
      have hba:b≠a := by simpa using hn
      exact hne (ite_eq_right (Ne.symm hba))
    exact (Finset.card_le_card hsub).trans (by simp)



/-- Sparsity of a Walsh index in a chosen full linear frame. -/
def frameCost (B:Module.Basis (Fin n) (ZMod 2) (Cube n)) (a:Cube n) : ℕ :=
  weight (fun i=>B.repr a i)

theorem frameCost_standard (a:Cube n) :
    frameCost (Pi.basisFun (ZMod 2) (Fin n)) a=weight a := by
  unfold frameCost
  congr 1

/-- Extend an independent subset spanning S to an actual basis of the
full binary cube. Its indices lying in S support every vector in S,
and their number is bounded by the literal cardinality of S. -/
theorem frameCost_small_support (S:Finset (Cube n)) :
    ∃ B:Module.Basis (Fin n) (ZMod 2) (Cube n),
      ∀ a∈S,frameCost B a≤S.card := by
  classical
  obtain ⟨t,ht,hspan,hl⟩ := exists_linearIndependent (ZMod 2) (S:Set (Cube n))
  have htLI : LinearIndepOn (ZMod 2) id t := hl
  let b0 := Module.Basis.extend htLI
  let e := b0.indexEquiv (Pi.basisFun (ZMod 2) (Fin n))
  let B := b0.reindex e
  let P := Finset.univ.filter (fun i:Fin n=>B i∈S)
  have htimage : t⊆B '' (P:Set (Fin n)) := by
    intro a ha
    have h' : a∈htLI.extend (Set.subset_univ t) := htLI.subset_extend (Set.subset_univ t) ha
    let z : htLI.extend (Set.subset_univ t) := ⟨a,h'⟩
    have hB : B (e z)=a := by
      change (b0.reindex e) (e z)=a
      rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
      exact Module.Basis.extend_apply_self htLI z
    refine ⟨e z,?_,hB⟩
    change e z∈P
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,hB.symm ▸ ht ha⟩
  have hPcard : P.card≤S.card := by
    have hsubset : P.image B⊆S := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hi).2
    have hc := Finset.card_le_card hsubset
    rwa [Finset.card_image_of_injective P B.injective] at hc
  refine ⟨B,fun a ha=>?_⟩
  have hmem : a∈Submodule.span (ZMod 2) (B '' (P:Set (Fin n))) := by
    apply Submodule.span_mono htimage
    rw [hspan]
    exact Submodule.subset_span ha
  have hsupp := B.repr_support_subset_of_mem_span (P:Set (Fin n)) hmem
  have hsub : (Finset.univ.filter (fun i:Fin n=>B.repr a i≠0))⊆P := by
    intro i hi
    apply hsupp
    exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans hPcard



/-- In the binary field the only nonzero coordinate is one. -/
theorem bit_nonzero_eq_one : ∀ a : ZMod 2, a≠0 → a=1 := by decide

theorem bit_one_add_one : (1 : ZMod 2)+1=0 := by decide

theorem cube_weight_zero_count (y : Cube n) :
    weight y + (univ.filter fun i : Fin n => y i=0).card=n := by
  unfold weight
  simpa [not_not] using
    (Finset.card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (fun i => y i≠0))

/-- Choose a minimum-weight word in the affine coset. Restriction of U
to its zero coordinates is injective: a nonzero direction supported
inside the word's support would flip at least one one to zero and no
zeros to ones, contradicting minimality. -/
theorem affineCoset_low_weight (U : Submodule (ZMod 2) (Cube n)) (x : Cube n) :
    ∃ y : Cube n, y-x∈U ∧ weight y≤codim U := by
  classical
  let P (k : ℕ) := ∃ y : Cube n, y-x∈U ∧ weight y=k
  have hex : ∃ k, P k := ⟨weight x,x,by simp,rfl⟩
  obtain ⟨y,hy,hyw⟩ := Nat.find_spec hex
  have hmin (z : Cube n) (hz : z-x∈U) : weight y≤weight z := by
    rw [hyw]
    exact Nat.find_min' hex ⟨z,hz,rfl⟩
  let p : U →ₗ[ZMod 2] ({i : Fin n // y i=0} → ZMod 2) :=
    { toFun := fun u i => u.val i.val
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
  have hp : Function.Injective p := by
    intro u v huv
    by_contra hne
    let w : U := u-v
    have hwzero (i : Fin n) (hi : y i=0) : w.val i=0 := by
      have he := congrFun huv (⟨i,hi⟩ : {i : Fin n // y i=0})
      change u.val i=v.val i at he
      change u.val i-v.val i=0
      rw [he,sub_self]
    have hwne : w.val ≠ (0 : Cube n) := by
      intro h
      apply hne
      apply sub_eq_zero.mp
      apply Subtype.ext
      exact h
    obtain ⟨i,hi⟩ : ∃ i, w.val i≠0 := by
      by_contra! h
      apply hwne
      funext j
      exact h j
    have hyi : y i≠0 := fun h => hi (hwzero i h)
    have hs : (univ.filter fun j : Fin n => (y+w.val) j≠0) ⊆
        (univ.filter fun j : Fin n => y j≠0) := by
      intro j hj
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply] at hj ⊢
      intro hz
      exact hj (by rw [hz,hwzero j hz,zero_add])
    have hs' : (univ.filter fun j : Fin n => (y+w.val) j≠0) ⊂
        (univ.filter fun j : Fin n => y j≠0) := by
      apply (Finset.ssubset_iff_of_subset hs).mpr
      refine ⟨i,by simp [hyi],?_⟩
      simp [Pi.add_apply,bit_nonzero_eq_one _ hyi,bit_nonzero_eq_one _ hi,bit_one_add_one]
    have hlt : weight (y+w.val)<weight y := Finset.card_lt_card hs'
    have hmem : (y+w.val)-x∈U := by
      rw [show (y+w.val)-x=(y-x)+w.val by abel]
      exact U.add_mem hy w.property
    exact (not_lt_of_ge (hmin _ hmem)) hlt
  have hd := LinearMap.finrank_le_finrank_of_injective hp
  rw [Module.finrank_pi,Fintype.card_subtype] at hd
  have hc := cube_weight_zero_count y
  exact ⟨y,hy,by unfold codim; omega⟩

theorem bit_sub_one_ne_zero : ∀ a : ZMod 2, a-1≠0 ↔ a=0 := by decide

theorem cube_weight_flip (z : Cube n) :
    weight z + weight (z-(fun _ => (1:ZMod 2)))=n := by
  have hf : (univ.filter fun i : Fin n => ((z-(fun _ : Fin n => (1:ZMod 2))) : Cube n) i≠0) =
      (univ.filter fun i : Fin n => z i=0) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Pi.sub_apply]
    exact bit_sub_one_ne_zero (z i)
  unfold weight
  rw [hf]
  exact cube_weight_zero_count z

/-- Apply the minimum-support result to the complement-translated
coset and negate its fixed all-ones translation. -/
theorem affineCoset_high_weight (U : Submodule (ZMod 2) (Cube n)) (x : Cube n) :
    ∃ y : Cube n, y-x∈U ∧ Module.finrank (ZMod 2) U≤weight y := by
  let o : Cube n := fun _ => 1
  obtain ⟨z,hz,hw⟩ := affineCoset_low_weight U (x+o)
  have hdim : Module.finrank (ZMod 2) U≤n := by
    simpa [Module.finrank_pi] using U.finrank_le
  refine ⟨z-o,?_,?_⟩
  · rw [show z-o-x=z-(x+o) by abel]
    exact hz
  · have hc := cube_weight_flip z
    change weight z + weight (z-o)=n at hc
    unfold codim at hw
    omega

/-- Every monochromatic majority affine flat has codimension at least
half the ambient Boolean dimension, including the even tie convention. -/
theorem majority_flat (U : Submodule (ZMod 2) (Cube n)) (x : Cube n) (b : Bool)
    (h : ∀ y ∈ U, majority (x+y)=b) : n≤2*codim U := by
  cases b
  · obtain ⟨z,hz,hw⟩ := affineCoset_high_weight U x
    have hm := h (z-x) hz
    rw [show x+(z-x)=z by abel] at hm
    simp [majority] at hm
    unfold codim
    omega
  · obtain ⟨y,hy,hw⟩ := affineCoset_low_weight U x
    have hm := h (y-x) hy
    rw [show x+(y-x)=y by abel] at hm
    simp [majority] at hm
    omega


open Classical in
/-- A translate of U has exactly 2^(dim U) points, hence uniform-cube
mass 2^(-codim U). The equivalence uses actual additive translation. -/
theorem card_coset87 (U : Submodule (ZMod 2) (Cube n)) (x : Cube n) :
    ((univ.filter fun y => y-x∈U).card : ℝ) / 2^n = ((2:ℝ)^codim U)⁻¹ := by
  classical
  let e : {y : Cube n // y-x∈U} ≃ U :=
    { toFun := fun y => ⟨y.val-x,y.property⟩
      invFun := fun u => ⟨x+u.val,by
        rw [show x+u.val-x=u.val by abel]
        exact u.property⟩
      left_inv := by intro y; apply Subtype.ext; change x+(y.val-x)=y.val; abel
      right_inv := by intro u; apply Subtype.ext; change x+u.val-x=u.val; abel }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card] at hcard
  let d := Module.finrank (ZMod 2) U
  have hd : d≤n := by simpa [d,Module.finrank_pi] using U.finrank_le
  have hsum : d+codim U=n := by unfold codim; omega
  have hpow : (2:ℝ)^n = 2^d * 2^(codim U) := by rw [← pow_add,hsum]
  rw [hcard,hpow]
  push_cast
  change (2:ℝ)^d / (2^d * 2^(codim U)) = _
  field_simp


/-- The two bit values and their characteristic-two translation rules. -/
theorem maj_bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem maj_bit_toggle_twice : ∀ a b : ZMod 2, a + b + b = a := by decide

theorem maj_flip_twice (x : Cube n) (i : Fin n) :
    (x + unitBit i) + unitBit i = x := by
  funext j
  exact maj_bit_toggle_twice _ _

def majFlipEquiv (i : Fin n) : Cube n ≃ Cube n where
  toFun x := x + unitBit i
  invFun x := x + unitBit i
  left_inv x := maj_flip_twice x i
  right_inv x := maj_flip_twice x i

theorem maj_unit_injective : Function.Injective (unitBit (n:=n)) := by
  intro i j h
  by_contra hne
  have hh := congrFun h i
  simp [unitBit,hne] at hh

theorem maj_weight_flip_zero (x : Cube n) (i : Fin n) (hx : x i = 0) :
    weight (x + unitBit i) = weight x + 1 := by
  have heq : (univ.filter fun j => (x + unitBit i) j ≠ 0) =
      insert i (univ.filter fun j => x j ≠ 0) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    by_cases h : j = i
    · subst j
      simp [unitBit,hx]
    · simp [unitBit,h]
  unfold weight
  rw [heq,Finset.card_insert_of_notMem]
  simp [hx]

theorem maj_flip_zero_mono (x : Cube n) (i : Fin n) (hx : x i = 0)
    (h : majority x = true) : majority (x + unitBit i) = true := by
  unfold majority at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  rw [maj_weight_flip_zero x i hx]
  omega

theorem maj_flip_one_mono (x : Cube n) (i : Fin n) (hx : x i = 1)
    (h : majority (x + unitBit i) = true) : majority x = true := by
  have hz : (x + unitBit i) i = 0 := by
    simpa [unitBit,hx] using (show (1+1:ZMod 2)=0 by decide)
  have hh := maj_flip_zero_mono (x + unitBit i) i hz h
  rwa [maj_flip_twice] at hh

theorem maj_dot_unit (x : Cube n) (i : Fin n) : dot (unitBit i) x = x i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp [unitBit]
  · intro j _ hj
    simp [unitBit,hj]
  · simp

theorem maj_chi_unit (x : Cube n) (i : Fin n) :
    chi (unitBit i) x = if x i = 0 then 1 else -1 := by
  simp [chi,maj_dot_unit]

theorem maj_chi_flip (x : Cube n) (i : Fin n) :
    chi (unitBit i) (x + unitBit i) = - chi (unitBit i) x := by
  simp only [maj_chi_unit]
  rcases maj_bit_cases (x i) with hx|hx
  · simp [unitBit,hx]
  · simp [unitBit,hx,show (1+1:ZMod 2)=0 by decide]

/-- Monotone Boolean functions have a first-level Walsh coefficient equal to
    their coordinate influence; here the monotone function is majority. -/
theorem maj_edge_pair (x : Cube n) (i : Fin n) :
    (signFn majority x - signFn majority (x + unitBit i)) * chi (unitBit i) x =
      2 * (if majority x ≠ majority (x + unitBit i) then (1 : ℝ) else 0) := by
  rcases maj_bit_cases (x i) with hx|hx
  · have hm := maj_flip_zero_mono x i hx
    cases h₁ : majority x <;> cases h₂ : majority (x + unitBit i)
    · simp [signFn,maj_chi_unit,hx,h₁,h₂]
    · norm_num [signFn,maj_chi_unit,hx,h₁,h₂]
    · exact False.elim (by simpa [h₂] using hm h₁)
    · simp [signFn,maj_chi_unit,hx,h₁,h₂]
  · have hm := maj_flip_one_mono x i hx
    cases h₁ : majority x <;> cases h₂ : majority (x + unitBit i)
    · simp [signFn,maj_chi_unit,hx,h₁,h₂]
    · exact False.elim (by simpa [h₁] using hm h₂)
    · norm_num [signFn,maj_chi_unit,hx,h₁,h₂]
    · simp [signFn,maj_chi_unit,hx,h₁,h₂]

theorem maj_flipped_walsh_sum (i : Fin n) :
    (∑ x : Cube n, signFn majority (x + unitBit i) * chi (unitBit i) x) =
      -(∑ x : Cube n, signFn majority x * chi (unitBit i) x) := by
  calc
    _ = ∑ x : Cube n, -(signFn majority (x + unitBit i) * chi (unitBit i) (x + unitBit i)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [maj_chi_flip]
      ring
    _ = -(∑ x : Cube n, signFn majority (x + unitBit i) * chi (unitBit i) (x + unitBit i)) := by
      rw [Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      exact (majFlipEquiv i).sum_comp (fun x => signFn majority x * chi (unitBit i) x)

theorem maj_walsh_unit_eq_edge (i : Fin n) :
    walsh (signFn majority) (unitBit i) =
      (∑ x : Cube n, if majority x ≠ majority (x + unitBit i) then (1:ℝ) else 0) / (2:ℝ)^n := by
  have h := Finset.sum_congr
    (rfl : (univ : Finset (Cube n)) = univ) (fun x _ => maj_edge_pair x i)
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,maj_flipped_walsh_sum] at h
  unfold walsh
  congr 1
  linarith

theorem maj_sign_sq (f : Cube n → Bool) (x : Cube n) : (signFn f x)^2 = 1 := by
  cases hx : f x <;> norm_num [signFn,hx]

/-- The full first-level energy is bounded by the total Walsh energy. -/
theorem maj_first_level_energy (n : ℕ) :
    (∑ i : Fin n, (walsh (signFn majority) (unitBit i))^2) ≤ 1 := by
  classical
  calc
    _ = ∑ a ∈ (univ : Finset (Fin n)).image unitBit,
        (walsh (signFn majority) a)^2 := by
      rw [Finset.sum_image (fun a _ b _ h => maj_unit_injective h)]
    _ ≤ ∑ a : Cube n, (walsh (signFn majority) a)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = 1 := by
      rw [walsh_parseval]
      have h : (∑ x : Cube n, (signFn majority x)^2) = (2:ℝ)^n := by
        simp [maj_sign_sq,ZMod.card]
      rw [h]
      exact div_self (pow_ne_zero _ (by norm_num))

theorem majority_influence_le (n : ℕ) : influence (majority (n:=n)) ≤ Real.sqrt n := by
  have hsum : influence (majority (n:=n)) =
      ∑ i : Fin n, walsh (signFn majority) (unitBit i) := by
    rw [influence_flip_identity]
    apply Finset.sum_congr rfl
    intro i _
    exact (maj_walsh_unit_eq_edge i).symm
  have hcs : (∑ i : Fin n, walsh (signFn majority) (unitBit i))^2 ≤
      (n:ℝ)*(∑ i : Fin n, (walsh (signFn majority) (unitBit i))^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
      (fun _ => (1:ℝ)) (fun i => walsh (signFn majority) (unitBit i))
    simpa using h
  rw [hsum]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (n:ℝ)*(∑ i : Fin n, (walsh (signFn majority) (unitBit i))^2) := hcs
    _ ≤ (n:ℝ)*1 := mul_le_mul_of_nonneg_left (maj_first_level_energy n) (Nat.cast_nonneg n)
    _ = _ := mul_one _

/-- Complement every bit, not merely one coordinate. -/
def majComplement (x : Cube n) : Cube n := fun i => x i + 1

theorem maj_complement_twice (x : Cube n) : majComplement (majComplement x) = x := by
  funext i
  exact maj_bit_toggle_twice _ _

def majComplementEquiv (n : ℕ) : Cube n ≃ Cube n where
  toFun := majComplement
  invFun := majComplement
  left_inv := maj_complement_twice
  right_inv := maj_complement_twice

theorem maj_complement_weight (x : Cube n) : weight x + weight (majComplement x) = n := by
  have h : (univ.filter fun i : Fin n => majComplement x i ≠ 0) =
      univ.filter (fun i => ¬ x i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rcases maj_bit_cases (x i) with hx|hx
    · simp [majComplement,hx]
    · simp [majComplement,hx,show (1+1:ZMod 2)=0 by decide]
  unfold weight
  rw [h,Finset.card_filter_add_card_filter_not]
  simp

theorem maj_complement_odd (n : ℕ) (hn : Odd n) (x : Cube n) :
    majority (majComplement x) = !(majority x) := by
  have hw := maj_complement_weight x
  obtain ⟨k,hk⟩ := hn
  unfold majority
  by_cases h : n < 2 * weight x
  · have hh : ¬ n < 2 * weight (majComplement x) := by omega
    simp [h,hh]
  · have hh : n < 2 * weight (majComplement x) := by omega
    simp [h,hh]

theorem majority_balanced (n : ℕ) (hn : Odd n) (b : Bool) :
    2 * (univ.filter fun x : Cube n => majority x = b).card = 2^n := by
  let A := univ.filter fun x : Cube n => majority x = b
  let B := univ.filter fun x : Cube n => majority x = !b
  have heq : A.card = B.card := by
    apply Finset.card_equiv (majComplementEquiv n)
    intro x
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and]
    change majority x = b ↔ majority (majComplement x) = !b
    rw [maj_complement_odd n hn]
    cases b <;> cases hm : majority x <;> simp
  have hnot : (univ.filter fun x : Cube n => ¬ majority x = b) = B := by
    ext x
    cases b <;> cases hm : majority x <;> simp [B,hm]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Cube n))) (fun x => majority x = b)
  rw [hnot] at hsum
  change A.card + B.card = (univ : Finset (Cube n)).card at hsum
  have hc : (univ : Finset (Cube n)).card = 2^n := by
    simp [ZMod.card]
  change 2 * A.card = 2^n
  omega

theorem majority_walsh_zero (n : ℕ) (hn : Odd n) :
    walsh (signFn (majority (n:=n))) 0 = 0 := by
  have hs : (∑ x : Cube n, signFn majority (majComplement x)) =
      ∑ x : Cube n, signFn majority x :=
    (majComplementEquiv n).sum_comp (signFn majority)
  have hneg : (∑ x : Cube n, signFn majority (majComplement x)) =
      -(∑ x : Cube n, signFn majority x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold signFn
    rw [maj_complement_odd n hn]
    cases majority x <;> norm_num
  have hzero : (∑ x : Cube n, signFn majority x) = 0 := by linarith
  unfold walsh
  simp [chi,dot,hzero]

/-- Shannon's coding inequality with a possibly non-unit Kraft budget.
The proof applies log x ≤ x-1 only on strictly positive probability atoms. -/
theorem entropyCodingBoundSlack {α : Type*} [Fintype α]
    (p : α → ℝ) (l : α → ℕ) (U : ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hK : (∑ i ∈ Finset.univ.filter (fun i => 0 < p i), (2:ℝ)^(-(l i:ℤ))) ≤ 1+U) :
    (∑ i, p i * (Real.log (1/p i)/Real.log 2)) ≤
      (∑ i, p i*(l i:ℝ)) + U/Real.log 2 := by
  classical
  let q : α → ℝ := fun i => (2:ℝ)^(-(l i:ℤ))
  have hlog (i : α) : p i * Real.log (1 / p i) ≤
      (p i * (l i:ℝ)) * Real.log 2 + (if 0 < p i then q i else 0) - p i := by
    by_cases h : 0 < p i
    · have hq : 0 < q i := by unfold q; positivity
      have ht := Real.log_le_sub_one_of_pos (div_pos hq h)
      have hmul := mul_le_mul_of_nonneg_left ht (le_of_lt h)
      rw [Real.log_div (ne_of_gt hq) (ne_of_gt h)] at hmul
      change p i * (Real.log ((2:ℝ)^(-(l i:ℤ))) - Real.log (p i)) ≤ _ at hmul
      rw [Real.log_zpow] at hmul
      have he : p i * (q i / p i - 1) = q i - p i := by
        field_simp
      rw [he] at hmul
      rw [Real.log_div one_ne_zero (ne_of_gt h),Real.log_one,zero_sub,ite_eq_left h]
      push_cast at hmul
      nlinarith only [hmul]
    · have hz : p i=0 := le_antisymm (le_of_not_gt h) (hn i)
      simp [hz]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => hlog i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_filter, hp] at hsum
  have hs : (∑ i, p i * Real.log (1 / p i)) ≤
      (∑ i, p i*(l i:ℝ)) * Real.log 2 + U := by
    change (∑ i ∈ Finset.univ.filter (fun i => 0 < p i), q i) ≤ 1+U at hK
    linarith only [hsum,hK]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_iff₀ hpos).mpr
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
  exact hs

theorem entropyCodingBound {α : Type*} [Fintype α]
    (p : α → ℝ) (l : α → ℕ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hK : (∑ i ∈ Finset.univ.filter (fun i => 0 < p i), (2:ℝ)^(-(l i:ℤ))) ≤ 1) :
    (∑ i, p i * (Real.log (1/p i)/Real.log 2)) ≤
      (∑ i, p i*(l i:ℝ)) := by
  simpa using entropyCodingBoundSlack p l 0 hn hp (by simpa using hK)

theorem entropyCodingBoundTotal {α : Type*} [Fintype α]
    (p : α → ℝ) (l : α → ℕ) (U : ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hK : (∑ i, (2:ℝ)^(-(l i:ℤ))) ≤ 1+U) :
    (∑ i, p i * (Real.log (1/p i)/Real.log 2)) ≤
      (∑ i, p i*(l i:ℝ)) + U/Real.log 2 := by
  apply entropyCodingBoundSlack p l U hn hp
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by positivity)).trans hK

/-- One distinguished zero-cost atom may be added without a leading flag bit. -/
theorem entropyCodingBoundZero {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (l : α → ℕ) (a0 : α) (U : ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hl : l a0=0)
    (hK : (∑ i ∈ Finset.univ.erase a0, (2:ℝ)^(-(l i:ℤ))) ≤ U) :
    (∑ i, p i * (Real.log (1/p i)/Real.log 2)) ≤
      (∑ i, p i*(l i:ℝ)) + U/Real.log 2 := by
  apply entropyCodingBoundTotal p l U hn hp
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a0),hl]
  simp only [Nat.cast_zero, neg_zero, zpow_zero]
  linarith only [hK]

theorem minorityWalsh87 (f : Cube n → Bool) (b : Bool) :
    walsh (signFn f) 0 =
      (if b then 1 - 2 * ((Finset.univ.filter fun x => f x = b).card : ℝ)/(2:ℝ)^n
       else 2 * ((Finset.univ.filter fun x => f x = b).card : ℝ)/(2:ℝ)^n - 1) := by
  classical
  have hchi (x : Cube n) : chi 0 x = 1 := by
    simp [chi,dot]
  have hN : (∑ x : Cube n, (1:ℝ))=(2:ℝ)^n := by
    simp [Cube,ZMod.card]
  have hp : (2:ℝ)^n ≠ 0 := by positivity
  have hs : (∑ x : Cube n, if f x=b then (1:ℝ) else 0) =
      ((Finset.univ.filter fun x => f x=b).card : ℝ) := by rw [Finset.sum_boole]
  unfold walsh
  simp only [hchi,mul_one]
  cases b
  · have he (x : Cube n) : signFn f x =
        2*(if f x=false then (1:ℝ) else 0)-1 := by
      cases hx : f x <;> norm_num [signFn,hx]
    simp_rw [he]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,hN]
    simp
    field_simp
  · have he (x : Cube n) : signFn f x =
        1-2*(if f x=true then (1:ℝ) else 0) := by
      cases hx : f x <;> norm_num [signFn,hx]
    simp_rw [he]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,hN]
    simp
    field_simp

theorem minority_bound_twice87 (f : Cube n → Bool) (b : Bool)
    (h : 2 * (Finset.univ.filter fun x => f x=b).card ≤ 2^n) :
    2 * (((Finset.univ.filter fun x => f x=b).card : ℝ)/(2:ℝ)^n) ≤
      1 - (walsh (signFn f) 0)^2 := by
  let q : ℝ := ((Finset.univ.filter fun x => f x=b).card : ℝ)/(2:ℝ)^n
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1/2 := by
    have hc : (2:ℝ) * ((Finset.univ.filter fun x => f x=b).card : ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast h
    unfold q
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hc]
  have hw : (walsh (signFn f) 0)^2=(1-2*q)^2 := by
    rw [minorityWalsh87 f b]
    cases b <;> simp [q] <;> ring
  change 2*q ≤ _
  rw [hw]
  nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq')]

theorem minority_bound87 (f : Cube n → Bool) (b : Bool)
    (h : 2 * (Finset.univ.filter fun x => f x=b).card ≤ 2^n) :
    (((Finset.univ.filter fun x => f x=b).card : ℝ)/(2:ℝ)^n) ≤
      1 - (walsh (signFn f) 0)^2 := by
  have ht := minority_bound_twice87 f b h
  have hn : 0 ≤ (((Finset.univ.filter fun x => f x=b).card : ℝ)/(2:ℝ)^n) := by positivity
  linarith only [ht,hn]

/-- The zero-cost atom refinement only charges codewords on the positive
probability support. Zero-probability atoms need not consume Kraft budget. -/
theorem entropyCodingBoundZeroSupport {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (l : α → ℕ) (a0 : α) (U : ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hl : l a0=0)
    (hK : (∑ i ∈ (Finset.univ.filter (fun i => 0 < p i)).erase a0,
      (2:ℝ)^(-(l i:ℤ))) ≤ U) :
    (∑ i, p i * (Real.log (1/p i)/Real.log 2)) ≤
      (∑ i, p i*(l i:ℝ)) + U/Real.log 2 := by
  apply entropyCodingBoundSlack p l U hn hp
  by_cases ha : a0 ∈ Finset.univ.filter (fun i => 0 < p i)
  · rw [← Finset.sum_erase_add _ _ ha,hl]
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    linarith only [hK]
  · rw [Finset.erase_eq_of_notMem ha] at hK
    exact hK.trans (by linarith)


open scoped Classical

def mass (f : Cube n → Bool) (a : Cube n) := (walsh (signFn f) a)^2
def live (f : Cube n → Bool) := univ.filter fun a => a ≠ 0 ∧ 0 < mass f a
def entropy (f : Cube n → Bool) :=
  ∑ a, mass f a * (Real.log (1 / mass f a) / Real.log 2)

def FEI : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Cube n → Bool),
    entropy f ≤ C * influence f

def logS (f : Cube n → Bool) := Real.log (sparsity f : ℝ) / Real.log 2

/-- The monochromatic affine subspace formulation, not an assertion of equal
numerical protocol and tree depths. -/
def XorLogRank : Prop := ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ (n : ℕ) (f : Cube n → Bool),
    2 ≤ sparsity f → ∃ (U : Submodule (ZMod 2) (Cube n)) (x : Cube n),
      (∀ y ∈ U, f (x+y) = f x) ∧ (codim U : ℝ) ≤ C * (logS f)^c

/-- One frequency, one coset; only the live frequencies consume capacity.
The cell constraints do not ask for any cover of the input space. -/
structure Routing (f : Cube n → Bool) where
  side : Bool
  small : 2 * (univ.filter fun x => f x = side).card ≤ 2^n
  center : Cube n → Cube n
  dir : Cube n → Submodule (ZMod 2) (Cube n)
  mono : ∀ a ∈ live f, ∀ y ∈ dir a, f (center a + y) = side
  annihilate : ∀ a ∈ live f, ∀ y ∈ dir a, dot a y = 0
  capacity : ∀ x, (∑ a ∈ live f, if x - center a ∈ dir a
    then ((2:ℝ)^codim (dir a))⁻¹ else 0) ≤ 1

variable {f : Cube n → Bool}

def tariff (c : ℕ) (s d : ℝ) := d * Real.exp (d / (1+s)^c)
def moment (R : Routing f) (c : ℕ) :=
  ∑ a ∈ live f, mass f a * tariff c (logS f) (codim (R.dir a))
def frameInfluence (f : Cube n → Bool) (B : Module.Basis (Fin n) (ZMod 2) (Cube n)) :=
  ∑ a, (frameCost B a : ℝ) * mass f a

/-- The sole candidate. All frames price the same routing. -/
def SpectralFlatRouting : Prop := ∃ (C : ℝ) (c : ℕ), 0 < C ∧
  ∀ (n : ℕ) (f : Cube n → Bool), ∃ R : Routing f, ∀ B,
    moment R c ≤ C * frameInfluence f B

theorem mass_nonneg (f : Cube n → Bool) (a : Cube n) : 0 ≤ mass f a := sq_nonneg _
theorem mass_sum (f : Cube n → Bool) : ∑ a, mass f a = 1 := signFn_parseval f

theorem frame_standard (f : Cube n → Bool) :
    frameInfluence f (Pi.basisFun (ZMod 2) (Fin n)) = influence f := by
  simp [frameInfluence, frameCost_standard, mass, influence]

theorem logS_nonneg (f : Cube n → Bool) : 0 ≤ logS f :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast sparsity_positive f : (1:ℝ) ≤ sparsity f))
    (Real.log_nonneg (by norm_num))

theorem tariff_ge (c : ℕ) (f : Cube n → Bool) (d : ℕ) :
    (d : ℝ) ≤ tariff c (logS f) d := by
  have := logS_nonneg f
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))

theorem moment_ge (R : Routing f) (c : ℕ) :
    (∑ a ∈ live f, mass f a * (codim (R.dir a) : ℝ)) ≤ moment R c :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (tariff_ge c f _) (mass_nonneg f a)

/-- Averaging the pointwise packing gives a Kraft sum with *minority*
slack, not an additive bit. This distinction matters for sparse flips. -/
theorem routing_kraft (R : Routing f) :
    (∑ a ∈ live f, (2:ℝ)^(-((2*codim (R.dir a) : ℕ) : ℤ))) ≤
    ((univ.filter fun x => f x = R.side).card : ℝ) / 2^n := by
  let load := fun (a x : Cube n) => if x - R.center a ∈ R.dir a
    then ((2:ℝ)^codim (R.dir a))⁻¹ else 0
  have localBound (x : Cube n) :
      (∑ a ∈ live f, load a x) ≤ if f x = R.side then 1 else 0 := by
    split
    · exact R.capacity x
    · rename_i hx
      apply le_of_eq
      apply sum_eq_zero
      intro a ha
      apply ite_eq_right
      intro h
      exact hx (by simpa using R.mono a ha _ h)
  have hh := sum_le_sum (s := univ) (fun x _ => localBound x)
  rw [sum_comm] at hh
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hh
  apply le_trans _ (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^n))
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  dsimp [load]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_div_right_comm, card_coset87,
      zpow_neg, mul_comm (2 : ℤ), zpow_mul, zpow_natCast, zpow_ofNat, sq, mul_inv]

theorem live_sum (f : Cube n → Bool) (g : Cube n → ℝ) :
    (∑ a ∈ live f, mass f a * g a) + mass f 0 * g 0 = ∑ a, mass f a * g a := by
  rw [← sum_erase_add _ _ (mem_univ (0 : Cube n))]
  congr 1
  apply sum_subset
  · exact fun a ha => mem_erase.mpr ⟨(mem_filter.mp ha).2.1, mem_univ _⟩
  intro a ha hna
  have hx := (mem_erase.mp ha).1
  have hz : mass f a = 0 := le_antisymm
    (not_lt.mp fun h => hna (mem_filter.mpr ⟨mem_univ _, hx, h⟩)) (mass_nonneg f a)
  rw [hz, zero_mul]

theorem live_mass (f : Cube n → Bool) :
    ∑ a ∈ live f, mass f a = 1 - mass f 0 := by
  simpa [eq_sub_iff_add_eq, mass_sum] using live_sum f (fun _ => 1)

theorem live_frame (f : Cube n → Bool) (B : Module.Basis (Fin n) (ZMod 2) (Cube n)) :
    ∑ a ∈ live f, mass f a * (frameCost B a : ℝ) = frameInfluence f B := by
  have hz : frameCost B 0 = 0 := by simp [frameCost, weight]
  simpa [hz, frameInfluence, mul_comm] using live_sum f (fun a => (frameCost B a : ℝ))

theorem variance_le_influence (f : Cube n → Bool) : 1 - mass f 0 ≤ influence f := by
  rw [← live_mass, ← frame_standard, ← live_frame]
  refine sum_le_sum fun a ha => le_mul_of_one_le_right (mass_nonneg _ _) ?_
  rw [frameCost_standard]
  have hn := (mem_filter.mp ha).2.1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact_mod_cast (show 1 ≤ weight a from card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)

theorem entropy_le_moment (R : Routing f) (c : ℕ) :
    entropy f ≤ 2 * moment R c + influence f / Real.log 2 := by
  let l (a : Cube n) := if a = 0 then 0 else 2 * codim (R.dir a)
  have kraft : (∑ a ∈ univ.filter (fun a => 0 < mass f a), (2:ℝ)^(-(l a : ℤ))) ≤
      1 + influence f := by
    have sub : univ.filter (fun a => 0 < mass f a) ⊆ insert 0 (live f) := by
      intro a h
      by_cases e : a = 0
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, e, (mem_filter.mp h).2⟩))
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) ?_
    rw [sum_insert (by simp [live]), show l 0 = 0 by simp [l]]
    simp only [Nat.cast_zero, neg_zero, zpow_zero]
    apply add_le_add le_rfl
    have h := (routing_kraft R).trans ((minority_bound87 f R.side R.small).trans
      (variance_le_influence f))
    refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_)) h
    rw [show l a = 2 * codim (R.dir a) by simp [l,(mem_filter.mp ha).2.1]]
  refine (entropyCodingBoundSlack _ l _ (mass_nonneg f) (mass_sum f) kraft).trans ?_
  apply add_le_add _ le_rfl
  rw [← live_sum f (fun a => (l a : ℝ)), show l 0 = 0 by simp [l], Nat.cast_zero,
      mul_zero, add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_ge R c) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro a ha
  simp [l, (mem_filter.mp ha).2.1]
  ring

theorem routing_implies_FEI (h : SpectralFlatRouting) : FEI := by
  obtain ⟨C,c,hC,h⟩ := h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*C + 1/Real.log 2, by positivity, fun n f => ?_⟩
  obtain ⟨R,hr⟩ := h n f
  have hB := hr (Pi.basisFun (ZMod 2) (Fin n))
  rw [frame_standard] at hB
  apply (entropy_le_moment R c).trans
  rw [add_mul, mul_assoc, div_mul_eq_mul_div, one_mul]
  gcongr

theorem live_nonempty (hs : 2 ≤ sparsity f) : (live f).Nonempty := by
  by_contra h
  have hsub : univ.filter (fun a => walsh (signFn f) a ≠ 0) ⊆ ({0} : Finset (Cube n)) := by
    intro a ha
    rw [mem_singleton]
    by_contra ha0
    exact h ⟨a, mem_filter.mpr ⟨mem_univ _, ha0, sq_pos_of_ne_zero (mem_filter.mp ha).2⟩⟩
  have hh : sparsity f ≤ 1 := (card_le_card hsub).trans (by simp)
  omega

/-- Averaging in a frame adapted to the support eliminates ambient dimension,
including arbitrary padding and dense changes of parity coordinates. -/
theorem routing_cheap_cell {C : ℝ} {c : ℕ} (hC : 0 < C) (R : Routing f)
    (hr : ∀ B, moment R c ≤ C * frameInfluence f B) (hs : 2 ≤ sparsity f) :
    ∃ a ∈ live f, tariff c (logS f) (codim (R.dir a)) ≤ C * sparsity f := by
  obtain ⟨B,hB⟩ := frameCost_small_support (univ.filter fun a => walsh (signFn f) a ≠ 0)
  by_contra! hh
  have hlt : C * frameInfluence f B < moment R c := by
    rw [← live_frame, mul_sum]
    apply sum_lt_sum_of_nonempty (live_nonempty hs)
    intro a ha
    obtain ⟨_,_,hp⟩ := mem_filter.mp ha
    have hne : walsh (signFn f) a ≠ 0 := by
      intro hz
      simp [mass,hz] at hp
    have hb : (frameCost B a : ℝ) ≤ sparsity f := by
      exact_mod_cast (show frameCost B a ≤ sparsity f from hB a (mem_filter.mpr ⟨mem_univ _,hne⟩))
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left
      ((mul_le_mul_of_nonneg_left hb hC.le).trans_lt (hh a ha)) hp
  exact (hr B).not_gt hlt

theorem routing_implies_xorLogRank (h : SpectralFlatRouting) : XorLogRank := by
  obtain ⟨C,c,hC,h⟩ := h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C + Real.log 2)*2^c, c+1, by positivity, fun n f hs => ?_⟩
  obtain ⟨R,hr⟩ := h n f
  obtain ⟨a,ha,ht⟩ := routing_cheap_cell hC R hr hs
  refine ⟨R.dir a, R.center a, fun y hy => (R.mono a ha y hy).trans
    (by simpa using (R.mono a ha 0 (R.dir a).zero_mem).symm), ?_⟩
  have hs' : (2:ℝ) ≤ sparsity f := by exact_mod_cast hs
  have hl : 1 ≤ logS f := by
    unfold logS
    exact (one_le_div h2).mpr (Real.log_le_log (by norm_num) hs')
  have hL : 0 < logS f := by linarith
  by_cases hd : codim (R.dir a) = 0
  · rw [hd, Nat.cast_zero]; positivity
  have hd' : (1:ℝ) ≤ codim (R.dir a) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hb : Real.exp ((codim (R.dir a) : ℝ) / (1+logS f)^c) ≤ C * sparsity f :=
    (le_mul_of_one_le_left (Real.exp_pos _).le hd').trans ht
  have hn : (0:ℝ) < sparsity f := by linarith
  have hx := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp, Real.log_mul hC.ne' hn.ne'] at hx
  have hlog : Real.log (sparsity f : ℝ) = Real.log 2 * logS f := by
    unfold logS; field_simp
  rw [hlog] at hx
  have hu : Real.log C + Real.log 2 * logS f ≤ (C + Real.log 2)*logS f := by
    nlinarith [Real.log_le_sub_one_of_pos hC]
  calc
    _ ≤ ((C + Real.log 2)*logS f) * (1 + logS f)^c :=
      (div_le_iff₀ (by positivity)).mp (hx.trans hu)
    _ ≤ ((C + Real.log 2)*logS f) * (2 * logS f)^c := by gcongr; linarith
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- Even discarding packing, annihilation and the exponential surcharge
does not help: any monochromatic assignment pays half the dimension. -/
theorem majority_first_moment (hn : Odd n)
    (U : Cube n → Submodule (ZMod 2) (Cube n)) (x : Cube n → Cube n)
    (b : Cube n → Bool)
    (hm : ∀ a ∈ live (majority (n:=n)), ∀ y ∈ U a, majority (x a + y) = b a) :
    (n : ℝ)/2 ≤ ∑ a ∈ live (majority (n:=n)), mass majority a * (codim (U a) : ℝ) := by
  have htotal : ∑ a ∈ live (majority (n:=n)), mass majority a = 1 := by
    rw [live_mass]
    simp [mass, majority_walsh_zero n hn]
  calc
    _ = (∑ a ∈ live (majority (n:=n)), mass majority a) * ((n:ℝ)/2) := by rw [htotal,one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _)
      have hh : (n:ℝ) ≤ 2 * codim (U a) := by exact_mod_cast majority_flat _ _ _ (hm a ha)
      linarith

theorem majority_moment_barrier (hn : Odd n) (R : Routing (majority (n:=n))) (c : ℕ) :
    (n:ℝ)/2 ≤ moment R c :=
  (majority_first_moment hn R.dir R.center (fun _ => R.side) R.mono).trans (moment_ge R c)

theorem spectralFlatRouting_refuted : ¬ SpectralFlatRouting := by
  rintro ⟨C,c,hC,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (4*C^2)
  let m := 2*k+1
  have hm : Odd m := ⟨k,rfl⟩
  obtain ⟨R,hr⟩ := h m majority
  have hb := hr (Pi.basisFun (ZMod 2) (Fin m))
  rw [frame_standard] at hb
  have he := (majority_moment_barrier hm R c).trans
    (hb.trans (mul_le_mul_of_nonneg_left (majority_influence_le m) hC.le))
  have hlarge : 4*C^2 < (m:ℝ) := by unfold m; push_cast; linarith
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith [sq_nonneg C])
  have hsq := Real.sq_sqrt (Nat.cast_nonneg m)
  have hgt : 2*C < Real.sqrt m := by nlinarith
  nlinarith

/-- Feasibility never fails, even on dimension zero. Reusing a singleton
charges at most 2^n slots of weight 2^(-n). Only the price can fail. -/
theorem routing_exists (f : Cube n → Bool) : Nonempty (Routing f) := by
  have hp : (univ.filter fun x => f x = true).card +
      (univ.filter fun x => f x = false).card = 2^n := by
    simpa [cube_card] using
      (card_filter_add_card_filter_not (s := univ) (fun x => f x = true))
  obtain ⟨b,hb⟩ : ∃ b : Bool, 2 * (univ.filter fun x => f x = b).card ≤ 2^n := by
    by_cases h : 2 * (univ.filter fun x => f x = true).card ≤ 2^n
    · exact ⟨true,h⟩
    · exact ⟨false,by omega⟩
  have ht : ∃ x : Cube n, ∀ a ∈ live f, f x = b := by
    by_cases h : ∃ x, f x = b
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ _ => hx⟩
    · push Not at h
      refine ⟨0, fun a ha => ?_⟩
      obtain ⟨_,hne,hpos⟩ := mem_filter.mp ha
      have hc : signFn f = fun x => signFn f 0 * chi 0 x := by
        funext x
        have hfx : f x = f 0 := by
          have h₁ := h x
          have h₂ := h 0
          cases b <;> grind
        simp [signFn, hfx, chi, dot]
      unfold mass at hpos
      rw [hc, walsh_character] at hpos
      simp [Ne.symm hne] at hpos
  obtain ⟨x,hx⟩ := ht
  refine ⟨⟨b,hb, fun _ => x, fun _ => ⊥, ?_, ?_, ?_⟩⟩
  · intro a ha y hy
    simpa [show y = 0 from hy] using hx a ha
  · intro a _ y hy
    simp [dot, show y = 0 from hy]
  · intro y
    calc
      _ ≤ ∑ _a ∈ live f, ((2:ℝ)^n)⁻¹ := by
        apply sum_le_sum
        intro a _
        simp only [codim, finrank_bot, Nat.sub_zero]
        split <;> first | exact le_rfl | positivity
      _ ≤ 1 := by
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (card_le_univ (live f)).trans (cube_card n).le

/-- A uniform obstruction already for the first moment. No conditions on
the overlap or on the output labels chosen by different frequencies. -/
theorem majority_linear_price_impossible (n : ℕ) (hn : Odd n) (C : ℝ) (hC : 0 ≤ C)
    (hs : 4*C^2 < (n:ℝ)) (U : Cube n → Submodule (ZMod 2) (Cube n))
    (x : Cube n → Cube n) (b : Cube n → Bool)
    (hm : ∀ a ∈ live (majority (n:=n)), ∀ y ∈ U a, majority (x a + y) = b a) :
    C * influence (majority (n:=n)) <
      ∑ a ∈ live (majority (n:=n)), mass majority a * (codim (U a) : ℝ) := by
  apply lt_of_lt_of_le _ (majority_first_moment hn U x b hm)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (majority_influence_le n) hC)
  have hp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith [sq_nonneg C])
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  have hgt : 2*C < Real.sqrt n := by nlinarith
  nlinarith

/-- Comparator obstruction. No disjointness, sparsity or height assumption:
an exact nonnegative expansion of either fibre of odd majority must pay
at least (n+1)/4 in mass-weighted affine codimension. -/
theorem majority_conical_lower {ι : Type*} [Fintype ι] (hn : Odd n)
    (b : Bool) (x : ι → Cube n) (U : ι → Submodule (ZMod 2) (Cube n))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (he : ∀ y, (∑ j, if y - x j ∈ U j then w j else 0) =
      if majority y = b then (1 : ℝ) else 0) :
    ((n : ℝ)+1)/4 ≤ ∑ j, w j * ((2:ℝ)^codim (U j))⁻¹ * (codim (U j) : ℝ) := by
  have mono (j : ι) (hj : 0 < w j) (z : Cube n) (hz : z ∈ U j) :
      majority (x j + z) = b := by
    by_contra hh
    have h := he (x j + z)
    rw [ite_eq_right hh] at h
    have hs := single_le_sum (s := univ)
      (f := fun i => if x j + z - x i ∈ U i then w i else 0)
      (fun i _ => ite_nonneg (hw i) le_rfl) (mem_univ j)
    rw [h, ite_eq_left (by simpa using hz : x j + z - x j ∈ U j)] at hs
    exact hj.not_ge hs
  have ht : (∑ j, w j * ((2:ℝ)^codim (U j))⁻¹) = 1/2 := by
    have h := sum_congr (s₁ := univ) rfl (fun y _ => he y)
    rw [sum_comm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
    calc
      _ = (∑ j, ∑ y, if y - x j ∈ U j then w j else 0) / 2^n := by
        rw [sum_div]
        apply sum_congr rfl
        intro j _
        rw [← card_coset87 (U j) (x j), ← sum_filter, sum_const, nsmul_eq_mul]
        ring
      _ = 1/2 := by
        rw [h, div_eq_div_iff (by positivity) (by norm_num), mul_comm, one_mul]
        exact_mod_cast majority_balanced n hn b
  calc
    _ = (∑ j, w j * ((2:ℝ)^codim (U j))⁻¹) * (((n:ℝ)+1)/2) := by rw [ht]; ring
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rcases (hw j).eq_or_lt with h|h
      · simp [← h]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := majority_flat (U j) (x j) b (mono j h)
      obtain ⟨r,hr⟩ := hn
      have hstep : n + 1 ≤ 2 * codim (U j) := by omega
      have : (n:ℝ)+1 ≤ 2 * codim (U j) := by exact_mod_cast hstep
      linarith

/-- Exact geometric threshold: fixing the first m+1 coordinates to zero
cuts out a maximal monochromatic flat in dimension 2m+1. -/
theorem majority_flat_sharp (m : ℕ) :
    ∃ U : Submodule (ZMod 2) (Cube (2*m+1)), codim U = m+1 ∧
      ∀ y ∈ U, majority y = false := by
  let ι : Fin (m+1) ↪ Fin (2*m+1) := Fin.castLEEmb (by omega)
  let P : Cube (2*m+1) →ₗ[ZMod 2] Cube (m+1) :=
    { toFun := fun y i => y (ι i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have mono (y : Cube (2*m+1)) (hy : y ∈ LinearMap.ker P) : majority y = false := by
    have hsub : univ.map ι ⊆ univ.filter (fun i => y i = 0) := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,congrFun (LinearMap.mem_ker.mp hy) j⟩
    have hh := card_le_card hsub
    rw [card_map, card_univ, Fintype.card_fin] at hh
    have := cube_weight_zero_count y
    simp only [majority, decide_eq_false_iff_not]
    omega
  refine ⟨LinearMap.ker P, ?_, mono⟩
  have hl := majority_flat (LinearMap.ker P) 0 false (fun y hy => by simpa using mono y hy)
  have hr := P.finrank_range_add_finrank_ker
  have hu := (LinearMap.range P).finrank_le
  have hd (r : ℕ) : Module.finrank (ZMod 2) (Cube r) = r := by simp [Cube]
  rw [hd] at hr hu
  unfold codim at *
  omega

theorem conical_price_obstruction (C : ℝ) (hC : 0 ≤ C) :
    ∃ n : ℕ, Odd n ∧ ∀ (r : ℕ) (b : Bool) (x : Fin r → Cube n)
      (U : Fin r → Submodule (ZMod 2) (Cube n)) (w : Fin r → ℝ),
      (∀ j, 0 ≤ w j) →
      (∀ y, (∑ j, if y - x j ∈ U j then w j else 0) =
        if majority y = b then (1 : ℝ) else 0) →
      C * influence (majority (n:=n)) <
        ∑ j, w j * ((2:ℝ)^codim (U j))⁻¹ * (codim (U j) : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16*C^2)
  let m := 2*k+1
  have hm : Odd m := ⟨k,rfl⟩
  refine ⟨m,hm,fun r b x U w hw he => ?_⟩
  apply lt_of_lt_of_le _ (majority_conical_lower hm b x U w hw he)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (majority_influence_le m) hC)
  have hlarge : 16*C^2 < (m:ℝ) := by unfold m; push_cast; linarith
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith [sq_nonneg C])
  have hsq := Real.sq_sqrt (Nat.cast_nonneg m)
  have hgt : 4*C < Real.sqrt m := by nlinarith
  nlinarith

end NextRiemannChallenge.CampaignXXIX
end
