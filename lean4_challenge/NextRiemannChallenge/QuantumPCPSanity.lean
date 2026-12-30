module

public import NextRiemannChallenge.QuantumPCP
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Data.List.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.QuantumPCP
open scoped BigOperators

theorem localSplit_inl {n k : ℕ} (a : LocalTerm n k) (j : Fin k) :
    localSplit a (Sum.inl j) = a.support j := by
  classical
  rfl

theorem localSplit_inr {n k : ℕ} (a : LocalTerm n k) (i : Outside a) :
    localSplit a (Sum.inr i) = i.val := by
  classical
  rfl

theorem stateEquiv_apply {n k : ℕ} (a : LocalTerm n k) (x : QState n) :
    stateEquiv a x = ((fun i : Outside a => x i.val), (fun j => x (a.support j))) := by
  classical
  rfl

theorem join_local {n k : ℕ} (a : LocalTerm n k) (z : Outside a → Fin 2)
    (u : QState k) (j : Fin k) : join a z u (a.support j) = u j := by
  have h := (stateEquiv a).apply_symm_apply (z,u)
  change stateEquiv a (join a z u) = (z,u) at h
  rw [stateEquiv_apply] at h
  exact congrFun (congrArg Prod.snd h) j

theorem join_outside {n k : ℕ} (a : LocalTerm n k) (z : Outside a → Fin 2)
    (u : QState k) (i : Outside a) : join a z u i.val = z i := by
  have h := (stateEquiv a).apply_symm_apply (z,u)
  change stateEquiv a (join a z u) = (z,u) at h
  rw [stateEquiv_apply] at h
  exact congrFun (congrArg Prod.fst h) i

theorem normSq_fibers {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℝ) :
    (∑ z : Outside a → Fin 2, normSq (fun u => ψ (join a z u))) = normSq ψ := by
  classical
  unfold normSq
  calc
    _ = ∑ p : (Outside a → Fin 2) × QState k, ψ (join a p.1 p.2) ^ 2 :=
      (Fintype.sum_prod_type _).symm
    _ = _ := Fintype.sum_equiv (stateEquiv a).symm _ _ (fun _ => rfl)

theorem termEnergy_bounds {n k : ℕ} (a : LocalTerm n k) (ha : a.Valid)
    (ψ : QState n → ℝ) : 0 ≤ termEnergy a ψ ∧ termEnergy a ψ ≤ normSq ψ := by
  classical
  constructor
  · unfold termEnergy
    exact Finset.sum_nonneg (fun z _ => (ha.2 (fun u => ψ (join a z u))).1)
  · calc
      termEnergy a ψ ≤ ∑ z : Outside a → Fin 2, normSq (fun u => ψ (join a z u)) := by
        unfold termEnergy
        exact Finset.sum_le_sum (fun z _ => (ha.2 (fun u => ψ (join a z u))).2)
      _ = normSq ψ := normSq_fibers a ψ

theorem hamSum_bounds {n k : ℕ} (as : List (LocalTerm n k))
    (ha : ∀ a ∈ as, a.Valid) (ψ : QState n → ℝ) :
    0 ≤ (as.map (fun a => termEnergy a ψ)).sum ∧
      (as.map (fun a => termEnergy a ψ)).sum ≤ as.length * normSq ψ := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨h0,h1⟩ := termEnergy_bounds a (ha a (by simp)) ψ
    obtain ⟨ht0,ht1⟩ := ih (fun a' h' => ha a' (by simp [h']))
    constructor
    · exact add_nonneg h0 ht0
    · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [h1, ht1]

theorem hamEnergy_bounds {n k : ℕ} (as : List (LocalTerm n k)) (hne : as ≠ [])
    (ha : ∀ a ∈ as, a.Valid) (ψ : QState n → ℝ) :
    0 ≤ hamEnergy as ψ ∧ hamEnergy as ψ ≤ normSq ψ := by
  obtain ⟨h0,h1⟩ := hamSum_bounds as ha ψ
  have hp : (0 : ℝ) < as.length := by exact_mod_cast List.length_pos_iff.mpr hne
  unfold hamEnergy
  exact ⟨div_nonneg h0 hp.le, (div_le_iff₀ hp).mpr (by simpa [mul_comm] using h1)⟩

noncomputable def complexNormSq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (ψ i)

noncomputable def complexLocalEnergy {n k : ℕ} (a : LocalTerm n k) (ψ : QState k → ℂ) : ℝ :=
  ∑ u, ∑ v, (star (ψ u) * (((a.entry u v : ℚ) : ℝ) : ℂ) * ψ v).re

noncomputable def complexTermEnergy {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℂ) : ℝ := by
  classical
  exact ∑ z : Outside a → Fin 2, complexLocalEnergy a (fun u => ψ (join a z u))

noncomputable def complexHamEnergy {n k : ℕ} (as : List (LocalTerm n k)) (ψ : QState n → ℂ) : ℝ :=
  (as.map (fun a => complexTermEnergy a ψ)).sum / as.length

theorem complexNormSq_eq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    complexNormSq ψ = normSq (fun i => (ψ i).re) + normSq (fun i => (ψ i).im) := by
  unfold complexNormSq normSq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.normSq_apply, pow_two]

theorem complexLocalEnergy_eq {n k : ℕ} (a : LocalTerm n k) (ψ : QState k → ℂ) :
    complexLocalEnergy a ψ = localEnergy a (fun i => (ψ i).re) +
      localEnergy a (fun i => (ψ i).im) := by
  unfold complexLocalEnergy localEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp [Complex.mul_re, Complex.mul_im]

theorem complexTermEnergy_eq {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℂ) :
    complexTermEnergy a ψ = termEnergy a (fun i => (ψ i).re) +
      termEnergy a (fun i => (ψ i).im) := by
  classical
  unfold complexTermEnergy termEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  exact complexLocalEnergy_eq a _

theorem complexHamEnergy_eq {n k : ℕ} (as : List (LocalTerm n k)) (ψ : QState n → ℂ) :
    complexHamEnergy as ψ = hamEnergy as (fun i => (ψ i).re) +
      hamEnergy as (fun i => (ψ i).im) := by
  unfold complexHamEnergy hamEnergy
  rw [← add_div]
  congr 1
  simp_rw [complexTermEnergy_eq]
  exact List.sum_map_add

theorem complexHamEnergy_bounds {n k : ℕ} (as : List (LocalTerm n k)) (hne : as ≠ [])
    (ha : ∀ a ∈ as, a.Valid) (ψ : QState n → ℂ) :
    0 ≤ complexHamEnergy as ψ ∧ complexHamEnergy as ψ ≤ complexNormSq ψ := by
  rw [complexHamEnergy_eq, complexNormSq_eq]
  obtain ⟨hr0,hr1⟩ := hamEnergy_bounds as hne ha (fun i => (ψ i).re)
  obtain ⟨hi0,hi1⟩ := hamEnergy_bounds as hne ha (fun i => (ψ i).im)
  exact ⟨add_nonneg hr0 hi0, add_le_add hr1 hi1⟩

/-- The actual complex quadratic expectation, not merely an imposed real value. -/
noncomputable def complexLocalExpectation {n k : ℕ} (a : LocalTerm n k)
    (ψ : QState k → ℂ) : ℂ :=
  ∑ u, ∑ v, star (ψ u) * (((a.entry u v : ℚ) : ℝ) : ℂ) * ψ v

noncomputable def complexTermExpectation {n k : ℕ} (a : LocalTerm n k)
    (ψ : QState n → ℂ) : ℂ := by
  classical
  exact ∑ z : Outside a → Fin 2, complexLocalExpectation a (fun u => ψ (join a z u))

noncomputable def complexHamExpectation {n k : ℕ} (as : List (LocalTerm n k))
    (ψ : QState n → ℂ) : ℂ :=
  (as.map (fun a => complexTermExpectation a ψ)).sum / as.length

theorem complexLocalExpectation_im {n k : ℕ} (a : LocalTerm n k)
    (ha : ∀ u v, a.entry u v = a.entry v u) (ψ : QState k → ℂ) :
    (complexLocalExpectation a ψ).im = 0 := by
  classical
  let f := fun u v : QState k => (star (ψ u) * (((a.entry u v : ℚ) : ℝ) : ℂ) * ψ v).im
  have hanti (u v : QState k) : f v u = -f u v := by
    dsimp [f]
    rw [ha v u]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hs : (∑ u, ∑ v, f u v) = -(∑ u, ∑ v, f u v) := by
    calc
      _ = ∑ u, ∑ v, f v u := Finset.sum_comm
      _ = ∑ u, ∑ v, -f u v := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        exact hanti u v
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hz : (∑ u, ∑ v, f u v) = 0 := by linarith only [hs]
  simpa only [complexLocalExpectation, Complex.im_sum, f] using hz

theorem complexLocalExpectation_eq {n k : ℕ} (a : LocalTerm n k)
    (ha : ∀ u v, a.entry u v = a.entry v u) (ψ : QState k → ℂ) :
    complexLocalExpectation a ψ = (complexLocalEnergy a ψ : ℂ) := by
  apply Complex.ext
  · simp only [complexLocalExpectation, complexLocalEnergy, Complex.re_sum, Complex.ofReal_re]
  · simpa using complexLocalExpectation_im a ha ψ

theorem complexTermExpectation_eq {n k : ℕ} (a : LocalTerm n k)
    (ha : ∀ u v, a.entry u v = a.entry v u) (ψ : QState n → ℂ) :
    complexTermExpectation a ψ = (complexTermEnergy a ψ : ℂ) := by
  classical
  unfold complexTermExpectation complexTermEnergy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact complexLocalExpectation_eq a ha _

theorem complexHamExpectation_eq {n k : ℕ} (as : List (LocalTerm n k))
    (ha : ∀ a ∈ as, a.Valid) (ψ : QState n → ℂ) :
    complexHamExpectation as ψ = (complexHamEnergy as ψ : ℂ) := by
  have hs : (as.map (fun a => complexTermExpectation a ψ)).sum =
      ((as.map (fun a => complexTermEnergy a ψ)).sum : ℝ) := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, Complex.ofReal_add]
      rw [complexTermExpectation_eq a (ha a (by simp)).1, ih (fun a' h' => ha a' (by simp [h']))]
  unfold complexHamExpectation complexHamEnergy
  rw [hs]
  push_cast
  rfl

theorem complexHamExpectation_im {n k : ℕ} (as : List (LocalTerm n k))
    (ha : ∀ a ∈ as, a.Valid) (ψ : QState n → ℂ) :
    (complexHamExpectation as ψ).im = 0 := by
  rw [complexHamExpectation_eq as ha ψ]
  exact Complex.ofReal_im _

theorem normSq_nonneg {ι : Type*} [Fintype ι] (ψ : ι → ℝ) : 0 ≤ normSq ψ := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem normSq_eq_zero {ι : Type*} [Fintype ι] (ψ : ι → ℝ)
    (h : normSq ψ = 0) : ψ = fun _ => 0 := by
  classical
  funext i
  have hle : ψ i ^ 2 ≤ normSq ψ :=
    Finset.single_le_sum (fun j _ => sq_nonneg (ψ j)) (Finset.mem_univ i)
  rw [h] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

theorem hamEnergy_zero {n k : ℕ} (as : List (LocalTerm n k)) :
    hamEnergy as (fun _ => 0) = 0 := by
  classical
  simp [hamEnergy, termEnergy, localEnergy]

theorem normSq_scale {ι : Type*} [Fintype ι] (ψ : ι → ℝ) (c : ℝ) :
    normSq (fun i => c * ψ i) = c ^ 2 * normSq ψ := by
  unfold normSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem localEnergy_scale {n k : ℕ} (a : LocalTerm n k) (ψ : QState k → ℝ) (c : ℝ) :
    localEnergy a (fun i => c * ψ i) = c ^ 2 * localEnergy a ψ := by
  unfold localEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem termEnergy_scale {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℝ) (c : ℝ) :
    termEnergy a (fun i => c * ψ i) = c ^ 2 * termEnergy a ψ := by
  classical
  unfold termEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact localEnergy_scale a _ c

theorem hamEnergy_scale {n k : ℕ} (as : List (LocalTerm n k)) (ψ : QState n → ℝ) (c : ℝ) :
    hamEnergy as (fun i => c * ψ i) = c ^ 2 * hamEnergy as ψ := by
  unfold hamEnergy
  rw [← mul_div_assoc]
  congr 1
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [termEnergy_scale, ih, mul_add]

theorem real_normalize {n k : ℕ} (as : List (LocalTerm n k)) (ψ : QState n → ℝ)
    (hn : 0 < normSq ψ) :
    ∃ φ : QState n → ℝ, normSq φ = 1 ∧ hamEnergy as φ = hamEnergy as ψ / normSq ψ := by
  let c := (Real.sqrt (normSq ψ))⁻¹
  have hc : c ^ 2 = (normSq ψ)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hn.le]
  refine ⟨fun i => c * ψ i, ?_, ?_⟩
  · rw [normSq_scale, hc, inv_mul_cancel₀ (ne_of_gt hn)]
  · rw [hamEnergy_scale, hc, div_eq_mul_inv, mul_comm]

theorem complexNormSq_ofReal {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    complexNormSq (fun i => (ψ i : ℂ)) = normSq ψ := by
  simp [complexNormSq_eq, normSq]

theorem complexHamEnergy_ofReal {n k : ℕ} (as : List (LocalTerm n k)) (ψ : QState n → ℝ) :
    complexHamEnergy as (fun i => (ψ i : ℂ)) = hamEnergy as ψ := by
  simp [complexHamEnergy_eq, hamEnergy_zero]

theorem yesReal_iff_yesComplex {n k : ℕ} (as : List (LocalTerm n k)) (α : ℝ) :
    (∃ ψ : QState n → ℝ, normSq ψ = 1 ∧ hamEnergy as ψ ≤ α) ↔
      (∃ ψ : QState n → ℂ, complexNormSq ψ = 1 ∧ complexHamEnergy as ψ ≤ α) := by
  constructor
  · rintro ⟨ψ,hN,hE⟩
    exact ⟨fun i => (ψ i : ℂ), by simpa only [complexNormSq_ofReal] using hN,
      by simpa only [complexHamEnergy_ofReal] using hE⟩
  · rintro ⟨ψ,hN,hE⟩
    let x := fun i => (ψ i).re
    let y := fun i => (ψ i).im
    have H : normSq x + normSq y = 1 := by simpa only [complexNormSq_eq] using hN
    have U : hamEnergy as x + hamEnergy as y ≤ α := by
      simpa only [complexHamEnergy_eq] using hE
    have hs : α * normSq x + α * normSq y = α := by rw [← mul_add, H, mul_one]
    have ex : ∃ v : QState n → ℝ, 0 < normSq v ∧ hamEnergy as v ≤ α * normSq v := by
      by_cases hx : normSq x = 0
      · have hx0 : hamEnergy as x = 0 := by rw [normSq_eq_zero x hx, hamEnergy_zero]
        have hyp : 0 < normSq y := by linarith only [H,hx]
        refine ⟨y,hyp,?_⟩
        rw [hx,mul_zero,zero_add] at hs
        rw [hx0,zero_add] at U
        rwa [hs]
      · have hxp : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x) (Ne.symm hx)
        by_cases hl : hamEnergy as x ≤ α * normSq x
        · exact ⟨x,hxp,hl⟩
        · have hhigh := lt_of_not_ge hl
          by_cases hy : normSq y = 0
          · have hy0 : hamEnergy as y = 0 := by rw [normSq_eq_zero y hy, hamEnergy_zero]
            rw [hy,mul_zero,add_zero] at hs
            rw [hy0,add_zero] at U
            linarith only [hs,U,hhigh]
          · refine ⟨y,lt_of_le_of_ne (normSq_nonneg y) (Ne.symm hy),?_⟩
            linarith only [hs,U,hhigh]
    obtain ⟨v,hp,he⟩ := ex
    obtain ⟨w,hw,hwE⟩ := real_normalize as v hp
    exact ⟨w,hw,by rw [hwE]; exact (div_le_iff₀ hp).mpr he⟩

theorem noReal_iff_noComplex {n k : ℕ} (as : List (LocalTerm n k)) (α : ℝ) :
    (∀ ψ : QState n → ℝ, normSq ψ = 1 → α ≤ hamEnergy as ψ) ↔
      (∀ ψ : QState n → ℂ, complexNormSq ψ = 1 → α ≤ complexHamEnergy as ψ) := by
  constructor
  · intro H ψ hN
    have hh (v : QState n → ℝ) : α * normSq v ≤ hamEnergy as v := by
      by_cases hv : normSq v = 0
      · have he : hamEnergy as v = 0 := by rw [normSq_eq_zero v hv, hamEnergy_zero]
        simp [hv,he]
      · have hp : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
        obtain ⟨w,hw,hwE⟩ := real_normalize as v hp
        have h := H w hw
        rw [hwE] at h
        exact (le_div_iff₀ hp).mp h
    rw [complexNormSq_eq] at hN
    rw [complexHamEnergy_eq]
    calc
      α = α * (normSq (fun i => (ψ i).re) + normSq (fun i => (ψ i).im)) := by rw [hN,mul_one]
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hh _) (hh _)
  · intro H ψ hN
    have h := H (fun i => (ψ i : ℂ)) (by simpa only [complexNormSq_ofReal] using hN)
    simpa only [complexHamEnergy_ofReal] using h

/-- Parse a single frame; reject missing delimiter or truncated payload. -/
def bitUnframe (r : ℕ) : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: xs => bitUnframe (r + 1) xs
  | true :: xs => if r ≤ xs.length then some (xs.take r, xs.drop r) else none

theorem bitUnframe_delimiter (r m : ℕ) (u : List Bool) :
    bitUnframe r (List.replicate m false ++ true :: u) =
      if r + m ≤ u.length then some (u.take (r + m), u.drop (r + m)) else none := by
  induction m generalizing r with
  | zero => simp [bitUnframe]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, bitUnframe, ih]
    rw [show r + 1 + m = r + (m + 1) by omega]

theorem bitUnframe_frame (x tail : List Bool) :
    bitUnframe 0 (bitFrame x ++ tail) = some (x, tail) := by
  rw [bitFrame, List.append_assoc, List.cons_append, bitUnframe_delimiter]
  simp

theorem bitFrame_split {x y u v : List Bool} (h : bitFrame x ++ u = bitFrame y ++ v) :
    x = y ∧ u = v := by
  have he := congrArg (bitUnframe 0) h
  simpa only [bitUnframe_frame, Option.some.injEq, Prod.mk.injEq] using he

theorem bitPack_injective : Function.Injective bitPack := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bitPack, bitFrame] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [bitPack, bitFrame] at h
    | cons y ys =>
      obtain ⟨hxy, htail⟩ := bitFrame_split h
      exact congrArg₂ List.cons hxy (ih htail)

theorem natBits_decode (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => simp [Nat.bits_append_bit _ _ h, ih]

theorem natBits_injective : Function.Injective Nat.bits := by
  intro x y h
  simpa only [natBits_decode] using congrArg (fun z : List Bool => z.foldr Nat.bit 0) h

theorem encodeRat_injective : Function.Injective encodeRat := by
  intro x y h
  have hh := bitPack_injective h
  simp only [List.cons.injEq, and_true] at hh
  apply Rat.ext
  · rw [← Int.toNat_sub_toNat_neg x.num, ← Int.toNat_sub_toNat_neg y.num,
      natBits_injective hh.1, natBits_injective hh.2.1]
  · exact natBits_injective hh.2.2

theorem qubitWords_complete (k : ℕ) (v : QState k) : v ∈ qubitWords k := by
  induction k with
  | zero =>
    simp only [qubitWords, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    have hv := ih (Fin.tail v)
    have hv0 : v 0 = 0 ∨ v 0 = 1 := by
      have h := (v 0).isLt
      by_cases hz : (v 0).val = 0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by simpa using (show (v 0).val = 1 by omega)))
    rw [qubitWords, List.mem_append, List.mem_map, List.mem_map]
    rcases hv0 with h | h
    · exact Or.inl ⟨_, hv, h ▸ Fin.cons_self_tail v⟩
    · exact Or.inr ⟨_, hv, h ▸ Fin.cons_self_tail v⟩

theorem qubitWords_length (k : ℕ) : (qubitWords k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qubitWords, List.length_append, List.length_map, List.length_map, ih,
      Nat.pow_succ, Nat.mul_two]

theorem encodeTerm_injective (n k : ℕ) :
    Function.Injective (@encodeTerm n k) := by
  intro t u h
  have hh := bitPack_injective h
  simp only [List.cons.injEq, and_true] at hh
  have hs := List.ofFn_injective (bitPack_injective hh.1)
  have hS : t.support = u.support := by
    ext i
    exact natBits_injective (congrFun hs i)
  have hE : t.entry = u.entry := by
    funext i j
    apply encodeRat_injective
    have hrows := List.map_inj_left.mp (bitPack_injective hh.2)
    have hcols := List.map_inj_left.mp (bitPack_injective (hrows i (qubitWords_complete k i)))
    exact hcols j (qubitWords_complete k j)
  cases t
  cases u
  simp_all

theorem encode_injective (k : ℕ) : Function.Injective (@encode k) := by
  intro I J h
  have hh := bitPack_injective h
  cases I with
  | mk n ts a b =>
    cases J with
    | mk n' ts' a' b' =>
      simp only [List.cons.injEq, and_true] at hh
      have hn : n = n' := by simpa using congrArg List.length hh.1
      subst n'
      have ht : ts = ts' :=
        List.map_injective_iff.mpr (encodeTerm_injective n k) (bitPack_injective hh.2.1)
      have ha : a = a' := encodeRat_injective hh.2.2.1
      have hb : b = b' := encodeRat_injective hh.2.2.2
      subst ts'
      subst a'
      subst b'
      rfl

theorem bitFrame_length (x : List Bool) : (bitFrame x).length = 2*x.length + 1 := by
  simp [bitFrame]
  omega

theorem bitPack_length (xs : List (List Bool)) :
    (bitPack xs).length = 2*(xs.map List.length).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [bitPack, bitFrame_length, ih]
    omega

theorem encodeRat_length (x : ℚ) :
    (encodeRat x).length = 2*(x.num.toNat.size + (-x.num).toNat.size + x.den.size) + 3 := by
  simp [encodeRat, bitPack_length, Nat.size_eq_bits_len]
  omega

theorem bitPack_length_le (xs : List (List Bool)) (L : ℕ)
    (h : ∀ x ∈ xs, x.length ≤ L) : (bitPack xs).length ≤ xs.length * (2*L+1) := by
  induction xs with
  | nil => simp [bitPack]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun z hz => h z (by simp [hz]))
    calc
      (bitPack (x :: xs)).length = (2*x.length+1) + (bitPack xs).length := by
        simp [bitPack, bitFrame_length]
      _ ≤ (2*L+1) + xs.length*(2*L+1) := Nat.add_le_add (by omega) hxs
      _ = (x :: xs).length * (2*L+1) := by
        rw [List.length_cons, Nat.succ_mul xs.length (2*L+1), Nat.add_comm]

/-- Exact ordered sparse bit bound, without a 2^n by 2^n dense matrix. -/
theorem encodeTerm_length_le (n k B : ℕ) (t : LocalTerm n k)
    (h : ∀ i j, (encodeRat (t.entry i j)).length ≤ B) :
    (encodeTerm t).length ≤
      2*(k*(2*n.size+1) + 2^k*(2*2^k*(2*B+1)+1)) + 2 := by
  have hs : (bitPack (List.ofFn fun i => (t.support i).val.bits)).length ≤ k*(2*n.size+1) := by
    apply (bitPack_length_le _ n.size ?_).trans_eq
    · simp
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le_size (t.support i).isLt.le
  have hr (i : QState k) :
      (bitPack ((qubitWords k).map fun j => encodeRat (t.entry i j))).length ≤ 2^k*(2*B+1) := by
    apply (bitPack_length_le _ B ?_).trans_eq
    · simp [qubitWords_length]
    · intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact h i j
  have ht : (bitPack ((qubitWords k).map fun i =>
      bitPack ((qubitWords k).map fun j => encodeRat (t.entry i j)))).length ≤
        2^k*(2*2^k*(2*B+1)+1) := by
    apply (bitPack_length_le _ (2^k*(2*B+1)) ?_).trans_eq
    · simp [qubitWords_length, Nat.mul_assoc]
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hr i
  rw [encodeTerm, bitPack_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.length_cons, List.length_nil]
  omega

/-- Bound the whole input in terms of the ordered local matrix data and unary n. -/
theorem encode_length_le {k : ℕ} (I : LHInstance k) (B : ℕ)
    (ha : (encodeRat I.a).length ≤ B) (hb : (encodeRat I.b).length ≤ B)
    (h : ∀ t ∈ I.terms, ∀ i j, (encodeRat (t.entry i j)).length ≤ B) :
    (encode I).length ≤
      2*(I.n + I.terms.length *
        (2*(2*(k*(2*I.n.size+1) + 2^k*(2*2^k*(2*B+1)+1)) + 2)+1) + B+B)+4 := by
  let L := 2*(k*(2*I.n.size+1) + 2^k*(2*2^k*(2*B+1)+1)) + 2
  have ht : (bitPack (I.terms.map encodeTerm)).length ≤ I.terms.length*(2*L+1) := by
    apply (bitPack_length_le _ L ?_).trans_eq
    · simp
    · intro x hx
      obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hx
      exact encodeTerm_length_le I.n k B t (h t hmem)
  rw [encode, bitPack_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.length_replicate, List.length_cons, List.length_nil]
  change _ ≤ 2*(I.n + I.terms.length*(2*L+1)+ B+B)+4
  omega

theorem encode_length_ge_n {k : ℕ} (I : LHInstance k) : I.n ≤ (encode I).length := by
  rw [encode, bitPack_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem encode_length_ge_terms {k : ℕ} (I : LHInstance k) :
    I.terms.length ≤ (encode I).length := by
  have h : I.terms.length ≤ (bitPack (I.terms.map encodeTerm)).length := by
    rw [bitPack_length, List.length_map]
    omega
  rw [encode, bitPack_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.length_replicate, List.length_cons, List.length_nil]
  omega

open scoped Matrix

/-- Rational stereographic unit vector; the matrix certificates below use only rational entries. -/
def projectorRatVector (t : ℚ) : Fin 2 → ℚ :=
  ![(1-t^2)/(1+t^2), 2*t/(1+t^2)]

def projectorRatP : Matrix (Fin 2) (Fin 2) ℚ := !![1,0;0,0]

def projectorRatQ (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => projectorRatVector t i * projectorRatVector t j

noncomputable def projectorVector (t : ℚ) : Fin 2 → ℝ :=
  fun i => (projectorRatVector t i : ℝ)

noncomputable def projectorP : Matrix (Fin 2) (Fin 2) ℝ :=
  projectorRatP.map (fun x => (x : ℝ))

noncomputable def projectorQ (t : ℚ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (projectorRatQ t).map (fun x => (x : ℝ))

theorem projectorVector_zero (t : ℚ) :
    projectorVector t 0 = (1-(t:ℝ)^2)/(1+(t:ℝ)^2) := by
  simp [projectorVector, projectorRatVector]

theorem projectorVector_one (t : ℚ) :
    projectorVector t 1 = 2*(t:ℝ)/(1+(t:ℝ)^2) := by
  simp [projectorVector, projectorRatVector]

theorem projectorVector_unit (t : ℚ) :
    projectorVector t 0 ^ 2 + projectorVector t 1 ^ 2 = 1 := by
  rw [projectorVector_zero, projectorVector_one]
  have h : (1+(t:ℝ)^2) ≠ 0 := by positivity
  field_simp
  ring

theorem projectorQ_entry (t : ℚ) (i j : Fin 2) :
    projectorQ t i j = projectorVector t i * projectorVector t j := by
  simp [projectorQ, projectorRatQ, projectorVector]

theorem projectorP_hermitian : projectorP.IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [projectorP, projectorRatP, Matrix.conjTranspose_apply]

theorem projectorQ_hermitian (t : ℚ) : (projectorQ t).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [Matrix.conjTranspose_apply, projectorQ_entry, mul_comm]

theorem projectorP_idempotent : projectorP * projectorP = projectorP := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, projectorP, projectorRatP]

theorem projectorQ_idempotent (t : ℚ) : projectorQ t * projectorQ t = projectorQ t := by
  ext i j
  simp only [Matrix.mul_apply, projectorQ_entry, Fin.sum_univ_two]
  linear_combination (projectorVector t i * projectorVector t j) * projectorVector_unit t

/-- Any symmetric idempotent real matrix is a PSD contraction. -/
theorem projector_psd_contraction {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hh : A.IsHermitian) (hi : A*A = A) : A.PosSemidef ∧ (1-A).PosSemidef := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose A
  have hha : A.conjTranspose = A := hh
  rw [hha, hi] at hp
  refine ⟨hp, ?_⟩
  have hc : (1-A).conjTranspose = 1-A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hha]
  have hci : (1-A)*(1-A) = 1-A := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hi]
    abel
  have hp' := Matrix.posSemidef_self_mul_conjTranspose (1-A)
  rw [hc, hci] at hp'
  exact hp'

theorem rational_projectors_contractions (t : ℚ) :
    projectorP.IsHermitian ∧ (projectorQ t).IsHermitian ∧
      projectorP * projectorP = projectorP ∧
      projectorQ t * projectorQ t = projectorQ t ∧
      projectorP.PosSemidef ∧ (1-projectorP).PosSemidef ∧
      (projectorQ t).PosSemidef ∧ (1-projectorQ t).PosSemidef := by
  obtain ⟨hP,hPc⟩ := projector_psd_contraction projectorP_hermitian projectorP_idempotent
  obtain ⟨hQ,hQc⟩ := projector_psd_contraction (projectorQ_hermitian t) (projectorQ_idempotent t)
  exact ⟨projectorP_hermitian, projectorQ_hermitian t, projectorP_idempotent,
    projectorQ_idempotent t, hP,hPc,hQ,hQc⟩

theorem projectors_common_kernel_zero (t : ℚ) (ht : 0 < t)
    (x : Fin 2 → ℝ) (hp : projectorP.mulVec x = 0) (hq : (projectorQ t).mulVec x = 0) :
    x = 0 := by
  have hx0 : x 0 = 0 := by
    have h := congrFun hp (0 : Fin 2)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, projectorP, projectorRatP] using h
  have hv : 0 < projectorVector t 1 := by
    rw [projectorVector_one]
    have ht' : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht
    positivity
  have h := congrFun hq (1 : Fin 2)
  have h' : projectorVector t 1 * projectorVector t 1 * x 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, projectorQ_entry, hx0] using h
  have hx1 : x 1 = 0 := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hv.ne' hv.ne')
  funext i
  fin_cases i
  · exact hx0
  · exact hx1

noncomputable def projectorE2 : Fin 2 → ℝ := ![0,1]

theorem projectorE2_unit : dotProduct projectorE2 projectorE2 = 1 := by
  norm_num [dotProduct, projectorE2, Fin.sum_univ_two]

theorem projector_mean_energy_exact (t : ℚ) :
    dotProduct projectorE2 (((1/2:ℝ) • (projectorP + projectorQ t)).mulVec projectorE2) =
      2*(t:ℝ)^2/(1+(t:ℝ)^2)^2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, projectorE2, projectorP, projectorRatP,
    projectorQ_entry, projectorVector_one]
  have h : (1+(t:ℝ)^2) ≠ 0 := by positivity
  field_simp

theorem projector_arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      0 < dotProduct projectorE2 (((1/2:ℝ) • (projectorP + projectorQ t)).mulVec projectorE2) ∧
      dotProduct projectorE2 (((1/2:ℝ) • (projectorP + projectorQ t)).mulVec projectorE2) < ε := by
  have hmin : 0 < min (1:ℝ) (ε/2) := lt_min one_pos (by positivity)
  obtain ⟨t,ht,htmin⟩ := exists_rat_btwn hmin
  have ht0 : (0:ℚ) < t := by exact_mod_cast ht
  have ht1 : (t:ℝ) < 1 := htmin.trans_le (min_le_left _ _)
  have htε : (t:ℝ) < ε/2 := htmin.trans_le (min_le_right _ _)
  refine ⟨t, ht0, by exact_mod_cast ht1, ?_, ?_⟩
  · rw [projector_mean_energy_exact]
    positivity
  · rw [projector_mean_energy_exact]
    have hd : (1+(t:ℝ)^2)^2 > 0 := by positivity
    have hd' : (1:ℝ) ≤ (1+(t:ℝ)^2)^2 := by nlinarith [sq_nonneg ((t:ℝ)^2)]
    apply (div_lt_iff₀ hd).2
    nlinarith [mul_pos ht (sub_pos.mpr ht1), mul_nonneg hε.le (sub_nonneg.mpr hd')]

/-- One-qubit computational basis, using the actual QState index type. -/
def oneQubitEquiv : QState 1 ≃ Fin 2 where
  toFun := fun u => u 0
  invFun := fun i _ => i
  left_inv := by
    intro u
    funext j
    fin_cases j
    rfl
  right_inv := fun _ => rfl

def oneQubitTerm (A : Matrix (Fin 2) (Fin 2) ℚ) : LocalTerm 1 1 where
  support := Function.Embedding.refl _
  entry := fun u v => A (u 0) (v 0)

theorem oneQubit_energy_dot (A : Matrix (Fin 2) (Fin 2) ℚ) (ψ : QState 1 → ℝ) :
    localEnergy (oneQubitTerm A) ψ =
      dotProduct (fun i => ψ (oneQubitEquiv.symm i))
        ((A.map (fun a => (a : ℝ))).mulVec (fun i => ψ (oneQubitEquiv.symm i))) := by
  calc
    _ = ∑ i : Fin 2, ∑ j : Fin 2,
        ψ (oneQubitEquiv.symm i) * (A i j : ℝ) * ψ (oneQubitEquiv.symm j) := by
      unfold localEnergy
      apply Fintype.sum_equiv oneQubitEquiv
      intro u
      apply Fintype.sum_equiv oneQubitEquiv
      intro v
      simp only [oneQubitTerm, Equiv.symm_apply_apply]
      rfl
    _ = _ := by simp [dotProduct, Matrix.mulVec, mul_assoc]
                ring

theorem oneQubit_norm_dot (ψ : QState 1 → ℝ) :
    normSq ψ = dotProduct (fun i => ψ (oneQubitEquiv.symm i)) (fun i => ψ (oneQubitEquiv.symm i)) := by
  unfold normSq dotProduct
  apply Fintype.sum_equiv oneQubitEquiv
  intro u
  change ψ u ^ 2 = ψ (oneQubitEquiv.symm (oneQubitEquiv u)) * ψ (oneQubitEquiv.symm (oneQubitEquiv u))
  rw [Equiv.symm_apply_apply, pow_two]

theorem oneQubitTerm_valid_of_psd (A : Matrix (Fin 2) (Fin 2) ℚ)
    (hp : (A.map (fun a => (a:ℝ))).PosSemidef)
    (hc : (1 - A.map (fun a => (a:ℝ))).PosSemidef) :
    (oneQubitTerm A).Valid := by
  refine ⟨?_, ?_⟩
  · intro u v
    change A (u 0) (v 0) = A (v 0) (u 0)
    have hh : (A.map (fun a => (a:ℝ))).conjTranspose = A.map (fun a => (a:ℝ)) :=
      hp.isHermitian
    have h' := congrFun (congrFun hh (u 0)) (v 0)
    have h'' : ((A (v 0) (u 0)):ℝ) = ((A (u 0) (v 0)):ℝ) := by
      simpa [Matrix.conjTranspose_apply] using h'
    exact_mod_cast h''.symm
  · intro ψ
    rw [oneQubit_energy_dot, oneQubit_norm_dot]
    let x : Fin 2 → ℝ := fun i => ψ (oneQubitEquiv.symm i)
    change 0 ≤ dotProduct x ((A.map (fun a => (a:ℝ))).mulVec x) ∧
      dotProduct x ((A.map (fun a => (a:ℝ))).mulVec x) ≤ dotProduct x x
    have hp' : 0 ≤ dotProduct x ((A.map (fun a => (a:ℝ))).mulVec x) := by
      simpa using hp.dotProduct_mulVec_nonneg x
    have hc' : 0 ≤ dotProduct x ((1 - A.map (fun a => (a:ℝ))).mulVec x) := by
      simpa using hc.dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hc'
    exact ⟨hp', sub_nonneg.mp hc'⟩

theorem projectors_localTerm_valid (t : ℚ) :
    (oneQubitTerm projectorRatP).Valid ∧ (oneQubitTerm (projectorRatQ t)).Valid := by
  obtain ⟨_,_,_,_,hP,hPc,hQ,hQc⟩ := rational_projectors_contractions t
  exact ⟨oneQubitTerm_valid_of_psd _ hP hPc, oneQubitTerm_valid_of_psd _ hQ hQc⟩

theorem yes_no_disjoint {k : ℕ} {I : LHInstance k} (h : I.a < I.b) :
    ¬ (I.Yes ∧ I.No) := by
  rintro ⟨⟨ψ, hnorm, hyes⟩, hno⟩
  have h' := hno ψ hnorm
  have hab : (I.a : ℝ) < I.b := by exact_mod_cast h
  linarith

theorem lh_identity_polytime (k : ℕ) :
    Nonempty (Turing.TM2ComputableInPolyTime encode encode (id : LHInstance k → LHInstance k)) :=
  ⟨Turing.idComputableInPolyTime encode⟩

noncomputable def zeroTerm : LocalTerm 1 1 :=
  ⟨Function.Embedding.refl _, fun _ _ => 0⟩

noncomputable def identityTerm : LocalTerm 1 1 := by
  classical
  exact ⟨Function.Embedding.refl _, fun i j => if i = j then 1 else 0⟩

theorem zeroTerm_localEnergy (ψ : QState 1 → ℝ) : localEnergy zeroTerm ψ = 0 := by
  simp [localEnergy, zeroTerm]

theorem identityTerm_localEnergy (ψ : QState 1 → ℝ) :
    localEnergy identityTerm ψ = normSq ψ := by
  classical
  unfold localEnergy normSq
  apply Finset.sum_congr rfl
  intro u _
  calc
    (∑ v, ψ u * (identityTerm.entry u v : ℝ) * ψ v) =
        ψ u * (identityTerm.entry u u : ℝ) * ψ u := by
      apply Finset.sum_eq_single u
      · intro v _ hv
        simp [identityTerm, Ne.symm hv]
      · simp
    _ = ψ u ^ 2 := by simp [identityTerm, pow_two]

theorem zeroTerm_valid : zeroTerm.Valid := by
  constructor
  · intros; rfl
  · intro ψ
    rw [zeroTerm_localEnergy]
    exact ⟨le_rfl, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩

theorem identityTerm_valid : identityTerm.Valid := by
  classical
  constructor
  · intro u v
    simp [identityTerm, eq_comm]
  · intro ψ
    rw [identityTerm_localEnergy]
    exact ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _), le_rfl⟩

noncomputable def zeroLH : LHInstance 1 := ⟨1, [zeroTerm], 0, 1/2⟩
noncomputable def identityLH : LHInstance 1 := ⟨1, [identityTerm], 0, 1/2⟩

theorem zeroLH_valid : zeroLH.Valid := by
  simp only [LHInstance.Valid, zeroLH]
  norm_num
  intro A hA
  rw [List.mem_singleton.mp hA]
  exact zeroTerm_valid

theorem identityLH_valid : identityLH.Valid := by
  simp only [LHInstance.Valid, identityLH]
  norm_num
  intro A hA
  rw [List.mem_singleton.mp hA]
  exact identityTerm_valid

theorem zeroLH_yes : zeroLH.Yes := by
  classical
  let ψ : QState 1 → ℝ := fun i => if i = (fun _ => 0) then 1 else 0
  have hn : normSq ψ = 1 := by simp [normSq, ψ]
  refine ⟨ψ, hn, ?_⟩
  simp [zeroLH, hamEnergy, termEnergy, zeroTerm_localEnergy]

theorem identityLH_no : identityLH.No := by
  classical
  intro ψ hψ
  have he : termEnergy identityTerm ψ = normSq ψ := by
    unfold termEnergy
    simp_rw [identityTerm_localEnergy]
    exact normSq_fibers identityTerm ψ
  simp [identityLH, hamEnergy, he]
  exact (by norm_num : (2:ℝ)⁻¹ ≤ 1).trans_eq hψ.symm

theorem oneQubit_termEnergy_eq (A : Matrix (Fin 2) (Fin 2) ℚ)
    (ψ : QState 1 → ℝ) :
    termEnergy (oneQubitTerm A) ψ = localEnergy (oneQubitTerm A) ψ := by
  classical
  let a := oneQubitTerm A
  have : IsEmpty (Outside a) := ⟨fun i => i.property ⟨i.val, rfl⟩⟩
  have hjoin : ∀ z : Outside a → Fin 2, ∀ u : QState 1, join a z u = u := by
    intro z u
    funext j
    exact join_local a z u j
  change termEnergy a ψ = localEnergy a ψ
  unfold termEnergy
  simp_rw [hjoin]
  simp

noncomputable def projectorState : QState 1 → ℝ :=
  fun u => projectorE2 (u 0)

theorem projectorState_unit : normSq projectorState = 1 := by
  rw [oneQubit_norm_dot]
  exact projectorE2_unit

theorem projector_ham_energy_exact (t : ℚ) :
    hamEnergy [oneQubitTerm projectorRatP, oneQubitTerm (projectorRatQ t)] projectorState =
      2*(t:ℝ)^2/(1+(t:ℝ)^2)^2 := by
  simp only [hamEnergy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
     add_zero, List.length_cons, List.length_nil, Nat.zero_add]
  rw [oneQubit_termEnergy_eq, oneQubit_termEnergy_eq, oneQubit_energy_dot, oneQubit_energy_dot]
  change (dotProduct projectorE2 (projectorP.mulVec projectorE2) +
    dotProduct projectorE2 ((projectorQ t).mulVec projectorE2)) / (2:ℝ) = _
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, projectorE2, projectorP, projectorRatP,
    projectorQ_entry, projectorVector_one]
  field_simp

theorem projector_ham_no_normalized_zero (t : ℚ) (ht : 0 < t)
    (ψ : QState 1 → ℝ) (hψ : normSq ψ = 1) :
    hamEnergy [oneQubitTerm projectorRatP, oneQubitTerm (projectorRatQ t)] ψ ≠ 0 := by
  intro hz
  simp only [hamEnergy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, List.length_cons, List.length_nil, Nat.zero_add] at hz
  rw [oneQubit_termEnergy_eq, oneQubit_termEnergy_eq, oneQubit_energy_dot, oneQubit_energy_dot] at hz
  let x : Fin 2 → ℝ := fun i => ψ (oneQubitEquiv.symm i)
  change (dotProduct x (projectorP.mulVec x) +
    dotProduct x ((projectorQ t).mulVec x)) / (2:ℝ) = 0 at hz
  obtain ⟨_,_,_,_,hP,_,hQ,_⟩ := rational_projectors_contractions t
  have hP0 : 0 ≤ dotProduct x (projectorP.mulVec x) := by
    simpa using hP.dotProduct_mulVec_nonneg x
  have hQ0 : 0 ≤ dotProduct x ((projectorQ t).mulVec x) := by
    simpa using hQ.dotProduct_mulVec_nonneg x
  have hPv : projectorP.mulVec x = 0 := by
    apply hP.dotProduct_mulVec_zero_iff.mp
    simpa using (show dotProduct x (projectorP.mulVec x) = 0 by linarith)
  have hQv : (projectorQ t).mulVec x = 0 := by
    apply hQ.dotProduct_mulVec_zero_iff.mp
    simpa using (show dotProduct x ((projectorQ t).mulVec x) = 0 by linarith)
  have hx := projectors_common_kernel_zero t ht x hPv hQv
  rw [oneQubit_norm_dot] at hψ
  change dotProduct x x = 1 at hψ
  rw [hx] at hψ
  simp [dotProduct] at hψ

theorem projector_ham_arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      0 < hamEnergy [oneQubitTerm projectorRatP, oneQubitTerm (projectorRatQ t)] projectorState ∧
      hamEnergy [oneQubitTerm projectorRatP, oneQubitTerm (projectorRatQ t)] projectorState < ε := by
  obtain ⟨t, ht, ht1, he0, he1⟩ := projector_arbitrarily_small ε hε
  rw [projector_mean_energy_exact] at he0 he1
  exact ⟨t,ht,ht1,by rw [projector_ham_energy_exact]; exact he0,
    by rw [projector_ham_energy_exact]; exact he1⟩

/-- On the full computational basis, complexNormSq is the squared Euclidean norm. -/
theorem complex_hamiltonian_contraction {n k : ℕ} (as : List (LocalTerm n k))
    (hne : as ≠ []) (ha : ∀ a ∈ as, a.Valid) (ψ : QState n → ℂ) :
    0 ≤ (complexHamExpectation as ψ).re ∧
      (complexHamExpectation as ψ).re ≤ complexNormSq ψ ∧
      (complexHamExpectation as ψ).im = 0 := by
  rw [complexHamExpectation_eq as ha ψ]
  obtain ⟨h₀,h₁⟩ := complexHamEnergy_bounds as hne ha ψ
  simpa only [Complex.ofReal_re, Complex.ofReal_im, and_true] using And.intro h₀ h₁

theorem yes_iff_complex {k : ℕ} (I : LHInstance k) (hi : I.Valid) :
    I.Yes ↔ ∃ ψ : QState I.n → ℂ, complexNormSq ψ = 1 ∧
      (complexHamExpectation I.terms ψ).re ≤ (I.a : ℝ) := by
  unfold LHInstance.Yes
  rw [yesReal_iff_yesComplex I.terms (I.a : ℝ)]
  simp only [complexHamExpectation_eq I.terms hi.2.2.2.2.2, Complex.ofReal_re]

theorem no_iff_complex {k : ℕ} (I : LHInstance k) (hi : I.Valid) :
    I.No ↔ ∀ ψ : QState I.n → ℂ, complexNormSq ψ = 1 →
      (I.b : ℝ) ≤ (complexHamExpectation I.terms ψ).re := by
  unfold LHInstance.No
  rw [noReal_iff_noComplex I.terms (I.b : ℝ)]
  simp only [complexHamExpectation_eq I.terms hi.2.2.2.2.2, Complex.ofReal_re]

noncomputable def extendedMatrix {n k : ℕ} (a : LocalTerm n k) :
    Matrix (QState n) (QState n) ℝ := by
  classical
  exact fun x y => if (stateEquiv a x).1 = (stateEquiv a y).1 then
    (a.entry (stateEquiv a x).2 (stateEquiv a y).2 : ℝ) else 0

theorem extendedMatrix_join {n k : ℕ} (a : LocalTerm n k)
    (z w : Outside a → Fin 2) (u v : QState k) :
    extendedMatrix a (join a z u) (join a w v) =
      (if z = w then (a.entry u v : ℝ) else 0) := by
  classical
  simp [extendedMatrix, join]

theorem termEnergy_matrix {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℝ) :
    termEnergy a ψ = ∑ x, ∑ y, ψ x * extendedMatrix a x y * ψ y := by
  classical
  symm
  calc
    _ = ∑ p : (Outside a → Fin 2) × QState k,
          ∑ y, ψ (join a p.1 p.2) * extendedMatrix a (join a p.1 p.2) y * ψ y := by
      apply Fintype.sum_equiv (stateEquiv a)
      intro x
      simp [join]
    _ = ∑ p : (Outside a → Fin 2) × QState k, ∑ q : (Outside a → Fin 2) × QState k,
          ψ (join a p.1 p.2) * extendedMatrix a (join a p.1 p.2) (join a q.1 q.2) *
            ψ (join a q.1 q.2) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Fintype.sum_equiv (stateEquiv a)
      intro y
      simp [join]
    _ = ∑ z : Outside a → Fin 2, ∑ u : QState k, ∑ w : Outside a → Fin 2, ∑ v : QState k,
          ψ (join a z u) * extendedMatrix a (join a z u) (join a w v) * ψ (join a w v) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      exact Fintype.sum_prod_type _
    _ = _ := by
      unfold termEnergy localEnergy
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      simp only [extendedMatrix_join, mul_ite, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      simp

theorem extendedMatrix_symmetric {n k : ℕ} (a : LocalTerm n k)
    (ha : ∀ u v, a.entry u v = a.entry v u) (x y : QState n) :
    extendedMatrix a x y = extendedMatrix a y x := by
  classical
  by_cases h : (stateEquiv a x).1 = (stateEquiv a y).1
  · unfold extendedMatrix
    rw [ite_eq_left h, ite_eq_left h.symm]
    exact congrArg (fun r : ℚ => (r : ℝ)) (ha _ _)
  · have h' := Ne.symm h
    unfold extendedMatrix
    rw [ite_eq_right h, ite_eq_right h']

end NextRiemannChallenge.QuantumPCP
