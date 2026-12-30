module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.SanityCheck
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

/-- Hilbert derivability with assumptions and exactly the three frozen
Łukasiewicz schemata and modus ponens. This is a proof calculus, not semantics. -/
inductive Hilbert (Γ : List Formula) : Formula → Prop where
  | assumption {p : Formula} : p ∈ Γ → Hilbert Γ p
  | ax1 (p q : Formula) : Hilbert Γ (p.imp (q.imp p))
  | ax2 (p q r : Formula) :
      Hilbert Γ ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r)))
  | ax3 (p q : Formula) : Hilbert Γ ((p.neg.imp q.neg).imp (q.imp p))
  | mp {p q : Formula} : Hilbert Γ p → Hilbert Γ (p.imp q) → Hilbert Γ q

theorem hilbert_id (Γ : List Formula) (p : Formula) : Hilbert Γ (p.imp p) :=
  .mp (.ax1 p p) (.mp (.ax1 p (p.imp p)) (.ax2 p (p.imp p) p))

theorem hilbert_weaken {Γ Δ : List Formula} {p : Formula}
    (h : Hilbert Γ p) (hsub : ∀ q ∈ Γ, q ∈ Δ) : Hilbert Δ p := by
  induction h with
  | assumption hp => exact .assumption (hsub _ hp)
  | ax1 p q => exact .ax1 p q
  | ax2 p q r => exact .ax2 p q r
  | ax3 p q => exact .ax3 p q
  | mp _ _ ihp ihpq => exact .mp ihp ihpq

theorem hilbert_prefix {Γ : List Formula} {a b : Formula}
    (h : Hilbert Γ b) : Hilbert Γ (a.imp b) :=
  .mp h (.ax1 b a)

/-- The deduction theorem, proved by induction on actual syntactic derivations. -/
theorem hilbert_deduction {Γ : List Formula} {a b : Formula}
    (h : Hilbert (a :: Γ) b) : Hilbert Γ (a.imp b) := by
  induction h with
  | assumption hp =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hilbert_id Γ _
    · exact hilbert_prefix (.assumption hp)
  | ax1 p q => exact hilbert_prefix (.ax1 p q)
  | ax2 p q r => exact hilbert_prefix (.ax2 p q r)
  | ax3 p q => exact hilbert_prefix (.ax3 p q)
  | @mp p q _ _ ihp ihpq => exact .mp ihp (.mp ihpq (.ax2 a p q))

theorem hilbert_ex_falso (Γ : List Formula) (p : Formula) :
    Hilbert Γ (.imp .bot p) := by
  have h : Hilbert Γ (p.neg.imp (Formula.bot.imp .bot)) :=
    hilbert_prefix (hilbert_id Γ .bot)
  exact .mp h (.ax3 p .bot)

theorem hilbert_dne (Γ : List Formula) (p : Formula) :
    Hilbert Γ (p.neg.neg.imp p) := by
  let a := p.neg
  let b := a.neg
  have h : Hilbert (b :: a :: Γ) .bot :=
    .mp (.assumption (p := a) (by simp)) (.assumption (p := b) (by simp))
    -- Definitionally b = a.imp bot.
  have h1 : Hilbert (a :: Γ) (b.imp .bot) := hilbert_deduction h
  have h2 : Hilbert Γ (a.imp b.neg) := hilbert_deduction h1
  exact .mp h2 (.ax3 p b)

theorem hilbert_sound {Γ : List Formula} {p : Formula} (h : Hilbert Γ p)
    (v : ℕ → Prop) (hv : ∀ a ∈ Γ, a.eval v) : p.eval v := by
  induction h with
  | assumption hp => exact hv _ hp
  | ax1 p q => exact FregeRule.sound (.ax1 p q) v hv
  | ax2 p q r => exact FregeRule.sound (.ax2 p q r) v hv
  | ax3 p q => exact FregeRule.sound (.ax3 p q) v hv
  | mp _ _ ihp ihpq => exact ihpq ihp

/-- An ordinary Frege trace in the frozen syntax. No extension step is available. -/
inductive PlainFrege : List Formula → Prop where
  | nil : PlainFrege []
  | frege {Γ : List Formula} {p : Formula} :
      PlainFrege Γ → FregeRule Γ p → PlainFrege (p :: Γ)

theorem frege_rule_weaken {Γ Δ : List Formula} {p : Formula}
    (h : FregeRule Γ p) (hsub : ∀ q ∈ Γ, q ∈ Δ) : FregeRule Δ p := by
  cases h with
  | ax1 p q => exact .ax1 p q
  | ax2 p q r => exact .ax2 p q r
  | ax3 p q => exact .ax3 p q
  | mp hp hpq => exact .mp (hsub _ hp) (hsub _ hpq)

/-- Concatenate two independent Frege traces, preserving the earlier references. -/
theorem plainFrege_append {Γ Δ : List Formula}
    (hΓ : PlainFrege Γ) (hΔ : PlainFrege Δ) : PlainFrege (Δ ++ Γ) := by
  induction hΔ with
  | nil => exact hΓ
  | frege _ hstep ih =>
    exact .frege ih (frege_rule_weaken hstep (fun _ hx => List.mem_append.mpr (Or.inl hx)))

/-- Closed Hilbert derivations expand to concrete plain Frege traces. -/
theorem hilbert_to_plain_proof {p : Formula} (h : Hilbert [] p) :
    ∃ Γ : List Formula, PlainFrege Γ ∧ p ∈ Γ := by
  induction h with
  | assumption hp => simp at hp
  | ax1 p q => exact ⟨[_], .frege .nil (.ax1 p q), by simp⟩
  | ax2 p q r => exact ⟨[_], .frege .nil (.ax2 p q r), by simp⟩
  | ax3 p q => exact ⟨[_], .frege .nil (.ax3 p q), by simp⟩
  | @mp p q _ _ ihp ihpq =>
    obtain ⟨Γ, hΓ, hp⟩ := ihp
    obtain ⟨Δ, hΔ, hpq⟩ := ihpq
    refine ⟨q :: (Δ ++ Γ), .frege (plainFrege_append hΓ hΔ)
      (.mp (List.mem_append.mpr (Or.inr hp)) (List.mem_append.mpr (Or.inl hpq))), by simp⟩

theorem plainFrege_to_hilbert {Γ : List Formula} (h : PlainFrege Γ) :
    ∀ p ∈ Γ, Hilbert [] p := by
  induction h with
  | nil => simp
  | frege _ hstep ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hstep with
      | ax1 p q => exact .ax1 p q
      | ax2 p q r => exact .ax2 p q r
      | ax3 p q => exact .ax3 p q
      | mp hp hpq => exact .mp (ih _ hp) (ih _ hpq)
    · exact ih _ hp

theorem hilbert_iff_plain_proof (p : Formula) :
    Hilbert [] p ↔ ∃ Γ : List Formula, PlainFrege Γ ∧ p ∈ Γ := by
  constructor
  · exact hilbert_to_plain_proof
  · rintro ⟨Γ, hΓ, hp⟩
    exact plainFrege_to_hilbert hΓ p hp

/-- Every finite trace admits one bound for all its formula variables. -/
theorem formulas_exists_bounded (Γ : List Formula) :
    ∃ n : ℕ, ∀ p ∈ Γ, Formula.Bounded n p := by
  induction Γ with
  | nil => exact ⟨0, by simp⟩
  | cons p Γ ih =>
    obtain ⟨n, hn⟩ := p.exists_bounded
    obtain ⟨k, hk⟩ := ih
    refine ⟨max n k, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Formula.bounded_mono (Nat.le_max_left _ _) hn
    · exact Formula.bounded_mono (Nat.le_max_right _ _) (hk q hq)

/-- Replay the very same trace at base/current index n; no extension rule is used. -/
theorem plainFrege_to_extended {Γ : List Formula} {n : ℕ}
    (h : PlainFrege Γ) (hb : ∀ p ∈ Γ, Formula.Bounded n p) :
    ExtendedFrege n n Γ := by
  induction h with
  | nil => exact .nil
  | frege _ hstep ih =>
    exact .frege (ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))) hstep
      (hb _ (List.mem_cons_self ..))

theorem plainFrege_to_efProof {Γ : List Formula} {p : Formula}
    (h : PlainFrege Γ) (hp : p ∈ Γ) : EFProof p Γ := by
  obtain ⟨n, hb⟩ := formulas_exists_bounded Γ
  exact ⟨n, n, hb p hp, plainFrege_to_extended h hb, hp⟩

theorem hilbert_to_efProof {p : Formula} (h : Hilbert [] p) :
    ∃ Γ : List Formula, EFProof p Γ := by
  obtain ⟨Γ, hΓ, hp⟩ := hilbert_to_plain_proof h
  exact ⟨Γ, plainFrege_to_efProof hΓ hp⟩

/-- Deduction then replay: the resulting frozen EF proof is assumption-free. -/
theorem hilbert_deduction_efProof {a b : Formula} (h : Hilbert [a] b) :
    ∃ Γ : List Formula, EFProof (a.imp b) Γ :=
  hilbert_to_efProof (hilbert_deduction h)

/-- The same occurrence-length measure as the frozen EF challenge. -/
def PlainFregeLowerBound : Prop :=
  ∀ d a : ℕ, 0 < a → ∃ p : Formula, p.Tautology ∧
    ∀ Γ : List Formula, PlainFrege Γ → p ∈ Γ →
      a * (p.size + 1)^d < (Γ.map Formula.size).sum

theorem extendedFregeLowerBound_implies_plain (h : ExtendedFregeLowerBound) :
    PlainFregeLowerBound := by
  intro d a ha
  obtain ⟨p, ht, hp⟩ := h d a ha
  exact ⟨p, ht, fun Γ hΓ hmem => hp Γ (plainFrege_to_efProof hΓ hmem)⟩

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Replace any variable outside the available budget by bottom. This is a
syntactic substitution, fixing every formula already within the budget. -/
def Formula.clipVars (k : ℕ) : Formula → Formula
  | .var i => if i < k then .var i else .bot
  | .bot => .bot
  | .imp p q => (p.clipVars k).imp (q.clipVars k)

theorem Formula.clipVars_bounded (k : ℕ) (p : Formula) :
    Formula.Bounded k (p.clipVars k) := by
  induction p with
  | var i => by_cases h : i < k <;> simp [Formula.clipVars, Formula.Bounded, h]
  | bot => trivial
  | imp p q ihp ihq => exact ⟨ihp, ihq⟩

theorem Formula.clipVars_eq_of_bounded {k : ℕ} {p : Formula}
    (hp : Formula.Bounded k p) : p.clipVars k = p := by
  induction p with
  | var i =>
    change i < k at hp
    simp [Formula.clipVars, hp]
  | bot => rfl
  | imp p q ihp ihq =>
    change (p.clipVars k).imp (q.clipVars k) = p.imp q
    rw [ihp hp.1, ihq hp.2]

/-- Replay a derivation under a fixed EF variable budget after clipping any
internal variables that exceed that budget. Only frozen ordinary rules are
appended; the original n,k and every older line remain available. -/
theorem hilbert_replay_context_clipped {Γ : List Formula} {p : Formula}
    (h : Hilbert Γ p) {n k : ℕ} {Θ : List Formula}
    (hΘ : ExtendedFrege n k Θ)
    (hΓ : ∀ q ∈ Γ, q.clipVars k ∈ Θ) :
    ∃ Ω : List Formula, ExtendedFrege n k Ω ∧ p.clipVars k ∈ Ω ∧
      ∀ q ∈ Θ, q ∈ Ω := by
  induction h generalizing Θ with
  | assumption hp =>
    exact ⟨Θ, hΘ, hΓ _ hp, fun _ hm => hm⟩
  | ax1 p q =>
    let a := (p.imp (q.imp p)).clipVars k
    exact ⟨a :: Θ,
      .frege hΘ (.ax1 (p.clipVars k) (q.clipVars k))
        (Formula.clipVars_bounded k _),
      List.mem_cons_self .., fun _ hm => List.mem_cons_of_mem _ hm⟩
  | ax2 p q r =>
    let a := ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r))).clipVars k
    exact ⟨a :: Θ,
      .frege hΘ (.ax2 (p.clipVars k) (q.clipVars k) (r.clipVars k))
        (Formula.clipVars_bounded k _),
      List.mem_cons_self .., fun _ hm => List.mem_cons_of_mem _ hm⟩
  | ax3 p q =>
    let a := ((p.neg.imp q.neg).imp (q.imp p)).clipVars k
    exact ⟨a :: Θ,
      .frege hΘ (.ax3 (p.clipVars k) (q.clipVars k))
        (Formula.clipVars_bounded k _),
      List.mem_cons_self .., fun _ hm => List.mem_cons_of_mem _ hm⟩
  | @mp p q _ _ ihp ihpq =>
    obtain ⟨Θ1,h1,hm1,hkeep1⟩ := ihp hΘ hΓ
    obtain ⟨Θ2,h2,hm2,hkeep2⟩ := ihpq h1 (fun a ha => hkeep1 _ (hΓ a ha))
    refine ⟨q.clipVars k :: Θ2,
      .frege h2 (.mp (hkeep2 _ hm1) hm2) (Formula.clipVars_bounded k _),
      List.mem_cons_self .., ?_⟩
    intro a ha
    exact List.mem_cons_of_mem _ (hkeep2 _ (hkeep1 _ ha))

/-- Actual frozen EF context replay. In particular a bounded conclusion can
be appended to an existing derivation, even when some intermediate Hilbert
formula originally used a variable outside the current budget. -/
theorem hilbert_replay_context {Γ : List Formula} {p : Formula}
    (h : Hilbert Γ p) {n k : ℕ} {Θ : List Formula}
    (hΘ : ExtendedFrege n k Θ) (hΓ : ∀ q ∈ Γ, q ∈ Θ)
    (hp : Formula.Bounded k p) :
    ∃ Ω : List Formula, ExtendedFrege n k Ω ∧ p ∈ Ω ∧
      ∀ q ∈ Θ, q ∈ Ω := by
  have hΓ' : ∀ q ∈ Γ, q.clipVars k ∈ Θ := by
    intro q hq
    have hm := hΓ q hq
    rw [Formula.clipVars_eq_of_bounded (hΘ.bounds.2 q hm)]
    exact hm
  obtain ⟨Ω,hΩ,hm,hkeep⟩ := hilbert_replay_context_clipped h hΘ hΓ'
  rw [Formula.clipVars_eq_of_bounded hp] at hm
  exact ⟨Ω,hΩ,hm,hkeep⟩

end NextRiemannChallenge

namespace NextRiemannChallenge
/-- The signed literal asserted by a valuation. -/
noncomputable def valuationLiteral (v : ℕ → Prop) (i : ℕ) : Formula := by
  classical
  exact if v i then .var i else (Formula.var i).neg

/-- The descending finite list of all literals below a variable bound. -/
noncomputable def valuationContext (v : ℕ → Prop) : ℕ → List Formula
  | 0 => []
  | n+1 => valuationLiteral v n :: valuationContext v n

theorem valuationLiteral_of_true (v : ℕ → Prop) (i : ℕ) (h : v i) :
    valuationLiteral v i = .var i := by
  simp [valuationLiteral, h]

theorem valuationLiteral_of_false (v : ℕ → Prop) (i : ℕ) (h : ¬ v i) :
    valuationLiteral v i = (Formula.var i).neg := by
  simp [valuationLiteral, h]

theorem valuationLiteral_mem_context (v : ℕ → Prop) (i n : ℕ) (hi : i < n) :
    valuationLiteral v i ∈ valuationContext v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [valuationContext]
    by_cases h : i = n
    · subst i
      simp
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- Truth-table lemma: assuming the signed value of each input variable, derive
either the formula itself or its negation, corresponding to its Boolean truth.
The implication cases use only ordinary Hilbert rules and deduction. -/
theorem hilbert_eval_signed (v : ℕ → Prop) (p : Formula) (n : ℕ)
    (hb : p.Bounded n) :
    (p.eval v → Hilbert (valuationContext v n) p) ∧
      (¬ p.eval v → Hilbert (valuationContext v n) p.neg) := by
  classical
  let Γ := valuationContext v n
  change (p.eval v → Hilbert Γ p) ∧ (¬p.eval v → Hilbert Γ p.neg)
  induction p with
  | var i =>
    change i < n at hb
    have hmem : valuationLiteral v i ∈ Γ := valuationLiteral_mem_context v i n hb
    constructor
    · intro hv
      change v i at hv
      rw [valuationLiteral_of_true v i hv] at hmem
      exact Hilbert.assumption hmem
    · intro hv
      change ¬ v i at hv
      rw [valuationLiteral_of_false v i hv] at hmem
      exact Hilbert.assumption hmem
  | bot =>
    constructor
    · intro hv
      exact False.elim hv
    · intro _
      exact hilbert_id Γ Formula.bot
  | imp a b iha ihb =>
    change a.Bounded n ∧ b.Bounded n at hb
    have ha := iha hb.1
    have hB := ihb hb.2
    constructor
    · intro hab
      by_cases hbt : b.eval v
      · exact Hilbert.mp (hB.1 hbt) (Hilbert.ax1 b a)
      · have hna : ¬ a.eval v := fun hat => hbt (hab hat)
        have hneg := ha.2 hna
        apply hilbert_deduction
        have hneg' : Hilbert (a :: Γ) a.neg :=
          hilbert_weaken hneg (fun q hq => List.mem_cons_of_mem _ hq)
        have hbot : Hilbert (a :: Γ) Formula.bot :=
          Hilbert.mp (Hilbert.assumption (by simp : a ∈ a::Γ)) hneg'
        exact Hilbert.mp hbot (hilbert_ex_falso (a::Γ) b)
    · intro hfalse
      have hat : a.eval v := by
        exact Classical.byContradiction (fun hna =>
          hfalse (fun ha' => False.elim (hna ha')))
      have hnb : ¬ b.eval v := fun hbt => hfalse (fun _ => hbt)
      have hpra := ha.1 hat
      have hnprb := hB.2 hnb
      apply hilbert_deduction
      have hpa : Hilbert (a.imp b :: Γ) a :=
        hilbert_weaken hpra (fun q hq => List.mem_cons_of_mem _ hq)
      have hpb : Hilbert (a.imp b :: Γ) b.neg :=
        hilbert_weaken hnprb (fun q hq => List.mem_cons_of_mem _ hq)
      have hab : Hilbert (a.imp b :: Γ) (a.imp b) :=
        Hilbert.assumption (by simp)
      exact Hilbert.mp (Hilbert.mp hpa hab) hpb

/-- Only the valuation's finite prefix determines its literal context. -/
theorem valuationContext_congr (v w : ℕ → Prop) (n : ℕ)
    (h : ∀ i < n, v i ↔ w i) :
    valuationContext v n = valuationContext w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [valuationContext, valuationContext, ih (fun i hi => h i (by omega))]
    congr 1
    by_cases hnv : v n
    · rw [valuationLiteral_of_true v n hnv,
        valuationLiteral_of_true w n ((h n (by omega)).mp hnv)]
    · have hnw : ¬ w n := fun h' => hnv ((h n (by omega)).mpr h')
      rw [valuationLiteral_of_false v n hnv, valuationLiteral_of_false w n hnw]

/-- The literal context really is satisfied by its own valuation. -/
theorem valuationContext_sound (v : ℕ → Prop) (n : ℕ) :
    ∀ q ∈ valuationContext v n, q.eval v := by
  induction n with
  | zero => simp [valuationContext]
  | succ n ih =>
    intro q hq
    rw [valuationContext] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · by_cases hv : v n
      · rw [valuationLiteral_of_true v n hv]
        exact hv
      · rw [valuationLiteral_of_false v n hv]
        exact hv
    · exact ih q hq

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Classical elimination of the two cases p and ¬p. -/
theorem hilbert_cases {Γ : List Formula} {p r : Formula}
    (h1 : Hilbert Γ (p.imp r)) (h2 : Hilbert Γ (p.neg.imp r)) : Hilbert Γ r := by
  have hn : Hilbert (p :: r.neg :: Γ) r.neg :=
    .assumption (List.mem_cons_of_mem _ (by simp))
  have hp : Hilbert (p :: r.neg :: Γ) p := .assumption (by simp)
  have hh1 : Hilbert (p :: r.neg :: Γ) (p.imp r) :=
    hilbert_weaken h1 (by intro a ha; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  have hbot : Hilbert (p :: r.neg :: Γ) .bot := .mp (.mp hp hh1) hn
  have hnp : Hilbert (r.neg :: Γ) p.neg := hilbert_deduction hbot
  have hh2 : Hilbert (r.neg :: Γ) (p.neg.imp r) :=
    hilbert_weaken h2 (by intro a ha; exact List.mem_cons_of_mem _ ha)
  have hnr : Hilbert (r.neg :: Γ) r.neg := .assumption (by simp)
  have hb : Hilbert (r.neg :: Γ) .bot := .mp (.mp hnp hh2) hnr
  exact .mp (hilbert_deduction hb) (hilbert_dne Γ r)

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Remove the truth-value hypotheses one variable at a time. -/
theorem hilbert_literal_elimination (p : Formula) (n : ℕ)
    (H : ∀ v : ℕ → Prop, Hilbert (valuationContext v n) p) : Hilbert [] p := by
  classical
  induction n with
  | zero => exact H (fun _ => False)
  | succ n ih =>
    apply ih
    intro v
    let v₁ : ℕ → Prop := fun i => if i = n then True else v i
    let v₀ : ℕ → Prop := fun i => if i = n then False else v i
    have hc₁ : valuationContext v₁ n = valuationContext v n :=
      valuationContext_congr _ _ n (by intro i hi; simp [v₁, Nat.ne_of_lt hi])
    have hc₀ : valuationContext v₀ n = valuationContext v n :=
      valuationContext_congr _ _ n (by intro i hi; simp [v₀, Nat.ne_of_lt hi])
    have h₁ := H v₁
    have h₀ := H v₀
    simp only [valuationContext] at h₁ h₀
    have hp : valuationLiteral v₁ n = Formula.var n := by simp [valuationLiteral, v₁]
    have hn : valuationLiteral v₀ n = (Formula.var n).neg := by simp [valuationLiteral, v₀]
    rw [hc₁, hp] at h₁
    rw [hc₀, hn] at h₀
    exact hilbert_cases (hilbert_deduction h₁) (hilbert_deduction h₀)

/-- Semantic tautologies have finite derivations using only the frozen Frege schemes. -/
theorem hilbert_complete (p : Formula) (h : p.Tautology) : Hilbert [] p := by
  obtain ⟨n, hn⟩ := p.exists_bounded
  exact hilbert_literal_elimination p n (fun v => (hilbert_eval_signed v p n hn).1 (h v))

/-- The literal frozen EFProof predicate is complete, without using extension. -/
theorem efrege_complete (p : Formula) (h : p.Tautology) : ∃ Γ : List Formula, EFProof p Γ :=
  hilbert_to_efProof (hilbert_complete p h)

/-- Completeness holds even without extension lines. -/
theorem plainFrege_complete (p : Formula) (h : p.Tautology) :
    ∃ Γ : List Formula, PlainFrege Γ ∧ p ∈ Γ :=
  hilbert_to_plain_proof (hilbert_complete p h)

/-- Soundness and completeness of the literal frozen EFProof predicate. -/
theorem efrege_sound_and_complete (p : Formula) :
    p.Tautology ↔ (∃ Γ : List Formula, EFProof p Γ) := by
  constructor
  · exact efrege_complete p
  · rintro ⟨Γ, hΓ⟩
    exact efrege_sound hΓ

/-- The lower-bound witness always has a finite proof, not merely an empty proof fiber. -/
theorem efrege_lower_bound_nonvacuous (h : ExtendedFregeLowerBound)
    (d a : ℕ) (ha : 0 < a) :
    ∃ p : Formula, p.Tautology ∧ (∃ Γ : List Formula, EFProof p Γ) ∧
      ∀ Γ : List Formula, EFProof p Γ → a * (p.size + 1)^d < (Γ.map Formula.size).sum := by
  obtain ⟨p, ht, hlength⟩ := h d a ha
  exact ⟨p, ht, efrege_complete p ht, hlength⟩

/-- An exactly equivalent challenge whose hard instances have a finite EF proof. -/
theorem extendedFregeLowerBound_iff_nonvacuous :
    ExtendedFregeLowerBound ↔
      ∀ d a : ℕ, 0 < a → ∃ p : Formula, p.Tautology ∧ (∃ Γ : List Formula, EFProof p Γ) ∧
        ∀ Γ : List Formula, EFProof p Γ → a * (p.size + 1)^d < (Γ.map Formula.size).sum := by
  constructor
  · intro h d a ha
    exact efrege_lower_bound_nonvacuous h d a ha
  · intro h d a ha
    obtain ⟨p, ht, _, hlength⟩ := h d a ha
    exact ⟨p, ht, hlength⟩

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Constant-size formulas for gates, using the frozen implication/bottom language. -/
def BoolGate.formula {I : Type} {k : ℕ} (inputs : I → Formula)
    (wires : Fin k → Formula) : BoolGate I k → Formula
  | .input i => inputs i
  | .const b => if b then Formula.bot.neg else Formula.bot
  | .neg i => (wires i).neg
  | .conj i j => ((wires i).imp (wires j).neg).neg
  | .disj i j => (wires i).neg.imp (wires j)

theorem boolGate_formula_eval {I : Type} {k : ℕ} (g : BoolGate I k)
    (inputs : I → Formula) (wires : Fin k → Formula) (x : I → Bool) (b : Fin k → Bool)
    (v : ℕ → Prop) (hx : ∀ i, (inputs i).eval v ↔ x i = true)
    (hw : ∀ i, (wires i).eval v ↔ b i = true) :
    (g.formula inputs wires).eval v ↔ g.eval x b = true := by
  cases g with
  | input i => exact hx i
  | const c => cases c <;> simp [BoolGate.formula, BoolGate.eval, Formula.eval, Formula.neg]
  | neg i =>
    simp only [BoolGate.formula, BoolGate.eval, Formula.eval, Formula.neg, hw]
    cases b i <;> simp
  | conj i j =>
    simp only [BoolGate.formula, BoolGate.eval, Formula.eval, Formula.neg, hw]
    cases b i <;> cases b j <;> simp
  | disj i j =>
    simp only [BoolGate.formula, BoolGate.eval, Formula.eval, Formula.neg, hw]
    cases b i <;> cases b j <;> simp

theorem boolGate_formula_bounded {I : Type} {k : ℕ} (g : BoolGate I k)
    (inputs : I → Formula) (wires : Fin k → Formula) (N : ℕ)
    (hx : ∀ i, (inputs i).Bounded N) (hw : ∀ i, (wires i).Bounded N) :
    (g.formula inputs wires).Bounded N := by
  cases g with
  | const b => cases b <;> simp [BoolGate.formula, Formula.neg, Formula.Bounded]
  | input i => exact hx i
  | neg i => simp [BoolGate.formula, Formula.neg, Formula.Bounded, hw]
  | conj i j => simp [BoolGate.formula, Formula.neg, Formula.Bounded, hw]
  | disj i j => simp [BoolGate.formula, Formula.neg, Formula.Bounded, hw]

/-- Each gate body reads only older wire variables and original input variables. -/
def tseitinGateBody {n k : ℕ} (g : BoolGate (Fin n) k) : Formula :=
  g.formula (fun i => .var i.val) (fun i => .var (n+i.val))

theorem tseitinGateBody_bounded {n k : ℕ} (g : BoolGate (Fin n) k) :
    (tseitinGateBody g).Bounded (n+k) := by
  apply boolGate_formula_bounded
  · intro i
    change i.val < n+k
    exact i.isLt.trans_le (Nat.le_add_right _ _)
  · intro i
    change n+i.val < n+k
    exact Nat.add_lt_add_left i.isLt n

theorem tseitinGateBody_size {n k : ℕ} (g : BoolGate (Fin n) k) :
    (tseitinGateBody g).size ≤ 7 := by
  cases g with
  | const b => cases b <;> simp [tseitinGateBody, BoolGate.formula, Formula.neg, Formula.size]
  | input _ => simp [tseitinGateBody, BoolGate.formula, Formula.size]
  | neg _ => simp [tseitinGateBody, BoolGate.formula, Formula.neg, Formula.size]
  | conj _ _ => simp [tseitinGateBody, BoolGate.formula, Formula.neg, Formula.size]
  | disj _ _ => simp [tseitinGateBody, BoolGate.formula, Formula.neg, Formula.size]

theorem formula_equiv_exact_size (p q : Formula) :
    (p.equiv q).size = 7 + 2*p.size + 2*q.size := by
  simp [Formula.equiv, Formula.neg, Formula.size]
  omega

/-- The fresh variable n+k encodes precisely gate k; the list is in the frozen
reverse chronological Extended Frege convention. There is one extension line per gate. -/
def BoolCircuit.tseitin {n : ℕ} : {s : ℕ} → BoolCircuit (Fin n) s → List Formula
  | _, .nil => []
  | k+1, .snoc c g => (Formula.var (n+k)).equiv (tseitinGateBody g) :: c.tseitin

theorem tseitin_extendedFrege {n s : ℕ} (c : BoolCircuit (Fin n) s) :
    ExtendedFrege n (n+s) c.tseitin := by
  induction c with
  | nil => exact .nil
  | @snoc k c g ih =>
    exact ExtendedFrege.extend ih (tseitinGateBody_bounded g)

theorem tseitin_length {n s : ℕ} (c : BoolCircuit (Fin n) s) :
    c.tseitin.length = s := by
  induction c with
  | nil => rfl
  | snoc c g ih => simp [BoolCircuit.tseitin, ih]

theorem tseitin_total_size {n s : ℕ} (c : BoolCircuit (Fin n) s) :
    (c.tseitin.map Formula.size).sum ≤ 23*s := by
  induction c with
  | nil => simp [BoolCircuit.tseitin]
  | @snoc k c g ih =>
    simp only [BoolCircuit.tseitin,List.map_cons,List.sum_cons,formula_equiv_exact_size,Formula.size]
    have hg := tseitinGateBody_size g
    omega

theorem tseitin_gate_body_eval {n k : ℕ} (g : BoolGate (Fin n) k)
    (x : Fin n → Bool) (b : Fin k → Bool) (v : ℕ → Prop)
    (hx : ∀ i : Fin n, v i.val ↔ x i = true)
    (hw : ∀ i : Fin k, v (n+i.val) ↔ b i = true) :
    (tseitinGateBody g).eval v ↔ g.eval x b = true :=
  boolGate_formula_eval g _ _ x b v hx hw

/-- Every satisfying model of the extension list must assign each wire its actual
Boolean-circuit value. This follows by induction on the causal wire order. -/
theorem tseitin_wire_iff {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (v : ℕ → Prop)
    (hx : ∀ i : Fin n, v i.val ↔ x i = true)
    (hv : ∀ p ∈ c.tseitin, p.eval v) (i : Fin s) :
    v (n+i.val) ↔ c.eval x i = true := by
  induction c with
  | nil => exact Fin.elim0 i
  | @snoc k c g ih =>
    have hold : ∀ p ∈ c.tseitin, p.eval v := fun p hp =>
      hv p (List.mem_cons_of_mem _ hp)
    have hw : ∀ j : Fin k, v (n+j.val) ↔ c.eval x j = true :=
      ih hold
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hline := hv ((Formula.var (n+k)).equiv (tseitinGateBody g)) (by
        simp [BoolCircuit.tseitin])
      have he := (Formula.eval_equiv (.var (n+k)) (tseitinGateBody g) v).mp hline
      change v (n+k) ↔ (tseitinGateBody g).eval v at he
      change v (n+k) ↔ (BoolCircuit.eval x (.snoc c g) (Fin.last k)) = true
      simp only [BoolCircuit.eval, Fin.lastCases_last]
      exact he.trans (tseitin_gate_body_eval g x (c.eval x) v hx hw)
    · simpa only [Fin.val_castSucc, BoolCircuit.eval, Fin.lastCases_castSucc] using hw j

def tseitinModel {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (i : ℕ) : Prop :=
  if hi : i<n then x ⟨i,hi⟩ = true
  else if hj : i<n+s then c.eval x ⟨i-n,by omega⟩ = true
  else False

theorem tseitinModel_input {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (i : Fin n) :
    tseitinModel c x i.val ↔ x i = true := by
  simp [tseitinModel,i.isLt]

theorem tseitinModel_wire {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (i : Fin s) :
    tseitinModel c x (n+i.val) ↔ c.eval x i = true := by
  have h : ¬ n+i.val<n := by omega
  have h' : n+i.val<n+s := by have := i.isLt; omega
  simp [tseitinModel,h,h']

theorem tseitin_model_exists {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) :
    ∃ v : ℕ → Prop, (∀ i : Fin n, v i.val ↔ x i = true) ∧
      ∀ p ∈ c.tseitin, p.eval v := by
  obtain ⟨v,hagree,htrue⟩ :=
    (tseitin_extendedFrege c).model_extension (tseitinModel c x)
  refine ⟨v,?_ ,htrue⟩
  intro i
  exact (hagree i.val i.isLt).trans (tseitinModel_input c x i)

theorem tseitin_model_unique {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (v w : ℕ → Prop)
    (hx : ∀ i : Fin n, v i.val ↔ x i = true)
    (hx' : ∀ i : Fin n, w i.val ↔ x i = true)
    (hv : ∀ p ∈ c.tseitin, p.eval v) (hw : ∀ p ∈ c.tseitin, p.eval w) :
    ∀ i < n+s, v i ↔ w i := by
  intro i hi
  by_cases hin : i<n
  · exact (hx ⟨i,hin⟩).trans (hx' ⟨i,hin⟩).symm
  · let j : Fin s := ⟨i-n,by omega⟩
    have he : n+j.val=i := by dsimp [j]; omega
    rw [← he]
    exact (tseitin_wire_iff c x v hx hv j).trans (tseitin_wire_iff c x w hx' hw j).symm

/-- The explicit computationally natural assignment satisfies all extension lines. -/
theorem tseitinModel_satisfies {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) : ∀ p ∈ c.tseitin, p.eval (tseitinModel c x) := by
  obtain ⟨v,hx,hv⟩ := tseitin_model_exists c x
  have hagree : ∀ i<n+s, tseitinModel c x i ↔ v i := by
    intro i hi
    by_cases hin : i<n
    · exact (tseitinModel_input c x ⟨i,hin⟩).trans (hx ⟨i,hin⟩).symm
    · let j : Fin s := ⟨i-n,by omega⟩
      have he : n+j.val=i := by dsimp [j]; omega
      rw [← he]
      exact (tseitinModel_wire c x j).trans (tseitin_wire_iff c x v hx hv j).symm
  intro p hp
  have hbounded := (tseitin_extendedFrege c).bounds.2 p hp
  exact (Formula.eval_congr hbounded hagree).mpr (hv p hp)

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem hilbert_deduction_iff {Γ : List Formula} {a b : Formula} :
    Hilbert (a::Γ) b ↔ Hilbert Γ (a.imp b) := by
  constructor
  · exact hilbert_deduction
  · intro h
    exact .mp (.assumption (by simp))
      (hilbert_weaken h (fun q hq => List.mem_cons_of_mem _ hq))

/-- A finite premise list encoded as a right-associated implication. -/
def Formula.impChain : List Formula → Formula → Formula
  | [], p => p
  | a::Γ, p => a.imp (Formula.impChain Γ p)

theorem formula_impChain_eval (Γ : List Formula) (p : Formula) (v : ℕ→Prop) :
    (Formula.impChain Γ p).eval v ↔ ((∀ q∈Γ, q.eval v) → p.eval v) := by
  induction Γ with
  | nil => simp [Formula.impChain]
  | cons a Γ ih =>
    simp only [Formula.impChain,Formula.eval,ih]
    constructor
    · intro h hall
      exact h (hall a (by simp)) (fun q hq => hall q (by simp [hq]))
    · intro h ha hall
      apply h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ha
      · exact hall q hq

theorem hilbert_impChain_elim {Δ : List Formula} (Γ : List Formula) (p : Formula)
    (hsub : ∀ q∈Γ, q∈Δ)
    (h : Hilbert Δ (Formula.impChain Γ p)) : Hilbert Δ p := by
  induction Γ with
  | nil => exact h
  | cons a Γ ih =>
    have ha : Hilbert Δ a := .assumption (hsub a (by simp))
    have hp : Hilbert Δ (Formula.impChain Γ p) := .mp ha h
    exact ih (fun q hq => hsub q (by simp [hq])) hp

/-- Strong completeness for finite premises, with exactly the frozen Hilbert
schemata and modus ponens. -/
theorem hilbert_sound_and_complete_finite (Γ : List Formula) (p : Formula) :
    Hilbert Γ p ↔ ∀ v : ℕ→Prop, (∀ q∈Γ, q.eval v) → p.eval v := by
  constructor
  · exact hilbert_sound
  · intro h
    have ht : (Formula.impChain Γ p).Tautology :=
      fun v => (formula_impChain_eval Γ p v).mpr (h v)
    have hc := hilbert_complete _ ht
    have hw : Hilbert Γ (Formula.impChain Γ p) :=
      hilbert_weaken hc (by simp)
    exact hilbert_impChain_elim Γ p (fun _ hq => hq) hw

/-- Ordinary (extension-free) Frege proves exactly the same tautologies as EF,
with no implication about the relative lengths of shortest proofs. -/
theorem plainFrege_sound_and_complete (p : Formula) :
    p.Tautology ↔ ∃ Γ : List Formula, PlainFrege Γ ∧ p∈Γ := by
  constructor
  · exact plainFrege_complete p
  · rintro ⟨Γ,hΓ,hp⟩
    exact efrege_sound (plainFrege_to_efProof hΓ hp)

theorem extendedFregeLowerBound_implies_plain_nonvacuous (h : ExtendedFregeLowerBound)
    (d a : ℕ) (ha : 0<a) :
    ∃ p : Formula, p.Tautology ∧ (∃ Γ : List Formula, PlainFrege Γ ∧ p∈Γ) ∧
      ∀ Γ : List Formula, PlainFrege Γ → p∈Γ →
        a*(p.size+1)^d < (Γ.map Formula.size).sum := by
  obtain ⟨p,ht,hl⟩ := extendedFregeLowerBound_implies_plain h d a ha
  exact ⟨p,ht,plainFrege_complete p ht,hl⟩

theorem hilbert_deduction_replay_context {Γ Θ : List Formula} {a b : Formula}
    {n k : ℕ} (h : Hilbert (a::Γ) b) (hΘ : ExtendedFrege n k Θ)
    (hΓ : ∀ q∈Γ, q∈Θ) (hb : Formula.Bounded k (a.imp b)) :
    ∃ Ω : List Formula, ExtendedFrege n k Ω ∧ (a.imp b)∈Ω ∧
      ∀ q∈Θ, q∈Ω :=
  hilbert_replay_context (hilbert_deduction h) hΘ hΓ hb

/-- Actual tree unrolling of the frozen gate DAG, deliberately duplicating
a formula every time its wire is referenced. -/
def BoolCircuit.treeFormula {n : ℕ} : {s : ℕ} → BoolCircuit (Fin n) s → Fin s → Formula
  | _, .nil => Fin.elim0
  | _, .snoc c g =>
    Fin.lastCases (g.formula (fun i => .var i.val) (treeFormula c)) (treeFormula c)

theorem boolCircuit_treeFormula_eval {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (v : ℕ → Prop)
    (hv : ∀ i : Fin n, v i.val ↔ x i = true) (i : Fin s) :
    (c.treeFormula i).eval v ↔ c.eval x i = true := by
  induction c with
  | nil => exact Fin.elim0 i
  | @snoc k c g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [BoolCircuit.treeFormula, BoolCircuit.eval, Fin.lastCases_last]
      exact boolGate_formula_eval g _ _ x (c.eval x) v hv ih
    · simpa only [BoolCircuit.treeFormula,BoolCircuit.eval,Fin.lastCases_castSucc] using ih j

/-- One input wire followed by repeated binary reuse of the preceding wire. -/
def repeatedConjCircuit : (k : ℕ) → BoolCircuit (Fin 1) (k+1)
  | 0 => .snoc .nil (.input 0)
  | k+1 => .snoc (repeatedConjCircuit k) (.conj (Fin.last k) (Fin.last k))

theorem repeatedConjCircuit_tree_size_exact (k : ℕ) :
    ((repeatedConjCircuit k).treeFormula (Fin.last k)).size + 5 = 6*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [repeatedConjCircuit,BoolCircuit.treeFormula,Fin.lastCases_last,
      BoolGate.formula,Formula.neg,Formula.size,pow_succ]
    omega

theorem repeatedConjCircuit_tree_size_lower (k : ℕ) :
    2^k ≤ ((repeatedConjCircuit k).treeFormula (Fin.last k)).size := by
  have h := repeatedConjCircuit_tree_size_exact k
  have hpos : 0<2^k := Nat.pow_pos (by decide)
  omega

/-- The example is a tree-expansion lower bound, not a Boolean formula
complexity lower bound: its Boolean function is simply the input bit. -/
theorem repeatedConjCircuit_function (k : ℕ) (x : Fin 1→Bool) :
    (repeatedConjCircuit k).eval x (Fin.last k) = x 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatedConjCircuit,BoolCircuit.eval,Fin.lastCases_last,BoolGate.eval,ih]
    cases x 0 <;> rfl

/-- Uniqueness of a model extension is only meaningful on the finite
bound of active variables. Outside that bound any valuation may change. -/
theorem extendedFrege_outside_bound_not_unique {n k : ℕ} {Γ : List Formula}
    (h : ExtendedFrege n k Γ) (w : ℕ→Prop) :
    ∃ w' : ℕ→Prop, w' ≠ w ∧ (∀ i<k, w' i ↔ w i) ∧
      ∀ p ∈ Γ, p.eval w' ↔ p.eval w := by
  let w' : ℕ→Prop := fun i => if i=k then ¬w i else w i
  have hagree : ∀ i<k, w' i ↔ w i := by
    intro i hi
    simp [w',Nat.ne_of_lt hi]
  refine ⟨w',?_,hagree,?_⟩
  · intro heq
    have hval := congrFun heq k
    have hcontra : (¬w k) = w k := by
      change (if k=k then ¬w k else w k) = w k at hval
      simp only [ite_true] at hval
      exact hval
    by_cases hw : w k
    · exact (Eq.mpr hcontra hw) hw
    · exact hw (Eq.mp hcontra hw)
  · intro p hp
    exact Formula.eval_congr (h.bounds.2 p hp) hagree

theorem repeatedConjCircuit_tseitin_size_exact (k : ℕ) :
    ((repeatedConjCircuit k).tseitin.map Formula.size).sum = 11+23*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [repeatedConjCircuit,BoolCircuit.tseitin,List.map_cons,List.sum_cons,
      formula_equiv_exact_size,tseitinGateBody,BoolGate.formula,Formula.neg,Formula.size,ih]
    omega

theorem repeatedConjCircuit_tseitin_compression (k : ℕ) :
    ExtendedFrege 1 (1+(k+1)) (repeatedConjCircuit k).tseitin ∧
      ((repeatedConjCircuit k).tseitin.map Formula.size).sum = 11+23*k ∧
      2^k ≤ ((repeatedConjCircuit k).treeFormula (Fin.last k)).size := by
  exact ⟨tseitin_extendedFrege _, repeatedConjCircuit_tseitin_size_exact k,
    repeatedConjCircuit_tree_size_lower k⟩

/-- Fixing unused variables to false selects a genuinely unique full valuation;
without that convention only the active finite restriction is unique. -/
theorem tseitinModel_unique_normalized {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (w : ℕ→Prop)
    (hx : ∀ i : Fin n, w i.val ↔ x i = true)
    (hw : ∀ p ∈ c.tseitin, p.eval w)
    (hout : ∀ i≥n+s, ¬w i) : w = tseitinModel c x := by
  funext i
  apply propext
  by_cases hi : i<n+s
  · exact tseitin_model_unique c x w (tseitinModel c x) hx
      (tseitinModel_input c x) hw (tseitinModel_satisfies c x) i hi
  · have hn : ¬i<n := by omega
    simp [tseitinModel,hi,hn,hout i (by omega)]

theorem boolCircuit_treeFormula_bounded {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (i : Fin s) : (c.treeFormula i).Bounded n := by
  induction c with
  | nil => exact Fin.elim0 i
  | @snoc k c g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [BoolCircuit.treeFormula,Fin.lastCases_last]
      exact boolGate_formula_bounded g _ _ n (fun j => j.isLt) ih
    · simpa only [BoolCircuit.treeFormula,Fin.lastCases_castSucc] using ih j

end NextRiemannChallenge
