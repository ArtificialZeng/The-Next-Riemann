module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.ProofSystemFoundations

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

/-- A tree proof instruction in the frozen closed Hilbert calculus. -/
inductive TreeHilbertOp where
  | ax1 : Formula → Formula → TreeHilbertOp
  | ax2 : Formula → Formula → Formula → TreeHilbertOp
  | ax3 : Formula → Formula → TreeHilbertOp
  | mp : TreeHilbertOp

/-- Each opcode is two bits, followed by zero, two or three exactly
self-delimiting frozen formula words. -/
def treeHilbertEncodeOp : TreeHilbertOp → List Bool
  | .ax1 p q => [false,false] ++ encodeFormula p ++ encodeFormula q
  | .ax2 p q r => [false,true] ++ encodeFormula p ++ encodeFormula q ++ encodeFormula r
  | .ax3 p q => [true,false] ++ encodeFormula p ++ encodeFormula q
  | .mp => [true,true]

def treeHilbertEncode : List TreeHilbertOp → List Bool
  | [] => []
  | op::ops => treeHilbertEncodeOp op ++ treeHilbertEncode ops

/-- The formula stack is written newest-first. The top premise of MP is A;
the next premise must be A→B. -/
def treeHilbertStep (op : TreeHilbertOp) (s : List Formula) : Option (List Formula) :=
  match op with
  | .ax1 p q => some (p.imp (q.imp p) :: s)
  | .ax2 p q r => some (((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r))) :: s)
  | .ax3 p q => some (((p.neg.imp q.neg).imp (q.imp p)) :: s)
  | .mp => match s with
    | p :: (.imp p' q) :: rest => if p = p' then some (q :: rest) else none
    | _ => none

def treeHilbertRun : List TreeHilbertOp → List Formula → Option (List Formula)
  | [], s => some s
  | op::ops,s => do
    let t ← treeHilbertStep op s
    treeHilbertRun ops t

theorem treeHilbertRun_append (a b : List TreeHilbertOp) (s : List Formula) :
    treeHilbertRun (a++b) s = (treeHilbertRun a s).bind (treeHilbertRun b) := by
  induction a generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases hs : treeHilbertStep op s with
    | none => simp [treeHilbertRun,hs]
    | some t => simp [treeHilbertRun,hs,ih]

/-- Each instruction preserves the invariant that every stack element has
an actual closed Hilbert derivation. -/
theorem treeHilbertStep_closed {op : TreeHilbertOp} {s t : List Formula}
    (h : treeHilbertStep op s = some t) (hs : ∀ p∈s, Hilbert [] p) :
    ∀ p∈t, Hilbert [] p := by
  cases op with
  | ax1 p q =>
    simp [treeHilbertStep] at h
    subst t
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .ax1 p q
    · exact hs f hf
  | ax2 p q r =>
    simp [treeHilbertStep] at h
    subst t
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .ax2 p q r
    · exact hs f hf
  | ax3 p q =>
    simp [treeHilbertStep] at h
    subst t
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact .ax3 p q
    · exact hs f hf
  | mp =>
    cases s with
    | nil => simp [treeHilbertStep] at h
    | cons x s =>
      cases s with
      | nil => simp [treeHilbertStep] at h
      | cons y rest =>
        cases y with
        | bot => simp [treeHilbertStep] at h
        | var i => simp [treeHilbertStep] at h
        | imp a b =>
          by_cases he : x = a
          · subst x
            simp [treeHilbertStep] at h
            subst t
            intro f hf
            rcases List.mem_cons.mp hf with rfl | hf
            · exact .mp (hs a (by simp)) (hs (a.imp f) (by simp))
            · exact hs f (by simp [hf])
          · simp [treeHilbertStep,he] at h

theorem treeHilbertRun_closed {ops : List TreeHilbertOp} {s t : List Formula}
    (h : treeHilbertRun ops s = some t) (hs : ∀ p∈s, Hilbert [] p) :
    ∀ p∈t, Hilbert [] p := by
  induction ops generalizing s with
  | nil =>
    simp [treeHilbertRun] at h
    subst t
    exact hs
  | cons op ops ih =>
    cases he : treeHilbertStep op s with
    | none => simp [treeHilbertRun,he] at h
    | some u =>
      simp [treeHilbertRun,he] at h
      exact ih h (treeHilbertStep_closed he hs)

/-- Postfix tree certificates exist for every closed Hilbert derivation.
They work with any untouched stack suffix, so MP requires no indexing. -/
theorem treeHilbertRun_complete {p : Formula} (h : Hilbert [] p) :
    ∃ ops : List TreeHilbertOp, ∀ s, treeHilbertRun ops s = some (p::s) := by
  induction h with
  | assumption hp => simp at hp
  | ax1 p q => exact ⟨[.ax1 p q], fun _ => rfl⟩
  | ax2 p q r => exact ⟨[.ax2 p q r], fun _ => rfl⟩
  | ax3 p q => exact ⟨[.ax3 p q], fun _ => rfl⟩
  | @mp p q _ _ ihp ihpq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihpq
    refine ⟨b++(a++[.mp]), ?_⟩
    intro s
    rw [treeHilbertRun_append, hb, Option.bind_some, treeHilbertRun_append, ha, Option.bind_some]
    simp [treeHilbertRun,treeHilbertStep]

/-- A fuel-bounded raw prefix decoder for one instruction. It consumes
exactly each formula field rather than searching for a bit delimiter. -/
def treeHilbertDecodeOp (fuel : ℕ) : List Bool → Option (TreeHilbertOp × List Bool)
  | false::false::rest => do
    let (p,t) ← decodeFormulaPrefix fuel rest
    let (q,u) ← decodeFormulaPrefix fuel t
    pure (.ax1 p q,u)
  | false::true::rest => do
    let (p,t) ← decodeFormulaPrefix fuel rest
    let (q,u) ← decodeFormulaPrefix fuel t
    let (r,v) ← decodeFormulaPrefix fuel u
    pure (.ax2 p q r,v)
  | true::false::rest => do
    let (p,t) ← decodeFormulaPrefix fuel rest
    let (q,u) ← decodeFormulaPrefix fuel t
    pure (.ax3 p q,u)
  | true::true::rest => some (.mp,rest)
  | _ => none

theorem treeHilbertDecodeOp_roundtrip (op : TreeHilbertOp) (fuel : ℕ)
    (rest : List Bool) (hf : (treeHilbertEncodeOp op).length ≤ fuel) :
    treeHilbertDecodeOp fuel (treeHilbertEncodeOp op ++ rest) = some (op,rest) := by
  have hb (p : Formula) : p.size ≤ (encodeFormula p).length := by
    rw [encodeFormula_exact_length]
    omega
  cases op with
  | ax1 p q =>
    simp only [treeHilbertEncodeOp,List.length_append,List.length_cons,List.length_nil] at hf
    have hp : p.size ≤ fuel := by have := hb p; omega
    have hq : q.size ≤ fuel := by have := hb q; omega
    simp [treeHilbertEncodeOp,List.append_assoc,treeHilbertDecodeOp,
      decodeFormulaPrefix_roundtrip p fuel _ hp,decodeFormulaPrefix_roundtrip q fuel _ hq]
  | ax2 p q r =>
    simp only [treeHilbertEncodeOp,List.length_append,List.length_cons,List.length_nil] at hf
    have hp : p.size ≤ fuel := by have := hb p; omega
    have hq : q.size ≤ fuel := by have := hb q; omega
    have hr : r.size ≤ fuel := by have := hb r; omega
    simp [treeHilbertEncodeOp,List.append_assoc,treeHilbertDecodeOp,
      decodeFormulaPrefix_roundtrip p fuel _ hp,decodeFormulaPrefix_roundtrip q fuel _ hq,
      decodeFormulaPrefix_roundtrip r fuel _ hr]
  | ax3 p q =>
    simp only [treeHilbertEncodeOp,List.length_append,List.length_cons,List.length_nil] at hf
    have hp : p.size ≤ fuel := by have := hb p; omega
    have hq : q.size ≤ fuel := by have := hb q; omega
    simp [treeHilbertEncodeOp,List.append_assoc,treeHilbertDecodeOp,
      decodeFormulaPrefix_roundtrip p fuel _ hp,decodeFormulaPrefix_roundtrip q fuel _ hq]
  | mp => rfl

/-- Both budgets come from the actual input length. No unbounded recursive
search is used, and truncated or junk instruction streams reject. -/
def treeHilbertDecode (fuel : ℕ) : ℕ → List Bool → Option (List TreeHilbertOp)
  | _, [] => some []
  | 0, _::_ => none
  | n+1, w => do
    let (op,t) ← treeHilbertDecodeOp fuel w
    let ops ← treeHilbertDecode fuel n t
    pure (op::ops)

theorem treeHilbertEncodeOp_length_ge_two (op : TreeHilbertOp) :
    2 ≤ (treeHilbertEncodeOp op).length := by
  cases op <;> simp [treeHilbertEncodeOp]

theorem treeHilbertEncode_length (ops : List TreeHilbertOp) :
    ops.length ≤ (treeHilbertEncode ops).length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have := treeHilbertEncodeOp_length_ge_two op
    simp only [treeHilbertEncode,List.length_cons,List.length_append]
    omega

theorem treeHilbertDecode_roundtrip (ops : List TreeHilbertOp) (fuel n : ℕ)
    (hf : (treeHilbertEncode ops).length ≤ fuel) (hn : ops.length ≤ n) :
    treeHilbertDecode fuel n (treeHilbertEncode ops) = some ops := by
  induction ops generalizing n with
  | nil => cases n <;> rfl
  | cons op ops ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ho : (treeHilbertEncodeOp op).length ≤ fuel := by
        simp [treeHilbertEncode] at hf
        omega
      have ht : (treeHilbertEncode ops).length ≤ fuel := by
        simp [treeHilbertEncode] at hf
        omega
      have hnt : ops.length ≤ n := by simpa using hn
      have h := treeHilbertDecodeOp_roundtrip op fuel (treeHilbertEncode ops) ho
      have hh := ih n ht hnt
      cases op <;> simp_all [treeHilbertEncode,treeHilbertEncodeOp,treeHilbertDecode]

/-- Exact total raw-word output. Every failure and non-singleton stack
uses the same known tautology. No complexity claim is implied by this definition. -/
def treeHilbertCandidate (w : List Bool) : List Bool :=
  match treeHilbertDecode w.length w.length w with
  | some ops =>
    match treeHilbertRun ops [] with
    | some [p] => encodeFormula p
    | _ => encodeFormula (Formula.bot.imp Formula.bot)
  | none => encodeFormula (Formula.bot.imp Formula.bot)

theorem treeHilbertFallback_tautology : (Formula.bot.imp Formula.bot).Tautology := by
  intro v h
  exact h

theorem treeHilbertCandidate_sound (w : List Bool) :
    ∃ p : Formula, p.Tautology ∧ treeHilbertCandidate w = encodeFormula p := by
  cases h : treeHilbertDecode w.length w.length w with
  | none =>
    exact ⟨_,treeHilbertFallback_tautology,by simp [treeHilbertCandidate,h]⟩
  | some ops =>
    cases hs : treeHilbertRun ops [] with
    | none => exact ⟨_,treeHilbertFallback_tautology,by simp [treeHilbertCandidate,h,hs]⟩
    | some s =>
      cases s with
      | nil => exact ⟨_,treeHilbertFallback_tautology,by simp [treeHilbertCandidate,h,hs]⟩
      | cons p s =>
        cases s with
        | cons q s =>
          exact ⟨_,treeHilbertFallback_tautology,by simp [treeHilbertCandidate,h,hs]⟩
        | nil =>
          have hp := treeHilbertRun_closed hs (s:=[]) (by simp) p (by simp)
          exact ⟨p, fun v => hilbert_sound hp v (by simp),by simp [treeHilbertCandidate,h,hs]⟩

theorem treeHilbertCandidate_complete (p : Formula) (h : p.Tautology) :
    ∃ w : List Bool, treeHilbertCandidate w = encodeFormula p := by
  obtain ⟨ops,hop⟩ := treeHilbertRun_complete (hilbert_complete p h)
  refine ⟨treeHilbertEncode ops,?_⟩
  have he := treeHilbertDecode_roundtrip ops (treeHilbertEncode ops).length
    (treeHilbertEncode ops).length (le_refl _) (treeHilbertEncode_length ops)
  simp [treeHilbertCandidate,he,hop]

/-- Actual live stack length in the frozen binary formula encoding. -/
def treeHilbertStackBits (s : List Formula) : ℕ :=
  (s.map fun p => (encodeFormula p).length).sum

theorem treeHilbertStep_workspace {op : TreeHilbertOp} {s t : List Formula}
    (h : treeHilbertStep op s = some t) :
    treeHilbertStackBits t ≤
      treeHilbertStackBits s + 4*(treeHilbertEncodeOp op).length := by
  have hmin (p : Formula) : 2≤(encodeFormula p).length := by
    have := formula_size_at_least_one p
    rw [encodeFormula_exact_length]
    omega
  cases op with
  | ax1 p q =>
    simp [treeHilbertStep] at h
    subst t
    simp [treeHilbertStackBits,treeHilbertEncodeOp,encodeFormula]
    omega
  | ax2 p q r =>
    simp [treeHilbertStep] at h
    subst t
    have hp := hmin p
    have hq := hmin q
    have hr := hmin r
    simp [treeHilbertStackBits,treeHilbertEncodeOp,encodeFormula]
    omega
  | ax3 p q =>
    simp [treeHilbertStep] at h
    subst t
    have hp := hmin p
    have hq := hmin q
    simp [treeHilbertStackBits,treeHilbertEncodeOp,Formula.neg,encodeFormula]
    omega
  | mp =>
    cases s with
    | nil => simp [treeHilbertStep] at h
    | cons x s =>
      cases s with
      | nil => simp [treeHilbertStep] at h
      | cons y rest =>
        cases y with
        | bot => simp [treeHilbertStep] at h
        | var i => simp [treeHilbertStep] at h
        | imp a b =>
          by_cases he : x = a
          · subst x
            simp [treeHilbertStep] at h
            subst t
            simp [treeHilbertStackBits,treeHilbertEncodeOp,encodeFormula]
            omega
          · simp [treeHilbertStep,he] at h

theorem treeHilbertRun_workspace {ops : List TreeHilbertOp} {s t : List Formula}
    (h : treeHilbertRun ops s = some t) :
    treeHilbertStackBits t ≤
      treeHilbertStackBits s + 4*(treeHilbertEncode ops).length := by
  induction ops generalizing s with
  | nil =>
    simp [treeHilbertRun] at h
    subst t
    simp [treeHilbertEncode]
  | cons op ops ih =>
    cases he : treeHilbertStep op s with
    | none => simp [treeHilbertRun,he] at h
    | some u =>
      simp [treeHilbertRun,he] at h
      have h1 := treeHilbertStep_workspace he
      have h2 := ih h
      simp only [treeHilbertEncode,List.length_append]
      omega


/-- Successful parsing of an instruction is *exact*: all consumed bits are
its canonical code, leaving precisely the indicated suffix. -/
theorem treeHilbertDecodeOp_sound (fuel : ℕ) (w : List Bool)
    (op : TreeHilbertOp) (tail : List Bool)
    (h : treeHilbertDecodeOp fuel w = some (op,tail)) :
    w = treeHilbertEncodeOp op ++ tail := by
  cases w with
  | nil => simp [treeHilbertDecodeOp] at h
  | cons a w =>
    cases w with
    | nil => cases a <;> simp [treeHilbertDecodeOp] at h
    | cons b rest =>
      cases a with
      | false =>
        cases b with
        | false =>
          cases hp : decodeFormulaPrefix fuel rest with
          | none => simp [treeHilbertDecodeOp,hp] at h
          | some pp =>
            obtain ⟨p,t⟩ := pp
            cases hq : decodeFormulaPrefix fuel t with
            | none => simp [treeHilbertDecodeOp,hp,hq] at h
            | some qq =>
              obtain ⟨q,u⟩ := qq
              simp [treeHilbertDecodeOp,hp,hq] at h
              obtain ⟨hop,htail⟩ := h
              subst op
              subst tail
              rw [decodeFormulaPrefix_sound fuel rest t p hp,decodeFormulaPrefix_sound fuel t u q hq]
              simp [treeHilbertEncodeOp,List.append_assoc]
        | true =>
          cases hp : decodeFormulaPrefix fuel rest with
          | none => simp [treeHilbertDecodeOp,hp] at h
          | some pp =>
            obtain ⟨p,t⟩ := pp
            cases hq : decodeFormulaPrefix fuel t with
            | none => simp [treeHilbertDecodeOp,hp,hq] at h
            | some qq =>
              obtain ⟨q,u⟩ := qq
              cases hr : decodeFormulaPrefix fuel u with
              | none => simp [treeHilbertDecodeOp,hp,hq,hr] at h
              | some rr =>
                obtain ⟨r,v⟩ := rr
                simp [treeHilbertDecodeOp,hp,hq,hr] at h
                obtain ⟨hop,htail⟩ := h
                subst op
                subst tail
                rw [decodeFormulaPrefix_sound fuel rest t p hp,decodeFormulaPrefix_sound fuel t u q hq,
                    decodeFormulaPrefix_sound fuel u v r hr]
                simp [treeHilbertEncodeOp,List.append_assoc]
      | true =>
        cases b with
        | false =>
          cases hp : decodeFormulaPrefix fuel rest with
          | none => simp [treeHilbertDecodeOp,hp] at h
          | some pp =>
            obtain ⟨p,t⟩ := pp
            cases hq : decodeFormulaPrefix fuel t with
            | none => simp [treeHilbertDecodeOp,hp,hq] at h
            | some qq =>
              obtain ⟨q,u⟩ := qq
              simp [treeHilbertDecodeOp,hp,hq] at h
              obtain ⟨hop,htail⟩ := h
              subst op
              subst tail
              rw [decodeFormulaPrefix_sound fuel rest t p hp,decodeFormulaPrefix_sound fuel t u q hq]
              simp [treeHilbertEncodeOp,List.append_assoc]
        | true =>
          simp [treeHilbertDecodeOp] at h
          obtain ⟨hop,htail⟩ := h
          subst op
          subst tail
          rfl

theorem treeHilbertDecode_sound (fuel n : ℕ) (w : List Bool)
    (ops : List TreeHilbertOp) (h : treeHilbertDecode fuel n w = some ops) :
    w = treeHilbertEncode ops := by
  induction n generalizing w ops with
  | zero =>
    cases w with
    | nil => simp [treeHilbertDecode] at h; subst ops; rfl
    | cons b w => simp [treeHilbertDecode] at h
  | succ n ih =>
    cases w with
    | nil => simp [treeHilbertDecode] at h; subst ops; rfl
    | cons b w =>
      cases he : treeHilbertDecodeOp fuel (b::w) with
      | none => simp [treeHilbertDecode,he] at h
      | some pair =>
        obtain ⟨op,t⟩ := pair
        cases ht : treeHilbertDecode fuel n t with
        | none => simp [treeHilbertDecode,he,ht] at h
        | some ps =>
          simp [treeHilbertDecode,he,ht] at h
          subst ops
          rw [treeHilbertDecodeOp_sound fuel (b::w) op t he, ih t ps ht]
          rfl

theorem treeHilbertDecode_iff (w : List Bool) (ops : List TreeHilbertOp) :
    treeHilbertDecode w.length w.length w = some ops ↔ w = treeHilbertEncode ops := by
  constructor
  · exact treeHilbertDecode_sound w.length w.length w ops
  · rintro rfl
    exact treeHilbertDecode_roundtrip ops _ _ (le_refl _) (treeHilbertEncode_length ops)

/-- Delimiters on a flat physical formula stack also cost space: one per
formula, in addition to the exact frozen formula words. -/
def treeHilbertDelimitedStackBits (s : List Formula) : ℕ :=
  treeHilbertStackBits s + s.length

theorem treeHilbertStackBits_ge_length (s : List Formula) :
    s.length ≤ treeHilbertStackBits s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have hp := formula_size_at_least_one p
    have he := encodeFormula_exact_length p
    simp [treeHilbertStackBits] at ih ⊢
    omega

theorem treeHilbertEncode_append (pre suffix : List TreeHilbertOp) :
    treeHilbertEncode (pre++suffix) =
      treeHilbertEncode pre ++ treeHilbertEncode suffix := by
  induction pre with
  | nil => rfl
  | cons op ps ih => simp [treeHilbertEncode,ih,List.append_assoc]

/-- At every successful prefix, both live content and delimiter count are
linear in the original encoded proof length (independent of tree depth). -/
theorem treeHilbertPrefix_workspace (pre suffix : List TreeHilbertOp) (t : List Formula)
    (h : treeHilbertRun pre [] = some t) :
    treeHilbertDelimitedStackBits t ≤ 8*(treeHilbertEncode (pre++suffix)).length := by
  have hh := treeHilbertRun_workspace h
  have hlen := treeHilbertStackBits_ge_length t
  have hh' : treeHilbertStackBits t ≤ 4*(treeHilbertEncode pre).length := by
    simpa only [treeHilbertStackBits,List.map_nil,List.sum_nil,zero_add] using hh
  rw [treeHilbertEncode_append]
  simp only [List.length_append,treeHilbertDelimitedStackBits]
  omega

theorem treeHilbertMp_workspace_exact (a b : Formula) (s : List Formula) :
    treeHilbertStep .mp (a :: (a.imp b) :: s) = some (b::s) ∧
    treeHilbertStackBits (a :: (a.imp b) :: s) =
      treeHilbertStackBits (b::s) + 2*(encodeFormula a).length + 2 := by
  constructor
  · simp [treeHilbertStep]
  · simp [treeHilbertStackBits,encodeFormula]
    omega


theorem treeHilbertCandidate_of_trace (ops : List TreeHilbertOp) (p : Formula)
    (h : treeHilbertRun ops [] = some [p]) :
    treeHilbertCandidate (treeHilbertEncode ops) = encodeFormula p := by
  have he := (treeHilbertDecode_iff (treeHilbertEncode ops) ops).mpr rfl
  simp [treeHilbertCandidate,he,h]

theorem treeHilbertCandidate_decode_fail (w : List Bool)
    (h : treeHilbertDecode w.length w.length w = none) :
    treeHilbertCandidate w = encodeFormula (Formula.bot.imp Formula.bot) := by
  simp [treeHilbertCandidate,h]

theorem treeHilbertCandidate_empty :
    treeHilbertCandidate [] = encodeFormula (Formula.bot.imp Formula.bot) := rfl

theorem treeHilbertCandidate_underflow :
    treeHilbertCandidate [true,true] = encodeFormula (Formula.bot.imp Formula.bot) := rfl

theorem treeHilbertCandidate_truncated_opcode (b : Bool) :
    treeHilbertCandidate [b] = encodeFormula (Formula.bot.imp Formula.bot) := by
  cases b <;> rfl

theorem treeHilbertCandidate_trailing_incomplete (ops : List TreeHilbertOp) (b : Bool) :
    treeHilbertDecode ((treeHilbertEncode ops)++[b]).length
      ((treeHilbertEncode ops)++[b]).length ((treeHilbertEncode ops)++[b]) = none := by
  -- All instruction codewords have at least two bits, and exact prefix
  -- decoding cannot reinterpret a previous canonical opcode.
  let c := treeHilbertEncode ops
  have hmain : ∀ fuel n, c.length ≤ fuel →
      ops.length < n → treeHilbertDecode fuel n (c++[b]) = none := by
    dsimp [c]
    induction ops with
    | nil =>
      intro fuel n _ hn
      cases n with
      | zero => simp at hn
      | succ n =>
        cases b <;> rfl
    | cons op ops ih =>
      intro fuel n hf hn
      cases n with
      | zero => simp at hn
      | succ n =>
        have ho : (treeHilbertEncodeOp op).length ≤ fuel := by
          simp [treeHilbertEncode] at hf
          omega
        have ht : (treeHilbertEncode ops).length ≤ fuel := by
          simp [treeHilbertEncode] at hf
          omega
        have hnt : ops.length < n := by simpa using hn
        have h := treeHilbertDecodeOp_roundtrip op fuel (treeHilbertEncode ops++[b]) ho
        have hh := ih fuel n ht hnt
        cases op <;> simp_all [treeHilbertEncode,treeHilbertEncodeOp,treeHilbertDecode,List.append_assoc]
  apply hmain
  · simp [c]
  · have := treeHilbertEncode_length ops
    simp
    omega

theorem treeHilbertCandidate_trailing_junk (ops : List TreeHilbertOp) (b : Bool) :
    treeHilbertCandidate (treeHilbertEncode ops ++ [b]) =
      encodeFormula (Formula.bot.imp Formula.bot) :=
  treeHilbertCandidate_decode_fail _ (treeHilbertCandidate_trailing_incomplete ops b)

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- An active raw proof state has an exact typed stack and the unread raw
suffix. None is the absorbing error state. -/
abbrev TreeHilbertState := Option (List Formula × List Bool)

/-- One local inference consumes one raw instruction. An empty suffix is an
idle state, making bounded iteration exact without a separate stopping oracle. -/
def treeHilbertStreamStep : TreeHilbertState → TreeHilbertState
  | none => none
  | some (s,[]) => some (s,[])
  | some (s,b::w) => do
    let (op,t) ← treeHilbertDecodeOp (b::w).length (b::w)
    let u ← treeHilbertStep op s
    pure (u,t)

def treeHilbertStreamRun : ℕ → TreeHilbertState → TreeHilbertState
  | 0,c => c
  | n+1,c => treeHilbertStreamRun n (treeHilbertStreamStep c)

theorem treeHilbertStreamRun_error (n : ℕ) :
    treeHilbertStreamRun n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem treeHilbertStreamRun_idle (n : ℕ) (s : List Formula) :
    treeHilbertStreamRun n (some (s,[])) = some (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- The actual prefix of a canonical instruction is consumed, independent
of the number of bits in the subsequent proof suffix. -/
theorem treeHilbertStreamStep_encode (op : TreeHilbertOp) (s : List Formula)
    (tail : List Bool) :
    treeHilbertStreamStep (some (s,treeHilbertEncodeOp op++tail)) =
      (treeHilbertStep op s).map (fun t => (t,tail)) := by
  have hle : (treeHilbertEncodeOp op).length ≤ (treeHilbertEncodeOp op++tail).length := by simp
  have hd := treeHilbertDecodeOp_roundtrip op (treeHilbertEncodeOp op++tail).length tail hle
  cases op <;> simp_all [treeHilbertStreamStep,treeHilbertEncodeOp,Option.map_eq_bind]

/-- A canonical trace is executed by streaming exactly its ordinary stack
semantics, with idle padding if the fixed budget has surplus steps. -/
theorem treeHilbertStreamRun_encode (ops : List TreeHilbertOp)
    (n : ℕ) (hn : ops.length ≤ n) (s : List Formula) :
    treeHilbertStreamRun n (some (s,treeHilbertEncode ops)) =
      (treeHilbertRun ops s).map (fun t => (t,[])) := by
  induction ops generalizing n s with
  | nil =>
    simp [treeHilbertEncode,treeHilbertStreamRun_idle,treeHilbertRun]
  | cons op ops ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hl : ops.length ≤ n := by simpa using hn
      rw [treeHilbertEncode,treeHilbertStreamRun,treeHilbertStreamStep_encode]
      cases he : treeHilbertStep op s with
      | none => simp [treeHilbertRun,he,treeHilbertStreamRun_error]
      | some u => simpa [treeHilbertRun,he] using ih n hl u

/-- Any surviving streaming state has consumed an exact canonical prefix
trace. This covers arbitrary malformed input: malformed later bytes may
remain, but no successful step can pretend to consume them. -/
theorem treeHilbertStreamRun_prefix (n : ℕ) (w tail : List Bool)
    (s t : List Formula)
    (h : treeHilbertStreamRun n (some (s,w)) = some (t,tail)) :
    ∃ pre : List TreeHilbertOp,
      w = treeHilbertEncode pre ++ tail ∧ treeHilbertRun pre s = some t := by
  induction n generalizing w s with
  | zero =>
    simp [treeHilbertStreamRun] at h
    obtain ⟨hs,hw⟩ := h
    subst s; subst w
    exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    cases w with
    | nil =>
      rw [treeHilbertStreamRun_idle] at h
      obtain ⟨hs,ht⟩ := Option.some.inj h |> Prod.mk.inj
      subst s; subst tail
      exact ⟨[],rfl,rfl⟩
    | cons b w =>
      cases hd : treeHilbertDecodeOp (b::w).length (b::w) with
      | none =>
        simp only [treeHilbertStreamRun,treeHilbertStreamStep] at h
        rw [hd] at h
        simp [treeHilbertStreamRun_error] at h
      | some pair =>
        obtain ⟨op,rest⟩ := pair
        cases he : treeHilbertStep op s with
        | none =>
          simp only [treeHilbertStreamRun,treeHilbertStreamStep] at h
          rw [hd] at h
          simp [he,treeHilbertStreamRun_error] at h
        | some u =>
          simp only [treeHilbertStreamRun,treeHilbertStreamStep] at h
          rw [hd] at h
          simp [he] at h
          obtain ⟨pre,hrest,hrun⟩ := ih rest u h
          refine ⟨op::pre,?_,?_⟩
          · rw [treeHilbertDecodeOp_sound _ _ op rest hd,hrest]
            simp [treeHilbertEncode,List.append_assoc]
          · simp [treeHilbertRun,he,hrun]

def treeHilbertStreamFinish : TreeHilbertState → List Bool
  | some ([p],[]) => encodeFormula p
  | _ => encodeFormula (Formula.bot.imp Formula.bot)

def treeHilbertStreamCandidate (w : List Bool) : List Bool :=
  treeHilbertStreamFinish (treeHilbertStreamRun w.length (some ([],w)))

/-- The bounded streaming candidate agrees on every raw word with the
previous exact decoder followed by closed-Hilbert stack execution. -/
theorem treeHilbertStreamCandidate_eq (w : List Bool) :
    treeHilbertStreamCandidate w = treeHilbertCandidate w := by
  cases hd : treeHilbertDecode w.length w.length w with
  | none =>
    cases hr : treeHilbertStreamRun w.length (some ([],w)) with
    | none => simp [treeHilbertStreamCandidate,treeHilbertStreamFinish,hr,treeHilbertCandidate,hd]
    | some pair =>
      obtain ⟨t,tail⟩ := pair
      cases tail with
      | cons b tail => simp [treeHilbertStreamCandidate,treeHilbertStreamFinish,hr,treeHilbertCandidate,hd]
      | nil =>
        obtain ⟨pre,hpre,_⟩ := treeHilbertStreamRun_prefix w.length w [] [] t hr
        have he : w = treeHilbertEncode pre := by simpa using hpre
        have := (treeHilbertDecode_iff w pre).mpr he
        rw [hd] at this
        contradiction
  | some ops =>
    have hw := (treeHilbertDecode_iff w ops).mp hd
    subst w
    have hs := treeHilbertStreamRun_encode ops (treeHilbertEncode ops).length
      (treeHilbertEncode_length ops) []
    rw [treeHilbertStreamCandidate,hs,treeHilbertCandidate,hd]
    cases hr : treeHilbertRun ops [] with
    | none => simp [treeHilbertStreamFinish,hr]
    | some s =>
      cases s with
      | nil => simp [treeHilbertStreamFinish,hr]
      | cons p s => cases s <;> simp [treeHilbertStreamFinish,hr]

/-- Serialization uses one status bit, the already frozen delimited
formula-list encoding, and the *unframed* unread suffix. Arbitrary proof
suffixes are untouched. Error is represented by one false bit. -/
def treeHilbertStateEncode : TreeHilbertState → List Bool
  | none => [false]
  | some (s,w) => true :: (encodeFormulaList s ++ w)

def treeHilbertStateDecode : List Bool → TreeHilbertState
  | true::w => decodeFormulaListPrefix w.length w.length w
  | _ => none

theorem treeHilbertState_roundtrip (c : TreeHilbertState) :
    treeHilbertStateDecode (treeHilbertStateEncode c) = c := by
  cases c with
  | none => rfl
  | some pair =>
    obtain ⟨s,w⟩ := pair
    have hf : ∀ p ∈ s, p.size ≤ (encodeFormulaList s++w).length := by
      intro p hp
      have h1 := formula_mem_list_size_le_encoding s p hp
      have h2 : p.size ≤ (encodeFormula p).length := by
        rw [encodeFormula_exact_length]
        omega
      simp only [List.length_append]
      omega
    have hl : s.length < (encodeFormulaList s++w).length := by
      rw [List.length_append,encodeFormulaList_exact_length]
      omega
    exact decodeFormulaListPrefix_roundtrip s _ _ w hf hl

theorem treeHilbertStateEncode_length (s : List Formula) (w : List Bool) :
    (treeHilbertStateEncode (some (s,w))).length =
      2+treeHilbertDelimitedStackBits s+w.length := by
  unfold treeHilbertStateEncode
  simp [encodeFormulaList_exact_length,treeHilbertDelimitedStackBits,treeHilbertStackBits]
  omega

def treeHilbertSerializedStep (w : List Bool) : List Bool :=
  treeHilbertStateEncode (treeHilbertStreamStep (treeHilbertStateDecode w))

def treeHilbertSerializedRun : ℕ → List Bool → List Bool
  | 0,w => w
  | n+1,w => treeHilbertSerializedRun n (treeHilbertSerializedStep w)

theorem treeHilbertSerializedRun_encode (n : ℕ) (c : TreeHilbertState) :
    treeHilbertSerializedRun n (treeHilbertStateEncode c) =
    treeHilbertStateEncode (treeHilbertStreamRun n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp [treeHilbertSerializedRun,treeHilbertSerializedStep,treeHilbertState_roundtrip,
      treeHilbertStreamRun,ih]

def treeHilbertSerializedCandidate (w : List Bool) : List Bool :=
  treeHilbertStreamFinish (treeHilbertStateDecode
    (treeHilbertSerializedRun w.length (treeHilbertStateEncode (some ([],w)))))

theorem treeHilbertSerializedCandidate_eq (w : List Bool) :
    treeHilbertSerializedCandidate w = treeHilbertCandidate w := by
  rw [treeHilbertSerializedCandidate,treeHilbertSerializedRun_encode,treeHilbertState_roundtrip]
  exact treeHilbertStreamCandidate_eq w

/-- Uniform serialized workspace bound for every stage, whether the
original raw proof is valid or invalid and even after the absorbing error. -/
theorem treeHilbertSerializedRun_workspace (n : ℕ) (w : List Bool) :
    (treeHilbertSerializedRun n (treeHilbertStateEncode (some ([],w)))).length ≤
      8*w.length+2 := by
  rw [treeHilbertSerializedRun_encode]
  cases h : treeHilbertStreamRun n (some ([],w)) with
  | none => simp [treeHilbertStateEncode]
  | some c =>
    obtain ⟨s,tail⟩ := c
    obtain ⟨pre,hw,hrun⟩ := treeHilbertStreamRun_prefix n w tail [] s h
    have hb : treeHilbertStackBits s ≤ 4*(treeHilbertEncode pre).length := by
      have := treeHilbertRun_workspace hrun
      simpa only [treeHilbertStackBits,List.map_nil,List.sum_nil,zero_add] using this
    have hl := treeHilbertStackBits_ge_length s
    have hwlen := congrArg List.length hw
    simp only [List.length_append] at hwlen
    rw [treeHilbertStateEncode_length]
    unfold treeHilbertDelimitedStackBits
    omega


theorem treeHilbertState_decode_sound (w : List Bool) (s : List Formula) (tail : List Bool)
    (h : treeHilbertStateDecode w = some (s,tail)) :
    w = treeHilbertStateEncode (some (s,tail)) := by
  cases w with
  | nil => simp [treeHilbertStateDecode] at h
  | cons b w =>
    cases b with
    | false => simp [treeHilbertStateDecode] at h
    | true =>
      have hh : decodeFormulaListPrefix w.length w.length w = some (s,tail) := h
      exact congrArg (List.cons true) (decodeFormulaListPrefix_sound _ _ _ _ s hh)

theorem treeHilbertSerializedRun_valid_workspace (n : ℕ) (s : List Formula) (w : List Bool) :
    (treeHilbertSerializedRun n (treeHilbertStateEncode (some (s,w)))).length ≤
      8*(treeHilbertStateEncode (some (s,w))).length+2 := by
  rw [treeHilbertSerializedRun_encode]
  cases h : treeHilbertStreamRun n (some (s,w)) with
  | none => simp [treeHilbertStateEncode]
  | some c =>
    obtain ⟨t,tail⟩ := c
    obtain ⟨pre,hw,hrun⟩ := treeHilbertStreamRun_prefix n w tail s t h
    have hb := treeHilbertRun_workspace hrun
    have hl := treeHilbertStackBits_ge_length t
    have hwlen := congrArg List.length hw
    simp only [List.length_append] at hwlen
    rw [treeHilbertStateEncode_length, treeHilbertStateEncode_length]
    unfold treeHilbertDelimitedStackBits
    omega

/-- Arbitrary initial raw words, not merely well-formed initialized
certificates, have uniformly bounded intermediate word sizes. Malformed
state encodings are converted to the absorbing error after the first step. -/
theorem treeHilbertSerializedRun_all_workspace (n : ℕ) (w : List Bool) :
    (treeHilbertSerializedRun n w).length ≤ 8*w.length+2 := by
  cases h : treeHilbertStateDecode w with
  | none =>
    cases n with
    | zero => simp [treeHilbertSerializedRun]; omega
    | succ n =>
      have hs : treeHilbertSerializedStep w = treeHilbertStateEncode none := by
        rw [treeHilbertSerializedStep,h]
        rfl
      rw [treeHilbertSerializedRun,hs,treeHilbertSerializedRun_encode,treeHilbertStreamRun_error]
      simp [treeHilbertStateEncode]
  | some c =>
    obtain ⟨s,tail⟩ := c
    have hw := treeHilbertState_decode_sound w s tail h
    rw [hw]
    exact treeHilbertSerializedRun_valid_workspace n s tail

theorem treeHilbertSerializedStep_error :
    treeHilbertSerializedStep [false] = [false] := rfl

theorem treeHilbertSerializedStep_malformed (w : List Bool)
    (h : treeHilbertStateDecode w = none) :
    treeHilbertSerializedStep w = [false] := by
  rw [treeHilbertSerializedStep,h]
  rfl

theorem treeHilbertSerializedCandidate_sound (w : List Bool) :
    ∃ p : Formula, p.Tautology ∧ treeHilbertSerializedCandidate w = encodeFormula p := by
  rw [treeHilbertSerializedCandidate_eq]
  exact treeHilbertCandidate_sound w

theorem treeHilbertSerializedCandidate_complete (p : Formula) (h : p.Tautology) :
    ∃ w : List Bool, treeHilbertSerializedCandidate w = encodeFormula p := by
  obtain ⟨w,hw⟩ := treeHilbertCandidate_complete p h
  exact ⟨w, (treeHilbertSerializedCandidate_eq w).trans hw⟩

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem treeHilbertSerializedRun_iterate (n : ℕ) (w : List Bool) :
    treeHilbertSerializedRun n w = treeHilbertSerializedStep^[n] w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [treeHilbertSerializedRun,Function.iterate_succ_apply,ih]

theorem treeHilbertSerializedOrbit_polynomial (n : ℕ) (w : List Bool) (k : ℕ)
    (_hk : k ≤ n) :
    (treeHilbertSerializedStep^[k] w).length ≤
      (8*Polynomial.X+2 : Polynomial ℕ).eval (n+w.length) := by
  rw [← treeHilbertSerializedRun_iterate]
  have h := treeHilbertSerializedRun_all_workspace k w
  simp
  omega

end NextRiemannChallenge
