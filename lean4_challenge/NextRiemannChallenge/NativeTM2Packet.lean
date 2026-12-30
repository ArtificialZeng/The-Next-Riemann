module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.NativeTM2Inference

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

/-- The suffix-only native scanner begins at the existing framing stage
and records every raw bit, including malformed formula words. -/
abbrev frameWordTM : FinTM2 := { splitTM with main := 5 }

noncomputable def frameWordRev_native : TM2ComputableInPolyTime
    (fun w : List Bool => w) id (fun w => (encodeBitDigits w).reverse) where
  tm := frameWordTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X+1
  outputsFun w := by
    have h := splitSuffixOutputs w []
    rw [splitFrameAcc_rev, List.append_nil] at h
    change EvalsToInTime frameWordTM.step (initList frameWordTM (w.map id))
      (some (haltList frameWordTM ((encodeBitDigits w).reverse.map id))) _
    rw [List.map_id,List.map_id]
    have hi : initList frameWordTM w = splitCfg 5 w [] [] := by
      unfold initList splitCfg
      congr 1
      funext k; fin_cases k <;> rfl
    rw [hi]
    have hh : haltList frameWordTM (encodeBitDigits w).reverse = haltList splitTM (encodeBitDigits w).reverse := by
      unfold haltList
      congr 1
    rw [hh]
    change EvalsToInTime splitTM.step (splitCfg 5 w [] []) (some (haltList splitTM (encodeBitDigits w).reverse)) (Polynomial.eval w.length (Polynomial.X+1))
    simpa using h

theorem frameWord_native : Nonempty (TM2ComputableInPolyTime
    (fun w : List Bool => w) id encodeBitDigits) := by
  have h := TM2ComputableInPolyTime.comp frameWordRev_native reverseWord_native
  have he : (List.reverse ∘ fun w : List Bool => (encodeBitDigits w).reverse) = encodeBitDigits := by
    funext w; simp
  rw [he] at h
  exact h

theorem frameWordRev_clock : frameWordRev_native.time = Polynomial.X+1 := rfl

/-- Total semantics of the frozen template machine's permissive frame reader.
On a missing terminal payload bit it inserts false; this is not a syntax
validator. Exact well-formed framing is certified separately. -/
def lenientFrame : List Bool → List Bool × List Bool
  | false::xs => ([],xs)
  | true::b::xs => let (a,t) := lenientFrame xs; (b::a,t)
  | [true] => ([false],[])
  | [] => ([],[])

theorem lenientFrame_exact (a t : List Bool) :
    lenientFrame (encodeBitDigits a++t) = (a,t) := by
  induction a with
  | nil => rfl
  | cons b a ih => simp [encodeBitDigits,lenientFrame,ih]

theorem lenientFrame_length (w : List Bool) :
    (lenientFrame w).1.length+(lenientFrame w).2.length ≤ w.length := by
  fun_induction lenientFrame w <;> simp_all
  omega

theorem emit_read_truncated {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (S : Fin m → List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inl r) [true] S v) =
      some (emitRun (.inl r) [] (fun j => if t j = Sum.inr r then false::S j else S j) none) := by
  change some (stepAux (emitRead t r) v (emitStacks [true] S)) = _
  simp [emitRead,stepAux,emit_update_none]
  -- The existing push-many statement uses getD false equally at missing bits.
  have H : ∀ (js : List (Fin m)), js.Nodup →
      stepAux (emitPushMany js (emitGoto (.inl r))) none (emitStacks [] S) =
        stepAux (emitGoto (.inl r)) none (emitStacks [] (fun j => if j ∈ js then false::S j else S j)) := by
    intro js hj
    induction js generalizing S with
    | nil => simp [emitPushMany]
    | cons j js ih =>
      simp only [emitPushMany,stepAux,Option.getD_none,emitStacks_some,emit_update_some]
      rw [ih _ hj.of_cons]
      congr 2
      funext k
      by_cases hk : k=j
      · subst k; have hnot := (List.nodup_cons.mp hj).1; simp [hnot]
      · simp [hk]
  rw [H _ (emitCopies_nodup t r)]
  simp [emitCopies_mem,emitGoto,stepAux,emitRun]

def packetOne {m : ℕ} {t : Fin m → EmitAtom} {a b : EmitCfg m}
    (h : (emitTM t).step a = some b) :
    EvalsToInTime (emitTM t).step a (some b) 1 :=
  ⟨⟨1, by rw [Function.iterate_one]; exact h⟩,le_rfl⟩

def lenientStop : List Bool → Option Bool
  | false::_ => some false
  | true::_::xs => lenientStop xs
  | _ => none

theorem emit_read_nil_raw {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (S : Fin m → List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inl r) [] S v) =
      some (emitRun (emitNext r) [] S none) := emit_read_empty t r S v

/-- Exact behavior of one raw frame read, including end-of-input and
truncated one-bit prefixes, with at most N+2 steps. -/
theorem lenientReadLoop_nonempty {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (w : List Bool) (S : Fin m → List Bool) (v : Option Bool) :
    Nonempty (EvalsToInTime (emitTM t).step (emitRun (.inl r) w S v)
      (some (emitRun (emitNext r) (lenientFrame w).2
        (fun j => if t j = Sum.inr r then (lenientFrame w).1.reverse ++ S j else S j)
        (lenientStop w))) (w.length+2)) := by
  refine ⟨?_⟩
  cases w with
  | nil =>
    have hs := packetOne (emit_read_nil_raw t r S v)
    apply emitTimeWeaken (t := t) (n := 1) (by simpa [lenientFrame,lenientStop] using hs)
    simp
  | cons a xs =>
    cases a with
    | false =>
      have hs := packetOne (emit_read_delim t r xs S v)
      apply emitTimeWeaken (t := t) (n := 1) (by simpa [lenientFrame,lenientStop] using hs)
      simp
    | true =>
      cases xs with
      | nil =>
        let S' := fun j => if t j = Sum.inr r then false::S j else S j
        have hs := packetOne (emit_read_truncated t r S v)
        have ht := packetOne (emit_read_nil_raw t r S' none)
        have H := EvalsToInTime.trans _ _ _ _ _ _ hs ht
        apply emitTimeWeaken (t := t) (n := 1+1) (by simpa [lenientFrame,lenientStop,S'] using H)
        simp
      | cons b xs =>
        let S' := fun j => if t j = Sum.inr r then b::S j else S j
        have hs := packetOne (emit_read_cons t r b xs S v)
        have ht := Classical.choice (lenientReadLoop_nonempty t r xs S' (some b))
        have hh : (fun j => if t j = Sum.inr r then (lenientFrame xs).1.reverse ++ S' j else S' j) =
            (fun j => if t j = Sum.inr r then (b::(lenientFrame xs).1).reverse ++ S j else S j) := by
          funext j
          by_cases hj : t j = Sum.inr r <;> simp [S',hj,List.reverse_cons,List.append_assoc]
        rw [hh] at ht
        have H := EvalsToInTime.trans _ _ _ _ _ _ hs ht
        apply emitTimeWeaken (t := t) (n := xs.length+2+1)
          (by simpa [lenientFrame,lenientStop] using H)
        simp
termination_by w.length

noncomputable def lenientReadLoop {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (w : List Bool) (S : Fin m → List Bool) (v : Option Bool) :=
  Classical.choice (lenientReadLoop_nonempty t r w S v)

def rawTemplateFields (w : List Bool) : Option Bool → List Bool
  | none => (lenientFrame w).1
  | some false => (lenientFrame (lenientFrame w).2).1
  | some true => (lenientFrame (lenientFrame (lenientFrame w).2).2).1

def rawTemplateTail (w : List Bool) : List Bool :=
  (lenientFrame (lenientFrame (lenientFrame w).2).2).2

def rawTemplateWord {m : ℕ} (t : Fin m → EmitAtom) (w : List Bool) : List Bool :=
  emitTemplateWord t (rawTemplateFields w) ++ rawTemplateTail w

theorem rawTemplateWord_exact {m : ℕ} (t : Fin m → EmitAtom)
    (v : Option Bool → List Bool) (tail : List Bool) :
    rawTemplateWord t (emitOperandFrame v ++ tail) = emitTemplateWord t v ++ tail := by
  have hh : rawTemplateFields (emitOperandFrame v ++ tail) = v := by
    funext r
    cases r with
    | none => simp [rawTemplateFields,emitOperandFrame,List.append_assoc,lenientFrame_exact]
    | some b => cases b <;> simp [rawTemplateFields,emitOperandFrame,List.append_assoc,lenientFrame_exact]
  unfold rawTemplateWord
  rw [hh]
  simp [rawTemplateTail,emitOperandFrame,List.append_assoc,lenientFrame_exact]

noncomputable def rawTemplateOutputs {m : ℕ} (t : Fin m → EmitAtom) (w : List Bool) :
    TM2OutputsInTime (emitTM t) w (some (rawTemplateWord t w))
      ((m+3)*w.length+2*m+7) := by
  change EvalsToInTime (emitTM t).step (initList (emitTM t) w)
    (some (haltList (emitTM t) (rawTemplateWord t w))) _
  let a := lenientFrame w
  let b := lenientFrame a.2
  let c := lenientFrame b.2
  let SA : Fin m → List Bool := fun j => if t j = .inr none then a.1.reverse else []
  let SAB : Fin m → List Bool := fun j => if t j = .inr (some false) then b.1.reverse else SA j
  have hi : initList (emitTM t) w = emitRun (.inl none) w (fun _ => []) none := by
    unfold initList emitRun
    congr 1
    funext k; cases k <;> rfl
  rw [hi]
  have h1 := lenientReadLoop t none w (fun _ => []) none
  simp only [List.append_nil,emitNext] at h1
  change EvalsToInTime _ _ (some (emitRun (.inl (some false)) a.2 SA (lenientStop w))) _ at h1
  have h2 := lenientReadLoop t (some false) a.2 SA (lenientStop w)
  simp only [emitNext] at h2
  have hB : (fun j => if t j = Sum.inr (some false) then b.1.reverse ++ SA j else SA j) = SAB := by
    funext j; by_cases hj : t j = Sum.inr (some false) <;> simp [hj,SA,SAB]
  change EvalsToInTime _ _ (some (emitRun (.inl (some true)) b.2
    (fun j => if t j = Sum.inr (some false) then b.1.reverse ++ SA j else SA j) (lenientStop a.2))) _ at h2
  rw [hB] at h2
  have h3 := lenientReadLoop t (some true) b.2 SAB (lenientStop a.2)
  simp only [emitNext] at h3
  have hC : (fun j => if t j = Sum.inr (some true) then c.1.reverse ++ SAB j else SAB j) = emitLoaded t (rawTemplateFields w) := by
    funext j
    cases ht : t j with
    | inl d => simp [emitLoaded,ht,SAB,SA]
    | inr r =>
      cases r with
      | none => simp [emitLoaded,ht,SAB,SA,rawTemplateFields,a]
      | some d => cases d <;> simp [emitLoaded,ht,SAB,SA,rawTemplateFields,a,b,c]
  change EvalsToInTime _ _ (some (emitRun (.inr ⟨m,by omega⟩) c.2
    (fun j => if t j = Sum.inr (some true) then c.1.reverse ++ SAB j else SAB j) (lenientStop b.2))) _ at h3
  rw [hC] at h3
  have h4 := emitOutputLoop t m (by omega) (emitLoaded t (rawTemplateFields w)) c.2 (lenientStop b.2)
    (fun j hj => False.elim ((Nat.not_lt_of_ge hj) j.isLt)) (by intro j d hj; simp [emitLoaded,hj])
  have H := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4
  change EvalsToInTime _ _ (some (haltList (emitTM t) (rawTemplateWord t w))) _ at H
  refine ⟨H.toEvalsTo,H.steps_le_m.trans ?_⟩
  have ha := lenientFrame_length w
  have hb := lenientFrame_length a.2
  have hc := lenientFrame_length b.2
  change a.1.length+a.2.length ≤ w.length at ha
  change b.1.length+b.2.length ≤ a.2.length at hb
  change c.1.length+c.2.length ≤ b.2.length at hc
  have hlen : (emitStackPrefix t (emitLoaded t (rawTemplateFields w)) m (by omega)).length ≤ m*(w.length+1) := by
    apply emitStackPrefix_lengthBound
    intro j
    unfold emitLoaded
    cases ht : t j with
    | inl d => simp
    | inr r =>
      cases r with
      | none => simp only [List.length_reverse,rawTemplateFields]; change a.1.length ≤ _; omega
      | some d =>
        cases d <;> simp only [List.length_reverse,rawTemplateFields]
        · change b.1.length ≤ _; omega
        · change c.1.length ≤ _; omega
  rw [Nat.add_mul,Nat.mul_add] at *
  omega

noncomputable def rawTemplate_native {m : ℕ} (t : Fin m → EmitAtom) :
    TM2ComputableInPolyTime (fun w : List Bool => w) id (rawTemplateWord t) where
  tm := emitTM t
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C (m+3)*Polynomial.X+Polynomial.C (2*m+7)
  outputsFun w := by
    change TM2OutputsInTime (emitTM t) (w.map id) (some ((rawTemplateWord t w).map id)) _
    rw [List.map_id,List.map_id]
    simpa [Nat.add_assoc] using rawTemplateOutputs t w

theorem rawTemplate_clock {m : ℕ} (t : Fin m → EmitAtom) :
    (rawTemplate_native t).time = Polynomial.C (m+3)*Polynomial.X+Polynomial.C (2*m+7) := rfl

end NextRiemannChallenge
