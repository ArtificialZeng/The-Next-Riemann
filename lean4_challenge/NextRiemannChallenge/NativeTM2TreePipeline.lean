module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.TreeHilbertSemantics
public import NextRiemannChallenge.NativeTM2BoundedLoop
public import NextRiemannChallenge.NativeTM2Inference

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
open Turing

/-- Raw unary fuel and the canonical empty-stack state. -/
def treeHilbertInitWord (w : List Bool) : List Bool :=
  List.replicate w.length true ++ false :: treeHilbertStateEncode (some ([],w))

def treeHilbertFinishWord (w : List Bool) : List Bool :=
  treeHilbertStreamFinish (treeHilbertStateDecode w)

theorem treeHilbertInitWord_explicit (w : List Bool) : treeHilbertInitWord w =
    List.replicate w.length true ++ [false,true,false] ++ w := by
  simp [treeHilbertInitWord,treeHilbertStateEncode,encodeFormulaList,List.append_assoc]

theorem treeHilbertLoopInit_eq (w : List Bool) :
    NativeLoop.iterateRaw treeHilbertSerializedStep (treeHilbertInitWord w) =
    treeHilbertSerializedRun w.length (treeHilbertStateEncode (some ([],w))) := by
  unfold treeHilbertInitWord NativeLoop.iterateRaw
  rw [NativeLoop.splitFuel_encode,treeHilbertSerializedRun_iterate]

theorem treeHilbert_pipeline_eq (w : List Bool) :
    treeHilbertFinishWord (NativeLoop.iterateRaw treeHilbertSerializedStep (treeHilbertInitWord w)) =
    treeHilbertCandidate w := by
  rw [treeHilbertLoopInit_eq]
  exact treeHilbertSerializedCandidate_eq w

/-- Exact reduction of the entire native proof-system obligation to three native
raw-word witnesses. The loop clock is already proved, with no promise on the input. -/
theorem treeHilbertCandidate_native_of_pipeline
    (hi : TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertInitWord)
    (hs : TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertSerializedStep)
    (hf : TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertFinishWord) :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertCandidate) := by
  obtain ⟨hl⟩ := NativeLoop.boundedIterate_native hs (8*Polynomial.X+2) treeHilbertSerializedOrbit_polynomial
  obtain ⟨hfirst⟩ := TM2ComputableInPolyTime.comp hi hl
  obtain ⟨hall⟩ := TM2ComputableInPolyTime.comp hfirst hf
  have he : treeHilbertFinishWord ∘ (NativeLoop.iterateRaw treeHilbertSerializedStep ∘ treeHilbertInitWord) =
      treeHilbertCandidate := funext treeHilbert_pipeline_eq
  rw [he] at hall
  exact ⟨hall⟩

theorem treeHilbertLoop_native_clock_of_step
    (hs : TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertSerializedStep) :
    ∃ h : TM2ComputableInPolyTime (fun w : List Bool => w) id (NativeLoop.iterateRaw treeHilbertSerializedStep),
      h.time = NativeLoop.loopClock hs.time (8*Polynomial.X+2) :=
  NativeLoop.boundedIterate_native_clock hs (8*Polynomial.X+2) treeHilbertSerializedOrbit_polynomial

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

/-- Initialize the unary-fuel frame and empty serialized proof stack. The left
scratch stack stores the reversed raw word; the right scratch stack counts it. -/
abbrev treeHilbertInitializeTM : FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := none
  Γ _ := Bool
  Λ := Option Bool
  main := none
  σ := Option Bool
  initialState := none
  m
    | none => .pop none (fun _ o => o)
        (.branch Option.isSome
          (.push (some false) (fun v => v.getD false)
            (.push (some true) (fun _ => true) (.goto fun _ => none)))
          (.goto fun _ => some false))
    | some false => .pop (some false) (fun _ o => o)
        (.branch Option.isSome
          (.push none (fun v => v.getD false) (.goto fun _ => some false))
          (.push none (fun _ => false) (.push none (fun _ => true) (.push none (fun _ => false) (.goto fun _ => some true)))))
    | some true => .pop (some true) (fun _ o => o)
        (.branch Option.isSome
          (.push none (fun v => v.getD false) (.goto fun _ => some true))
          .halt)

theorem init_first_cons (b : Bool) (inp left right : List Bool) (v : Option Bool) :
    treeHilbertInitializeTM.step (dupRunning none (b::inp) left right v) =
      some (dupRunning none inp (b::left) (true::right) (some b)) := by
  change some (stepAux (treeHilbertInitializeTM.m none) v (dupStacks (b::inp) left right)) = _
  simp [treeHilbertInitializeTM, stepAux, dup_update_input, dup_update_left, dup_update_right]
  rfl

theorem init_first_nil (left right : List Bool) (v : Option Bool) :
    treeHilbertInitializeTM.step (dupRunning none [] left right v) =
      some (dupRunning (some false) [] left right none) := by
  change some (stepAux (treeHilbertInitializeTM.m none) v (dupStacks [] left right)) = _
  simp [treeHilbertInitializeTM, stepAux, dup_update_input]
  rfl

theorem init_second_cons (b : Bool) (inp left right : List Bool) (v : Option Bool) :
    treeHilbertInitializeTM.step (dupRunning (some false) inp (b::left) right v) =
      some (dupRunning (some false) (b::inp) left right (some b)) := by
  change some (stepAux (treeHilbertInitializeTM.m (some false)) v (dupStacks inp (b::left) right)) = _
  simp [treeHilbertInitializeTM, stepAux, dup_update_input, dup_update_left]
  rfl

theorem init_second_nil (inp right : List Bool) (v : Option Bool) :
    treeHilbertInitializeTM.step (dupRunning (some false) inp [] right v) =
      some (dupRunning (some true) (false::true::false::inp) [] right none) := by
  change some (stepAux (treeHilbertInitializeTM.m (some false)) v (dupStacks inp [] right)) = _
  simp [treeHilbertInitializeTM, stepAux, dup_update_left, dup_update_input]
  rfl

theorem init_third_cons (b : Bool) (inp right : List Bool) (v : Option Bool) :
    treeHilbertInitializeTM.step (dupRunning (some true) inp [] (b::right) v) =
      some (dupRunning (some true) (b::inp) [] right (some b)) := by
  change some (stepAux (treeHilbertInitializeTM.m (some true)) v (dupStacks inp [] (b::right))) = _
  simp [treeHilbertInitializeTM, stepAux, dup_update_input, dup_update_right]
  rfl

theorem init_third_nil (inp : List Bool) (v : Option Bool) :
    treeHilbertInitializeTM.step (dupRunning (some true) inp [] [] v) =
      some (haltList treeHilbertInitializeTM inp) := by
  change some (stepAux (treeHilbertInitializeTM.m (some true)) v (dupStacks inp [] [])) = _
  simp [treeHilbertInitializeTM, stepAux, dup_update_right]
  congr 2
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl

noncomputable def initFirstLoop (inp left right : List Bool) (v : Option Bool) :
    EvalsToInTime treeHilbertInitializeTM.step (dupRunning none inp left right v)
      (some (dupRunning (some false) [] (inp.reverse ++ left) (List.replicate inp.length true ++ right) none))
      (inp.length+1) := by
  induction inp generalizing left right v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact init_first_nil left right v
  | cons b inp ih =>
    have h1 : EvalsToInTime treeHilbertInitializeTM.step (dupRunning none (b::inp) left right v)
        (some (dupRunning none inp (b::left) (true::right) (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact init_first_cons b inp left right v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.replicate_succ', List.cons_append,
      List.nil_append, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::left) (true::right) (some b))

noncomputable def initSecondLoop (inp left right : List Bool) (v : Option Bool) :
    EvalsToInTime treeHilbertInitializeTM.step (dupRunning (some false) inp left right v)
      (some (dupRunning (some true) (false::true::false::(left.reverse ++ inp)) [] right none))
      (left.length+1) := by
  induction left generalizing inp v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact init_second_nil inp right v
  | cons b left ih =>
    have h1 : EvalsToInTime treeHilbertInitializeTM.step (dupRunning (some false) inp (b::left) right v)
        (some (dupRunning (some false) (b::inp) left right (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact init_second_cons b inp left right v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::inp) (some b))

noncomputable def initThirdLoop (inp right : List Bool) (v : Option Bool) :
    EvalsToInTime treeHilbertInitializeTM.step (dupRunning (some true) inp [] right v)
      (some (haltList treeHilbertInitializeTM (right.reverse ++ inp))) (right.length+1) := by
  induction right generalizing inp v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact init_third_nil inp v
  | cons b right ih =>
    have h1 : EvalsToInTime treeHilbertInitializeTM.step (dupRunning (some true) inp [] (b::right) v)
        (some (dupRunning (some true) (b::inp) [] right (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact init_third_cons b inp right v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::inp) (some b))

noncomputable def treeHilbertInitializeOutputs (inp : List Bool) :
    TM2OutputsInTime treeHilbertInitializeTM inp (some (List.replicate inp.length true ++ false::true::false::inp)) (3*inp.length+3) := by
  change EvalsToInTime treeHilbertInitializeTM.step (initList treeHilbertInitializeTM inp)
    (some (haltList treeHilbertInitializeTM (List.replicate inp.length true ++ false::true::false::inp))) (3*inp.length+3)
  have heq : initList treeHilbertInitializeTM inp = dupRunning none inp [] [] none := by
    change (⟨some none, none, _⟩ : DupCfg) = _
    congr 2
    funext k
    cases k with
    | none => rfl
    | some b => cases b <;> rfl
  rw [heq]
  have h1 := initFirstLoop inp [] [] none
  simp only [List.append_nil] at h1
  have h2 := initSecondLoop [] inp.reverse (List.replicate inp.length true) none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := initThirdLoop (false::true::false::inp) (List.replicate inp.length true) none
  simp only [List.reverse_replicate, List.length_replicate] at h3
  have ht := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
  convert ht using 1
  omega

noncomputable def treeHilbertInitialize_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
      (fun w => List.replicate w.length true ++ false::true::false::w) where
  tm := treeHilbertInitializeTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 3 * Polynomial.X + 3
  outputsFun w := by
    change TM2OutputsInTime treeHilbertInitializeTM (List.map id w)
      (some (List.map id (List.replicate w.length true ++ false::true::false::w))) ((3 * Polynomial.X+3 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using treeHilbertInitializeOutputs w

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

noncomputable def treeHilbertInitWord_native : TM2ComputableInPolyTime
    (fun w : List Bool => w) id treeHilbertInitWord := by
  have he : treeHilbertInitWord = (fun w => List.replicate w.length true ++ false::true::false::w) := by
    funext w
    simpa [List.append_assoc] using treeHilbertInitWord_explicit w
  rw [he]
  exact treeHilbertInitialize_native

theorem treeHilbertInitialize_clock : treeHilbertInitialize_native.time = 3*Polynomial.X+3 := rfl

theorem treeHilbertFinalState_iff (w : List Bool) (p : Formula) :
    treeHilbertStateDecode w = some ([p],[]) ↔ w = true::true::(encodeFormula p++[false]) := by
  constructor
  · intro h
    have hh := treeHilbertState_decode_sound w [p] [] h
    simpa [treeHilbertStateEncode,encodeFormulaList] using hh
  · intro h
    have hw : w = treeHilbertStateEncode (some ([p],[])) := by
      simpa [treeHilbertStateEncode,encodeFormulaList] using h
    rw [hw,treeHilbertState_roundtrip]

theorem stripFinalHeader_nonempty (w q : List Bool) (h : stripFinalHeader w = q++[false]) :
    w = true::true::(q++[false]) := by
  cases w with
  | nil => simp [stripFinalHeader] at h
  | cons a w =>
    cases a with
    | false => simp [stripFinalHeader] at h
    | true =>
      cases w with
      | nil => simp [stripFinalHeader] at h
      | cons b w =>
        cases b with
        | false => simp [stripFinalHeader] at h
        | true => simpa [stripFinalHeader] using h

theorem treeHilbertFinalState_split_iff (w : List Bool) (p : Formula) :
    treeHilbertStateDecode w = some ([p],[]) ↔
    rawFormulaSplit (stripFinalHeader w) = some (encodeFormula p,[false]) := by
  rw [treeHilbertFinalState_iff]
  constructor
  · rintro rfl
    exact rawFormulaSplit_encode p [false]
  · intro h
    exact stripFinalHeader_nonempty w (encodeFormula p) ((rawFormulaSplit_iff _ _ _).mp h).1

theorem treeHilbertFinishWord_fallback (w : List Bool)
    (h : ∀ p : Formula, treeHilbertStateDecode w ≠ some ([p],[])) :
    treeHilbertFinishWord w = mpFallback := by
  unfold treeHilbertFinishWord
  rw [mpFallback_encoding]
  cases he : treeHilbertStateDecode w with
  | none => rfl
  | some z =>
    obtain ⟨s,t⟩ := z
    cases t with
    | cons b t =>
      cases s with
      | nil => rfl
      | cons p s => cases s <;> rfl
    | nil =>
      cases s with
      | nil => rfl
      | cons p s =>
        cases s with
        | nil => exact (h p he).elim
        | cons q s => rfl

def treeHilbertFinishViaSplit (w : List Bool) : List Bool :=
  match rawFormulaSplit (stripFinalHeader w) with
  | some (q,[false]) => q
  | _ => mpFallback

theorem treeHilbertFinishViaSplit_eq (w : List Bool) : treeHilbertFinishViaSplit w = treeHilbertFinishWord w := by
  unfold treeHilbertFinishViaSplit
  cases he : rawFormulaSplit (stripFinalHeader w) with
  | none =>
    apply Eq.symm
    apply treeHilbertFinishWord_fallback
    intro p hp
    have hh := (treeHilbertFinalState_split_iff w p).mp hp
    rw [he] at hh
    cases hh
  | some z =>
    obtain ⟨q,t⟩ := z
    by_cases ht : t=[false]
    · subst t
      obtain ⟨_,p,rfl⟩ := (rawFormulaSplit_iff _ _ _).mp he
      have hh := (treeHilbertFinalState_split_iff w p).mpr he
      simp [treeHilbertFinishWord,hh,treeHilbertStreamFinish]
    · have hnot : ∀ p : Formula, treeHilbertStateDecode w ≠ some ([p],[]) := by
        intro p hp
        have hh := (treeHilbertFinalState_split_iff w p).mp hp
        rw [he] at hh
        simp only [Option.some.injEq,Prod.mk.injEq] at hh
        exact ht hh.2
      rw [treeHilbertFinishWord_fallback w hnot]
      cases t with
      | nil => rfl
      | cons b t => cases t <;> cases b <;> simp_all

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

theorem treeHilbertFinishPacket_eq (w : List Bool) :
    finishPacket (splitRawPacket (stripFinalHeader w)) = treeHilbertFinishWord w := by
  rw [← treeHilbertFinishViaSplit_eq w,treeHilbertFinishViaSplit,splitRawPacket_spec]
  cases he : rawFormulaSplit (stripFinalHeader w) with
  | none => rfl
  | some z =>
    obtain ⟨q,t⟩ := z
    by_cases ht : t=[false]
    · subst t
      exact finishPacket_hit q
    · rw [finishPacket_bad_suffix q t ht]
      cases t with
      | nil => rfl
      | cons b t => cases t <;> cases b <;> simp_all [finishFallback,mpFallback]

theorem treeHilbertFinishWord_native : Nonempty (TM2ComputableInPolyTime
    (fun w : List Bool => w) id treeHilbertFinishWord) := by
  obtain ⟨h⟩ := splitRawPacket_native
  obtain ⟨h1⟩ := TM2ComputableInPolyTime.comp stripFinalHeader_native h
  obtain ⟨h2⟩ := TM2ComputableInPolyTime.comp h1 finishPacket_native
  have he : finishPacket ∘ (splitRawPacket ∘ stripFinalHeader) = treeHilbertFinishWord :=
    funext treeHilbertFinishPacket_eq
  rw [he] at h2
  exact ⟨h2⟩

/-- The exact remaining obligation is a native raw serialized inference step.
Both surrounding transformations and the bounded repeated-call compiler are native. -/
theorem treeHilbertCandidate_native_of_step
    (hs : TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertSerializedStep) :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertCandidate) := by
  obtain ⟨hf⟩ := treeHilbertFinishWord_native
  exact treeHilbertCandidate_native_of_pipeline treeHilbertInitWord_native hs hf

end NextRiemannChallenge
