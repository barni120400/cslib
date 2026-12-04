/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
public import Mathlib.Basic.Finite.Sum
public import Cslib.Foundations.Data.Fin.Tuple

/-!
# Concatenating the outputs of two machines on the same input

`concatenate tm₁ tm₂` runs the machines on disjoint groups of work tapes, rewinding the input
between them. The second machine starts on its own fresh, blank work tapes and appends to the
first machine's output. Neither machine needs to clear its tapes or reset its heads before halting.
-/

public section

namespace Turing.MultiTapeTM

variable {k₁ k₂ : ℕ} {Symbol State₁ State₂ : Type*}

/-- Run two machines on the same input, concatenating their outputs and using disjoint
work tapes. -/
noncomputable def concatenate (tm₁ : MultiTapeTM k₁ Symbol State₁)
    (tm₂ : MultiTapeTM k₂ Symbol State₂) :
    MultiTapeTM (k₁ + k₂) Symbol ((State₁ ⊕ RewindState) ⊕ State₂) :=
  ((tm₁.extendTapes (Fin.castAddEmb k₂)).seq
    ((rewindInput Symbol).extendTapes (noTapes (k₁ + k₂)))).seq
      (tm₂.extendTapes (Fin.natAddEmb k₁))

/-- Concatenating two computations preserves additive space bounds. Rewinding costs at most the
first computation's time plus two steps. The space estimate adds the bounds for running the
first machine, rewinding the input, and running the second machine. This counts some work-tape
cells more than once. -/
theorem ComputesInTimeAndSpace.concatenate {tm₁ : MultiTapeTM k₁ Symbol State₁}
    {tm₂ : MultiTapeTM k₂ Symbol State₂} {input out₁ out₂ : List Symbol} {t₁ t₂ s₁ s₂ : ℕ}
    (h₁ : tm₁.ComputesInTimeAndSpace input out₁ t₁ s₁)
    (h₂ : tm₂.ComputesInTimeAndSpace input out₂ t₂ s₂) :
    (tm₁.concatenate tm₂).ComputesInTimeAndSpace input (out₁ ++ out₂)
      (2 * t₁ + t₂ + 2) (s₁ + s₂ + 2 * (k₁ + k₂)) := by
  obtain ⟨p₁, hh₁, halt₁, rfl, ht₁, hs₁⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h₁
  obtain ⟨p₂, hh₂, halt₂, rfl, ht₂, hs₂⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h₂
  have h0₁ (i : Fin k₁) : (0 : ℤ) ∈ p₁.visitedByTapeHead i :=
    p₁.mem_visitedByTapeHead.mpr ⟨_, p₁.head_mem, by rw [hh₁]; rfl⟩
  have h0₂ (j : Fin k₂) : (0 : ℤ) ∈ p₂.visitedByTapeHead j :=
    p₂.mem_visitedByTapeHead.mpr ⟨_, p₂.head_mem, by rw [hh₂]; rfl⟩
  -- the tapes when `tm₁` has halted, and at the end
  let D₁ : Tapes (k₁ + k₂) Symbol input := ⟨p₁.last.inputPos,
    Fin.append p₁.last.workTapes fun _ _ => none, Fin.append p₁.last.workTapePos fun _ => 0,
    p₁.last.output⟩
  let D₂ : Tapes (k₁ + k₂) Symbol input := ⟨p₂.last.inputPos,
    Fin.append p₁.last.workTapes p₂.last.workTapes,
    Fin.append p₁.last.workTapePos p₂.last.workTapePos, p₁.last.output ++ p₂.last.output⟩
  -- run `tm₁` on the first tapes, rewind the input, run `tm₂` on the last tapes
  have ha : (tm₁.extendTapes (Fin.castAddEmb k₂)).Transforms
      (Fin.append p₁.visitedByTapeHead p₂.visitedByTapeHead) (.init _ input) D₁ p₁.length :=
    .extendTapes _ (by
        simpa [Tapes.restrict, Tapes.init, Cfg.tapes, D₁, hh₁] using
          p₁.runsWithin.transforms (congrArg Cfg.state hh₁) halt₁)
      (fun l hl => by cases l using Fin.addCases <;> simp_all [D₁, Tapes.init]) (by simp)
      fun l _ => by simpa [Tapes.init] using Fin.append_mem_append h0₁ h0₂ l
  have hb : (tm₂.extendTapes (Fin.natAddEmb k₁)).Transforms
      (Fin.append p₁.visitedByTapeHead p₂.visitedByTapeHead)
      ⟨1, D₁.workTapes, D₁.workTapePos, D₁.output⟩ D₂ p₂.length :=
    .extendTapes _ (by
        simpa [Tapes.restrict, Cfg.tapes, Cfg.prependOutput, D₁, D₂, hh₂] using (p₂.runsWithin.map
          (tm₂.prependOutputHom p₁.last.output) fun _ hd => hd).transforms (by simp [hh₂]) halt₂)
      (fun l hl => by cases l using Fin.addCases <;> simp_all [D₁, D₂]) (by simp)
      fun l _ => ha.workTapePos_mem_right l
  obtain ⟨P, hPhead, hPlast, hPt, hPS⟩ :=
    (ha.seq (transforms_rewindInput D₁ ha.workTapePos_mem_right)).seq hb
  have hin : p₁.last.inputPos.val ≤ 1 + p₁.length := by
    simpa [hh₁, add_comm] using inputPos_last_runPath_le p₁
  rw [MultiTapeTM.concatenate, computesInTimeAndSpace_iff_exists_runPath]
  refine ⟨P, hPhead, congrArg Cfg.state hPlast, by simp [hPlast, D₂], hPt.trans ?_,
    (P.space_le_sum_card hPS).trans ?_⟩
  · simp only [D₁]
    lia
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    change p₁.space + p₂.space ≤ _
    lia

/-- Compute a function whose encoded output is the concatenation of two computed outputs.
The input encoding is shared; the output types and encodings may differ. -/
theorem ComputesFunInTimeAndSpace.concatenate {tm₁ : MultiTapeTM k₁ Symbol State₁}
    {tm₂ : MultiTapeTM k₂ Symbol State₂} {α β γ δ : Type*} {f₁ : α → β} {f₂ : α → γ} {f : α → δ}
    {encIn : α ↪ List Symbol} {enc₁ : β ↪ List Symbol} {enc₂ : γ ↪ List Symbol}
    {encOut : δ ↪ List Symbol}
    {t₁ t₂ s₁ s₂ : α → ℕ}
    (h₁ : tm₁.ComputesFunInTimeAndSpace encIn enc₁ f₁ t₁ s₁)
    (h₂ : tm₂.ComputesFunInTimeAndSpace encIn enc₂ f₂ t₂ s₂)
    (henc : ∀ x, encOut (f x) = enc₁ (f₁ x) ++ enc₂ (f₂ x)) :
    (tm₁.concatenate tm₂).ComputesFunInTimeAndSpace encIn encOut f
      (fun x => 2 * t₁ x + t₂ x + 2) (fun x => s₁ x + s₂ x + 2 * (k₁ + k₂)) :=
  fun x => henc x ▸ (h₁ x).concatenate (h₂ x)

/-- A function whose encoding concatenates two computed outputs is computable in time
`2 * t₁ + t₂ + 2` and space `3 * (s₁ + s₂)`. The result function and encoding are specified by
`henc`. -/
theorem ComputableInTimeAndSpace.concatenate {α β γ δ : Type*} {f₁ : α → β} {f₂ : α → γ} {f : α → δ}
    {encIn : α ↪ List Bool} {enc₁ : β ↪ List Bool} {enc₂ : γ ↪ List Bool}
    {encOut : δ ↪ List Bool}
    {t₁ t₂ s₁ s₂ : α → ℕ}
    (h₁ : ComputableInTimeAndSpace f₁ encIn enc₁ t₁ s₁)
    (h₂ : ComputableInTimeAndSpace f₂ encIn enc₂ t₂ s₂)
    (henc : ∀ x, encOut (f x) = enc₁ (f₁ x) ++ enc₂ (f₂ x)) :
    ComputableInTimeAndSpace f encIn encOut (fun x => 2 * t₁ x + t₂ x + 2)
      (fun x => 3 * (s₁ x + s₂ x)) := by
  obtain ⟨k₁, State₁, _, tm₁, hm₁⟩ := h₁
  obtain ⟨k₂, State₂, _, tm₂, hm₂⟩ := h₂
  exact ⟨k₁ + k₂, _, inferInstance, tm₁.concatenate tm₂,
    (hm₁.concatenate hm₂ henc).mono (fun _ => le_rfl) fun x => by
      grind [(hm₁ x).2.2.numTapes_le, (hm₂ x).2.2.numTapes_le]⟩

end Turing.MultiTapeTM
