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
  -- run `tm₁` on the first tapes, rewind the input, run `tm₂` on the last tapes
  have ha := runsWithin_extendTapes (Fin.castAddEmb k₂) p₁.runsWithin (fun _ _ => none)
    (fun _ => 0) (T := Fin.append p₁.visitedByTapeHead p₂.visitedByTapeHead) (by simp)
    fun l _ => by simpa using Fin.append_mem_append h0₁ h0₂ l
  let c := embed (Fin.castAddEmb k₂) p₁.last (fun _ _ => none) fun _ => 0
  have hr := runsWithin_rewindInput c ha.workTapePos_mem_right
  have hj (j : Fin k₂) : Fin.natAddEmb k₁ j ∉ Set.range (Fin.castAddEmb k₂) := by
    simp [Fin.castAdd_ne_natAdd]
  have hb := runsWithin_extendTapes (Fin.natAddEmb k₁)
    (p₂.runsWithin.map (tm₂.prependOutputHom p₁.last.output) fun _ hd => hd) c.workTapes
    c.workTapePos (by simp) fun l _ => ha.workTapePos_mem_right l
  rw [hh₂, MultiTapeNTM.prependOutputHom_apply, embed_eq_of_forall_embed _ _
    (fun j => embed_workTapes_of_notMem_range _ _ _ _ (hj j))
    fun j => embed_workTapePos_of_notMem_range _ _ _ _ (hj j)] at hb
  simp only [Cfg.prependOutput, MultiTapeNTM.initCfg, Cfg.init, List.append_nil] at hb
  obtain ⟨P, hPhead, hPlast, hPt, hPS⟩ := runsWithin_seq (runsWithin_seq ha halt₁ hr) rfl hb
  have hin : p₁.last.inputPos.val ≤ 1 + p₁.length := by
    simpa [hh₁, add_comm] using inputPos_last_runPath_le p₁
  rw [MultiTapeTM.concatenate, computesInTimeAndSpace_iff_exists_runPath]
  refine ⟨P, hPhead.trans ?_, by simpa [hPlast, Cfg.Halted] using halt₂, by simp [hPlast, c],
    hPt.trans ?_, (P.space_le_sum_card hPS).trans ?_⟩
  · rw [hh₁, embed_eq_of_forall_embed _ _ (fun _ => rfl) fun _ => rfl]
    rfl
  · simp only [c, embed_inputPos]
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
