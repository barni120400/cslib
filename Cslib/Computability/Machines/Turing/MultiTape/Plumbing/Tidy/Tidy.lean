/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.CleanAll
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs

/-!
# Every computation can be made tidy

`tidy tm mark origin` computes what `tm` computes, and then clears its work tapes and returns all
heads to their starting cells. It is three machines joined by `seq`:

1. `track tm mark origin` runs `tm` and marks, on a helper tape for each work tape, the cells the
   head of the work tape visits.
2. `cleanAll k mark` blanks every work tape and helper tape and returns their heads to cell `0`.
3. `rewindInput Symbol` returns the input head to the start of the input.

The time and space overhead is linear.

## Main results

* `Turing.MultiTapeTM.tidy`: the machine.
* `Turing.MultiTapeTM.exists_runPath_tidy`: its run path, following a halting run path of `tm`.
* `Turing.MultiTapeTM.ComputesInTimeAndSpace.tidy`: if `tm` computes an output in time `t` and
  space `s`, then `tidy tm mark origin` computes it tidily in time `2 * t + 9 * s + 5` and space
  `6 * s`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.tidy`: a computable function is tidily computable
  within these bounds.
-/

@[expose] public section

namespace Turing.MultiTapeTM

open MultiTapeNTM

variable {k : ℕ} {Symbol State : Type*} {mark origin : Symbol}

/-- `tm` made tidy: it runs `tm` while tracking the cells its heads visit, then blanks all work
tapes and returns their heads to cell `0`, and finally rewinds the input head. -/
noncomputable def tidy (tm : MultiTapeTM k Symbol State) (mark origin : Symbol) :
    MultiTapeTM (k + k) Symbol ((((Unit ⊕ State) ⊕ Unit) ⊕
      SeqAllState ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) k) ⊕ RewindState) :=
  ((track tm mark origin).seq (cleanAll k mark)).seq
    ((rewindInput Symbol).extendTapes (noTapes (k + k)))

/-- **The run of `tidy`.** Along a halting run path `p` of `tm` from its initial configuration,
`tidy tm mark origin` runs from its initial configuration to the configuration with the output of
the path, blank work tapes and all heads back on their starting cells. It takes at most twice the
steps of the path, three steps per visited cell and `6 * k + 5` more, and it visits at most twice
the cells of the path and `4 * k` more. -/
theorem exists_runPath_tidy (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {input : List Symbol} {p : tm.RunPath input} (hhead : p.head = tm.initCfg input)
    (hlast : p.last.Halted) :
    ∃ P : (tidy tm mark origin).RunPath input,
      P.head = wordsCfg input (some (tidy tm mark origin).q₀) (fun _ => []) [] ∧
      P.last = wordsCfg input none (fun _ => []) p.last.output ∧
      P.length ≤ 2 * p.length + 3 * p.space + 6 * k + 5 ∧ P.space ≤ 2 * p.space + 4 * k := by
  -- the cells each head visits form an interval; the cleanup uses one more cell on each side
  choose l r hV using p.exists_visitedByTapeHead_eq_Icc
  have hS (i : Fin k) : p.visitedByTapeHead i ⊆ Finset.Icc (l i - 1) (r i + 1) :=
    hV i ▸ Finset.Icc_subset_Icc (by lia) (by lia)
  have hcard (i : Fin k) : (Finset.Icc (l i - 1) (r i + 1)).card ≤ p.spaceUsedByTape i + 2 := by
    rw [RunPath.spaceUsedByTape, hV i, Int.card_Icc, Int.card_Icc]
    lia
  have hin : (p.last.inputPos : ℕ) ≤ 1 + p.length := by
    simpa [hhead, add_comm] using inputPos_last_runPath_le p
  have h₂ := runsWithin_cleanAll hmo hhead l r hV
  -- `track`, then `cleanAll`, then the input head is rewound
  obtain ⟨P, hPhead, hPlast, hPt, hPS⟩ := runsWithin_seq (runsWithin_seq
    ((transforms_track tm mark origin hhead hlast).mono
      (by simpa [Fin.forall_fin_add] using hS) le_rfl) rfl h₂) rfl
    (transforms_rewindInput (Cfg.tapes _) h₂.workTapePos_mem_right)
  refine ⟨P, hPhead.trans ?_, hPlast.trans ?_, hPt.trans ?_, (P.space_le_sum_card hPS).trans ?_⟩
  · rw [← Cfg.init_eq_wordsCfg]
    rfl
  · simp [wordsCfg, Cfg.withHelpers, Cfg.mapState]
  · simp only [Cfg.tapes_inputPos, Cfg.withHelpers_inputPos]
    lia
  · have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcard i
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    change _ ≤ p.space + k * 2 at hsum
    lia

/-- **Every computation can be made tidy.** If `tm` computes `output` from `input` in time `t` and
space `s`, then `tidy tm mark origin` computes it tidily in time `2 * t + 9 * s + 5` and space
`6 * s`. -/
theorem ComputesInTimeAndSpace.tidy (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {input output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s) :
    (tidy tm mark origin).ComputesTidilyInTimeAndSpace input output (2 * t + 9 * s + 5)
      (6 * s) := by
  have hk : k ≤ s := h.2.2.numTapes_le
  obtain ⟨p, hhead, hhalt, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  obtain ⟨P, hPhead, hPlast, hPt, hPs⟩ := exists_runPath_tidy hmo hhead hhalt
  refine computesTidily_iff.mpr ⟨P, hPhead, hPlast, ?_, by lia⟩
  change P.length ≤ _
  change p.length ≤ t at ht
  lia

/-- If `tm` computes a function in time `t` and space `s`, then `tidy tm mark origin` computes it
tidily in time `2 * t + 9 * s + 5` and space `6 * s`. -/
theorem ComputesFunInTimeAndSpace.tidy (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {α β : Type*} {encIn : α ↪ List Symbol} {encOut : β ↪ List Symbol} {f : α → β} {t s : α → ℕ}
    (h : tm.ComputesFunInTimeAndSpace encIn encOut f t s) :
    ComputesFunTidilyInTimeAndSpace (tidy tm mark origin) encIn encOut f
      (fun a => 2 * t a + 9 * s a + 5) (fun a => 6 * s a) :=
  fun a => (h a).tidy hmo

/-- **Computable functions are tidily computable**, with linear time and space overhead. -/
theorem ComputableInTimeAndSpace.tidy {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {t s : α → ℕ} (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ComputableTidilyInTimeAndSpace f encIn encOut (fun a => 2 * t a + 9 * s a + 5)
      (fun a => 6 * s a) := by
  obtain ⟨k, State, _, tm, htm⟩ := h
  exact ⟨k + k, _, inferInstance, MultiTapeTM.tidy tm false true,
    htm.tidy (by decide)⟩

end Turing.MultiTapeTM
