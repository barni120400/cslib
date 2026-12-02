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

/-- **Every computation can be made tidy.** If `tm` computes `output` from `input` in time `t` and
space `s`, then `tidy tm mark origin` computes it tidily in time `2 * t + 9 * s + 5` and space
`6 * s`. -/
theorem ComputesInTimeAndSpace.tidy (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {input output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s) :
    (tidy tm mark origin).ComputesTidilyInTimeAndSpace input output (2 * t + 9 * s + 5)
      (6 * s) := by
  have hk : k ≤ s := h.2.2.numTapes_le
  obtain ⟨p, hhead, hhalt, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  -- the cells each head visits form an interval, which contains cell `0`, the last cell of the
  -- head and every non-blank cell of its tape
  choose l r hV using fun i => p.exists_visitedByTapeHead_eq_Icc i
  have hmem (d : Cfg k Symbol State input) (hd : d ∈ p) (i : Fin k) :
      l i ≤ d.workTapePos i ∧ d.workTapePos i ≤ r i :=
    Finset.mem_Icc.mp (hV i ▸ p.mem_visitedByTapeHead.mpr ⟨d, hd, rfl⟩)
  have h0 (i : Fin k) : l i ≤ 0 ∧ 0 ≤ r i := by simpa [hhead] using hmem _ p.head_mem i
  have hlast := hmem _ p.last_mem
  have htape (i : Fin k) (z : ℤ) (hz : p.last.workTapes i z ≠ none) : l i ≤ z ∧ z ≤ r i :=
    Finset.mem_Icc.mp (hV i ▸ p.mem_visitedByTapeHead_of_workTapes_ne (by rw [hhead]; exact hz))
  have hspace (i : Fin k) : p.spaceUsedByTape i = (r i - l i).toNat + 1 := by
    have := hlast i
    rw [RunPath.spaceUsedByTape, hV i, Int.card_Icc]
    lia
  have hsum : ∑ i, (r i - l i).toNat + k ≤ s := by
    simpa only [RunPath.space, hspace, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] using hs
  -- the three runs
  have h₁ := runsWithin_track tm mark origin hhead hhalt
  rw [funext hV] at h₁
  have h₂ := runsWithin_cleanAll hmo p.last l r (fun i => (h0 i).1) (fun i => (h0 i).2)
    (fun i => (hlast i).1) (fun i => (hlast i).2) htape
  have h₃ := runsWithin_rewindInput
    (S := Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1)) fun i =>
      Finset.Icc (l i - 1) (r i + 1))
    (Cfg.withHelpers (State := SeqAllState ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) k)
      ⟨none, p.last.inputPos, fun _ _ => none, fun _ => 0, p.last.output⟩ fun _ _ => none)
    (Cfg.workTapePos_withHelpers_mem (fun i => Finset.mem_Icc.mpr ⟨by have := h0 i; lia,
      by have := h0 i; lia⟩) _)
  obtain ⟨P, hPhead, hPlast, hPt, hPS⟩ := runsWithin_seq (runsWithin_seq (h₁.mono (fun j => by
    cases j using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.append_left]
      exact Finset.Icc_subset_Icc (by lia) (by lia)
    | right i =>
      rw [Fin.append_right, Fin.append_right]
      exact Finset.Icc_subset_Icc (by lia) (by lia)) le_rfl) rfl h₂) rfl h₃
  refine computesTidily_iff.mpr ⟨P, hPhead.trans ?_, hPlast.trans ?_, ?_, ?_⟩
  · rw [← Cfg.init_eq_wordsCfg]
    rfl
  · refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext j <;> cases j using Fin.addCases <;>
      simp [wordsCfg, Cfg.withHelpers, Cfg.mapState]
  · have hin : (p.last.inputPos : ℕ) ≤ 1 + p.length := by
      simpa [hhead, add_comm] using inputPos_last_runPath_le p
    change P.length ≤ p.length + 2 + (∑ i, (3 * (r i - l i).toNat + 9) + 1) +
      (p.last.inputPos.val - 1 + 2) at hPt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hPt
    change P.length ≤ _
    lia
  · refine (P.space_le_sum_card hPS).trans ?_
    have hcard (i : Fin k) : (Finset.Icc (l i - 1) (r i + 1)).card = (r i - l i).toNat + 3 := by
      have := hlast i
      rw [Int.card_Icc]
      lia
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hcard, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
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
