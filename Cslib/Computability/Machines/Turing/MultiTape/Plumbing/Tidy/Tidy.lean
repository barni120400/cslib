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
* `Turing.MultiTapeTM.runsWithin_tidy`: its run, following a halting run path of `tm`.
* `Turing.MultiTapeTM.ComputesInTimeAndSpace.tidy`: if `tm` computes an output in time `t` and
  space `s`, then `tidy tm mark origin` computes it tidily in time `2 * t + 9 * s + 5` and space
  `38 * s`.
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

/-- **The run of `tidy`.** If the head of each work tape `i` visits the cells `l i, …, r i` on a
halting run path of `tm`, then `tidy tm mark origin` runs from its initial configuration to the
configuration with the output of the path, blank work tapes and all heads back on their starting
cells. It takes at most twice the steps of the path, three steps per visited cell and `6 * k + 5`
more, and the heads of a pair stay within three cells per visited cell and six more of the cells
`l i, …, r i`. -/
theorem runsWithin_tidy (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {input : List Symbol} {p : tm.RunPath input} (hhead : p.head = tm.initCfg input)
    (hlast : p.last.Halted) (l r : Fin k → ℤ)
    (hV : ∀ i, p.visitedByTapeHead i = Finset.Icc (l i) (r i)) :
    (tidy tm mark origin).RunsWithin
      (Fin.append
        (fun i => Finset.Icc (l i - (3 * (p.visitedByTapeHead i).card + 6 : ℕ))
          (r i + (3 * (p.visitedByTapeHead i).card + 6 : ℕ)))
        fun i => Finset.Icc (l i - (3 * (p.visitedByTapeHead i).card + 6 : ℕ))
          (r i + (3 * (p.visitedByTapeHead i).card + 6 : ℕ)))
      (wordsCfg input (some (tidy tm mark origin).q₀) (fun _ => []) [])
      (wordsCfg input none (fun _ => []) p.last.output)
      (2 * p.length + 3 * p.space + 6 * k + 5) := by
  have hmem (d : Cfg k Symbol State input) (hd : d ∈ p) (i : Fin k) :
      d.workTapePos i ∈ p.visitedByTapeHead i := p.mem_visitedByTapeHead.mpr ⟨d, hd, rfl⟩
  have h0 (i : Fin k) : 0 ∈ p.visitedByTapeHead i := by simpa [hhead] using hmem _ p.head_mem i
  have hS (i : Fin k) : p.visitedByTapeHead i ⊆
      Finset.Icc (l i - (3 * (p.visitedByTapeHead i).card + 6 : ℕ))
        (r i + (3 * (p.visitedByTapeHead i).card + 6 : ℕ)) :=
    (hV i).trans_subset (Finset.Icc_subset_Icc (by lia) (by lia))
  have h₁ := runsWithin_track tm mark origin hhead hlast
  have h₂ := runsWithin_cleanAll hmo p.last l r hV h0 (hmem _ p.last_mem) fun i z hz =>
    p.mem_visitedByTapeHead_of_workTapes_ne (by rw [hhead]; exact hz)
  have h₃ := runsWithin_rewindInput
    (Cfg.withHelpers (State := SeqAllState ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) k)
      ⟨none, p.last.inputPos, fun _ _ => none, fun _ => 0, p.last.output⟩ fun _ _ => none)
    (Cfg.workTapePos_withHelpers_mem (fun i => hS i (h0 i)) _)
  obtain ⟨P, hPhead, hPlast, hPt, hPS⟩ := runsWithin_seq (runsWithin_seq
    (h₁.mono (by simpa [Fin.forall_fin_add] using hS) le_rfl) rfl h₂) rfl h₃
  refine ⟨P, hPhead.trans ?_, hPlast.trans ?_, hPt.trans ?_, hPS⟩
  · rw [← Cfg.init_eq_wordsCfg]
    rfl
  · refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext j <;> cases j using Fin.addCases <;>
      simp [wordsCfg, Cfg.withHelpers, Cfg.mapState]
  · have hin : (p.last.inputPos : ℕ) ≤ 1 + p.length := by
      simpa [hhead, add_comm] using inputPos_last_runPath_le p
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Cfg.withHelpers_inputPos]
    change _ + (3 * p.space + k * 6 + 1) + _ ≤ _
    lia

/-- **Every computation can be made tidy.** If `tm` computes `output` from `input` in time `t` and
space `s`, then `tidy tm mark origin` computes it tidily in time `2 * t + 9 * s + 5` and space
`38 * s`. -/
theorem ComputesInTimeAndSpace.tidy (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {input output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s) :
    (tidy tm mark origin).ComputesTidilyInTimeAndSpace input output (2 * t + 9 * s + 5)
      (38 * s) := by
  have hk : k ≤ s := h.2.2.numTapes_le
  obtain ⟨p, hhead, hhalt, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  choose l r hV using p.exists_visitedByTapeHead_eq_Icc
  obtain ⟨P, hPhead, hPlast, hPt, hPS⟩ := runsWithin_tidy hmo hhead hhalt l r hV
  refine computesTidily_iff.mpr ⟨P, hPhead, hPlast, ?_, ?_⟩
  · change P.length ≤ _
    change p.length ≤ t at ht
    lia
  · refine (P.space_le_sum_card hPS).trans ?_
    have hcard (i : Fin k) : (Finset.Icc (l i - (3 * (p.visitedByTapeHead i).card + 6 : ℕ))
        (r i + (3 * (p.visitedByTapeHead i).card + 6 : ℕ))).card ≤
        7 * (p.visitedByTapeHead i).card + 12 := by
      rw [Int.card_Icc, hV i, Int.card_Icc]
      lia
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcard i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    change _ ≤ 7 * p.space + k * 12 at hsum
    lia

/-- If `tm` computes a function in time `t` and space `s`, then `tidy tm mark origin` computes it
tidily in time `2 * t + 9 * s + 5` and space `38 * s`. -/
theorem ComputesFunInTimeAndSpace.tidy (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {α β : Type*} {encIn : α ↪ List Symbol} {encOut : β ↪ List Symbol} {f : α → β} {t s : α → ℕ}
    (h : tm.ComputesFunInTimeAndSpace encIn encOut f t s) :
    ComputesFunTidilyInTimeAndSpace (tidy tm mark origin) encIn encOut f
      (fun a => 2 * t a + 9 * s a + 5) (fun a => 38 * s a) :=
  fun a => (h a).tidy hmo

/-- **Computable functions are tidily computable**, with linear time and space overhead. -/
theorem ComputableInTimeAndSpace.tidy {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {t s : α → ℕ} (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ComputableTidilyInTimeAndSpace f encIn encOut (fun a => 2 * t a + 9 * s a + 5)
      (fun a => 38 * s a) := by
  obtain ⟨k, State, _, tm, htm⟩ := h
  exact ⟨k + k, _, inferInstance, MultiTapeTM.tidy tm false true,
    htm.tidy (by decide)⟩

end Turing.MultiTapeTM
