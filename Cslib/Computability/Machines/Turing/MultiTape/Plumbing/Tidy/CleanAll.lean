/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.PairEmb
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.CleanPair

/-!
# Cleaning all work tapes with the help of their helper tapes

`cleanAll k mark` runs `Turing.MultiTapeTM.cleanPair` on each work tape with its helper tape, one
pair after the other.

## Main results

* `Turing.MultiTapeTM.cleanAll`: the machine.
* `Turing.MultiTapeTM.transforms_cleanAll`: its run from marked intervals to blank tapes.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol} {mark origin : Symbol}

/-- The machine that cleans every work tape and its helper tape, one pair after the other. -/
noncomputable def cleanAll (k : ℕ) (mark : Symbol) :
    MultiTapeTM (k + k) Symbol (SeqAllState ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) k) :=
  seqAll k fun i => (cleanPair mark).extendTapes (pairEmb i)

/-- **The run of `cleanAll`.** After a run path of `tm` from its initial configuration, with each
helper tape `i` marking the cells `l i, …, r i` that the head of work tape `i` visits, the machine
halts with all tapes blank and all heads on cell `0`. It takes three steps per visited cell and
`6 * k + 1` more, and its heads stay within `l i - 1, …, r i + 1`. -/
theorem transforms_cleanAll (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {p : tm.RunPath input} (hhead : p.head = tm.initCfg input) (l r : Fin k → ℤ)
    (hV : ∀ i, p.visitedByTapeHead i = Finset.Icc (l i) (r i)) :
    (cleanAll k mark).Transforms
      (Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1)) fun i => Finset.Icc (l i - 1) (r i + 1))
      (p.last.withHelpers fun i => markedTape mark origin (p.visitedByTapeHead i)).tapes
      ⟨p.last.inputPos, fun _ _ => none, fun _ => 0, p.last.output⟩
      (3 * p.space + 6 * k + 1) := by
  have hx (i : Fin k) : p.last.workTapePos i ∈ Finset.Icc (l i) (r i) :=
    hV i ▸ p.runsWithin.workTapePos_mem_right i
  refine (transforms_seqAll_extendTapes pairEmb pairEmb_injective
    (S := fun i _ => Finset.Icc (l i - 1) (r i + 1))
    (fun i => 3 * (p.visitedByTapeHead i).card + 6) (fun i => ?_) (by rfl) (by rfl)
    (fun j hj => ((exists_mem_range_pairEmb j).elim hj).elim) (fun i a => ?_) ?_).mono
    (fun _ => subset_rfl) ?_
  · have h0 := p.runsWithin.workTapePos_mem_left i
    have htape (z : ℤ) (hz : p.last.workTapes i z ≠ none) : z ∈ p.visitedByTapeHead i :=
      p.mem_visitedByTapeHead_of_workTapes_ne (by rw [hhead]; exact hz)
    rw [hV i] at h0 htape
    simpa [hV i, Tapes.restrict, Tapes.pair, Cfg.tapes] using
      transforms_cleanPair hmo (by simpa [hhead] using h0) (hx i) htape
  · simp
  · exact Fin.append_mem_append (fun i => Finset.Icc_subset_Icc (by lia) (by lia) (hx i))
      fun i => Finset.Icc_subset_Icc (by lia) (by lia) (hx i)
  · simp [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm]

end Turing.MultiTapeTM
