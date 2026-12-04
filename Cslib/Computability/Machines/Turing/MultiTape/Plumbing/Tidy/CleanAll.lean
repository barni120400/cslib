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
* `Turing.MultiTapeTM.runsWithin_cleanAll`: its run from marked intervals to blank tapes.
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
theorem runsWithin_cleanAll (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {p : tm.RunPath input} (hhead : p.head = tm.initCfg input) (l r : Fin k → ℤ)
    (hV : ∀ i, p.visitedByTapeHead i = Finset.Icc (l i) (r i)) :
    (cleanAll k mark).RunsWithin
      (Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1)) fun i => Finset.Icc (l i - 1) (r i + 1))
      ((p.last.withHelpers fun i => markedTape mark origin (p.visitedByTapeHead i)).withState
        (some (cleanAll k mark).q₀))
      (Cfg.withHelpers ⟨none, p.last.inputPos, fun _ _ => none, fun _ => 0, p.last.output⟩
        fun _ _ => none)
      (3 * p.space + 6 * k + 1) := by
  have hmem (d : Cfg k Symbol State input) (hd : d ∈ p) (i : Fin k) :
      d.workTapePos i ∈ p.visitedByTapeHead i := p.mem_visitedByTapeHead.mpr ⟨d, hd, rfl⟩
  refine (runsWithin_seqAll_pairEmb p.last _ _ _ _ (fun i => 3 * (p.visitedByTapeHead i).card + 6)
    fun i => ?_).mono (fun _ => subset_rfl) (by
      simp [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape,
        Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm])
  have h0 := hmem _ p.head_mem i
  have hx := hmem _ p.last_mem i
  have htape (z : ℤ) (hz : p.last.workTapes i z ≠ none) : z ∈ p.visitedByTapeHead i :=
    p.mem_visitedByTapeHead_of_workTapes_ne (by rw [hhead]; exact hz)
  rw [hV i] at h0 hx htape ⊢
  exact runsWithin_cleanPair hmo (by simpa [hhead] using h0) hx htape

end Turing.MultiTapeTM
