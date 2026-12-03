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

/-- Replacing entry `i` by `b`, in a tuple whose entries before `i` are `b`. -/
private lemma update_ite_lt {α : Type*} (f : Fin k → α) (b : α) (i : Fin k) :
    Function.update (fun j : Fin k => if j < i then b else f j) i b =
      fun j : Fin k => if (j : ℕ) < i + 1 then b else f j := by
  funext j
  grind [Function.update_apply]

/-- **The run of `cleanAll`.** After a run path of `tm` from its initial configuration, with each
helper tape `i` marking the cells `l i, …, r i` that the head of work tape `i` visits, the machine
halts with all tapes blank and all heads on cell `0`. Its heads stay within `l i - 1, …, r i + 1`.
-/
theorem runsWithin_cleanAll (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {p : tm.RunPath input} (hhead : p.head = tm.initCfg input) (l r : Fin k → ℤ)
    (hV : ∀ i, p.visitedByTapeHead i = Finset.Icc (l i) (r i)) :
    (cleanAll k mark).RunsWithin
      (Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1)) fun i => Finset.Icc (l i - 1) (r i + 1))
      ((p.last.withHelpers fun i => markedTape mark origin (p.visitedByTapeHead i)).withState
        (some (cleanAll k mark).q₀))
      (Cfg.withHelpers ⟨none, p.last.inputPos, fun _ _ => none, fun _ => 0, p.last.output⟩
        fun _ _ => none)
      (∑ i, (3 * (p.visitedByTapeHead i).card + 6) + 1) := by
  -- the marked cells contain cell `0`, the heads and every non-blank cell
  have hmem (d : Cfg k Symbol State input) (hd : d ∈ p) (i : Fin k) :
      d.workTapePos i ∈ Finset.Icc (l i) (r i) :=
    hV i ▸ p.mem_visitedByTapeHead.mpr ⟨d, hd, rfl⟩
  have h0 (i : Fin k) : 0 ∈ Finset.Icc (l i) (r i) := by simpa [hhead] using hmem _ p.head_mem i
  have htape (i : Fin k) (z : ℤ) (hz : p.last.workTapes i z ≠ none) : z ∈ Finset.Icc (l i) (r i) :=
    hV i ▸ p.mem_visitedByTapeHead_of_workTapes_ne (by rw [hhead]; exact hz)
  simp only [hV]
  -- the configuration in which the pairs before `j` are clean
  let B (j : ℕ) : Cfg k Symbol Unit input :=
    ⟨none, p.last.inputPos, fun i => if (i : ℕ) < j then fun _ => none else p.last.workTapes i,
      fun i => if (i : ℕ) < j then 0 else p.last.workTapePos i, p.last.output⟩
  let H (j : ℕ) (i : Fin k) : ℤ → Option Symbol :=
    if (i : ℕ) < j then fun _ => none else markedTape mark origin (Finset.Icc (l i) (r i))
  have hB (j : ℕ) (i : Fin k) : (B j).workTapePos i ∈ Finset.Icc (l i - 1) (r i + 1) := by
    have := h0 i
    have := hmem _ p.last_mem i
    simp only [B, Finset.mem_Icc] at *
    split_ifs <;> lia
  have h := runsWithin_seqAll (fun i => (cleanPair mark).extendTapes (pairEmb i))
    (fun j => (B j).withHelpers (H j)) (fun i => 3 * (Finset.Icc (l i) (r i)).card + 6)
    (S := Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1)) fun i =>
      Finset.Icc (l i - 1) (r i + 1))
    (fun i => by
      have h := runsWithin_extendTapes_restrict (pairEmb i)
        (((B i).withState (some (cleanPair mark).q₀)).withHelpers (H i))
        (by simpa [B, H, Cfg.withState] using
          runsWithin_cleanPair hmo (h0 i) (hmem _ p.last_mem i) (htape i))
        (subset_append_pairEmb i fun i => Finset.Icc (l i - 1) (r i + 1))
        (Cfg.workTapePos_withHelpers_mem (hB i) (H i))
      rw [embed_pairEmb] at h
      simpa [B, H, update_ite_lt, Cfg.withHelpers, Cfg.withState] using h)
    (Cfg.workTapePos_withHelpers_mem (hB 0) _)
  simpa [B, H, cleanAll, Cfg.withHelpers, Cfg.withState] using h

end Turing.MultiTapeTM
