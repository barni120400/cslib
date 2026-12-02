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

/-- **The run of `cleanAll`.** Started with each helper tape `i` marking the cells `V i`, an
interval `l i, …, r i` that contains cell `0`, the head and every non-blank cell of work tape `i`,
the machine halts with all tapes blank and all heads on cell `0`. It takes three steps per marked
cell and six more for each pair, and the heads of a pair stay within that many cells of its marked
cells. -/
theorem runsWithin_cleanAll (hmo : mark ≠ origin) (c : Cfg k Symbol State input)
    {V : Fin k → Finset ℤ} (l r : Fin k → ℤ) (hV : ∀ i, V i = Finset.Icc (l i) (r i))
    (h0 : ∀ i, 0 ∈ V i) (hpos : ∀ i, c.workTapePos i ∈ V i)
    (htape : ∀ i z, c.workTapes i z ≠ none → z ∈ V i) :
    (cleanAll k mark).RunsWithin
      (Fin.append
        (fun i => Finset.Icc (l i - (3 * (V i).card + 6 : ℕ)) (r i + (3 * (V i).card + 6 : ℕ)))
        fun i => Finset.Icc (l i - (3 * (V i).card + 6 : ℕ)) (r i + (3 * (V i).card + 6 : ℕ)))
      ((c.withHelpers fun i => markedTape mark origin (V i)).withState
        (some (cleanAll k mark).q₀))
      (Cfg.withHelpers ⟨none, c.inputPos, fun _ _ => none, fun _ => 0, c.output⟩ fun _ _ => none)
      (∑ i, (3 * (V i).card + 6) + 1) := by
  simp only [hV] at h0 hpos htape ⊢
  -- the pairs before `j`, and the configuration in which they are clean
  let s (j : ℕ) : Finset (Fin k) := {i | (i : ℕ) < j}
  have hs (i : Fin k) : s (i + 1) = insert i (s i) := by
    ext j
    simp only [s, Finset.mem_filter_univ, Finset.mem_insert, Fin.ext_iff]
    lia
  have hi (i : Fin k) : i ∉ s i := by simp [s]
  let B (j : ℕ) : Cfg k Symbol Unit input :=
    ⟨none, c.inputPos, (s j).piecewise (fun _ _ => none) c.workTapes,
      (s j).piecewise (fun _ => 0) c.workTapePos, c.output⟩
  let H (j : ℕ) : Fin k → ℤ → Option Symbol :=
    (s j).piecewise (fun _ _ => none) fun i => markedTape mark origin (Finset.Icc (l i) (r i))
  let S (i : Fin k) : Finset ℤ :=
    Finset.Icc (l i - (3 * (Finset.Icc (l i) (r i)).card + 6 : ℕ))
      (r i + (3 * (Finset.Icc (l i) (r i)).card + 6 : ℕ))
  have hB (j : ℕ) (i : Fin k) : (B j).workTapePos i ∈ S i := by
    have h0 := h0 i
    have hpos := hpos i
    simp only [B, S, Finset.piecewise, Finset.mem_Icc] at h0 hpos ⊢
    split_ifs <;> lia
  have h := runsWithin_seqAll (fun i => (cleanPair mark).extendTapes (pairEmb i))
    (fun j => (B j).withHelpers (H j)) (fun i => 3 * (Finset.Icc (l i) (r i)).card + 6)
    (S := Fin.append S S)
    (fun i => by
      have h := runs_cleanPair hmo c.inputPos (c.workTapes i) (c.workTapePos i) c.output
        (h0 i) (hpos i) (htape i)
      have hpos := Finset.mem_Icc.mp (hpos i)
      have hS : Finset.Icc (c.workTapePos i - (3 * (Finset.Icc (l i) (r i)).card + 6 : ℕ))
          (c.workTapePos i + (3 * (Finset.Icc (l i) (r i)).card + 6 : ℕ)) ⊆ S i :=
        Finset.Icc_subset_Icc (by lia) (by lia)
      have h := runsWithin_extendTapes_pairEmb i ((B i).withState (some (cleanPair mark).q₀)) (H i)
        (S := S) (c₁ := ⟨none, c.inputPos, fun _ _ => none, fun _ => 0, c.output⟩)
        (helper₁ := fun _ _ => none) (by simpa [B, H, hi, Cfg.withState] using h) (hB i)
        (by simpa [B, hi, Cfg.withState] using hS)
      simp only [B, H] at h ⊢
      rw [hs i]
      simpa [Finset.piecewise_insert, Cfg.withHelpers, Cfg.withState] using h)
    (Cfg.workTapePos_withHelpers_mem (hB 0) _)
  have hs0 : s 0 = ∅ := Finset.ext fun i => by simp [s]
  have hsk : s k = Finset.univ := Finset.ext fun i => by simp [s]
  simp only [B, H] at h
  rw [hs0, hsk] at h
  simpa [cleanAll, S, Cfg.withHelpers, Cfg.withState] using h

end Turing.MultiTapeTM
