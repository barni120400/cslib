/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.CleanPair
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Cleaning all work tapes with the help of their helper tapes

`cleanAll k mark` runs `Turing.MultiTapeTM.cleanPair` on each work tape with its helper tape, one
pair after the other: on pair `i` it is `(cleanPair mark).extendTapes (pairEmb i)`, which leaves the
other tapes as they are.

## Main definitions

* `Turing.MultiTapeTM.pairEmb`: the embedding of a work tape and its helper tape as pair `i`.
* `Turing.MultiTapeTM.cleanAll`: the machine.

## Main results

* `Turing.MultiTapeTM.transformsWithinCells_cleanAll`: the run of `cleanAll` from marked intervals
  to blank tapes.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol} {mark origin : Symbol}

/-- The embedding that places a work tape and its helper tape on work tape `i` and helper tape `i`
of `k` work tapes with helper tapes. -/
def pairEmb (i : Fin k) : Fin (1 + 1) ↪ Fin (k + k) :=
  (finSumFinEquiv.symm.toEmbedding.trans ((tapeEmb i).sumMap (tapeEmb i))).trans
    finSumFinEquiv.toEmbedding

/-- The work tape of pair `i` is work tape `i`. -/
lemma pairEmb_zero (i : Fin k) : pairEmb i 0 = Fin.castAdd k i :=
  rfl

/-- The helper tape of pair `i` is helper tape `i`. -/
lemma pairEmb_one (i : Fin k) : pairEmb i 1 = Fin.natAdd k i :=
  rfl

/-- Different pairs share no tape. -/
lemma pairEmb_injective : ∀ (i i' : Fin k) (a b : Fin (1 + 1)),
    pairEmb i a = pairEmb i' b → i = i' := by
  simp [Fin.forall_fin_two, pairEmb_zero, pairEmb_one, Fin.castAdd_ne_natAdd,
    (Fin.castAdd_ne_natAdd _ _).symm, -Fin.natAdd_eq_addNat]

/-- Every tape is in a pair. -/
lemma exists_mem_range_pairEmb (l : Fin (k + k)) : ∃ i, l ∈ Set.range (pairEmb i) := by
  cases l using Fin.addCases with
  | left i => exact ⟨i, 0, rfl⟩
  | right i => exact ⟨i, 1, rfl⟩

/-- Restricted to pair `i`, a tuple `Fin.append f g` on work tapes with helper tapes is `f i`
followed by `g i`. -/
@[simp]
lemma append_pairEmb {α : Type*} (f g : Fin k → α) (i : Fin k) : ∀ a : Fin (1 + 1),
    Fin.append f g (pairEmb i a) = Fin.append (fun _ => f i) (fun _ => g i) a := by
  simp [Fin.forall_fin_two, pairEmb_zero, pairEmb_one, -Fin.natAdd_eq_addNat]

/-- The machine that cleans every work tape and its helper tape, one pair after the other. -/
noncomputable def cleanAll (k : ℕ) (mark : Symbol) :
    MultiTapeTM (k + k) Symbol (SeqAllState ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) k) :=
  seqAll k fun i => (cleanPair mark).extendTapes (pairEmb i)

/-- **The run of `cleanAll`.** After a run path of `tm` from its initial configuration, with each
helper tape `i` marking the cells `l i, …, r i` that the head of work tape `i` visits,
`cleanAll k mark` halts with all work and helper tapes blank and their heads on cell `0`. It takes
at most three steps per visited cell and `6 * k + 1` more, and its heads stay within
`l i - 1, …, r i + 1`. -/
theorem transformsWithinCells_cleanAll (hmo : mark ≠ origin) {tm : MultiTapeTM k Symbol State}
    {p : tm.RunPath input} (hhead : p.head = tm.initCfg input) (l r : Fin k → ℤ)
    (hvisited : ∀ i, p.visitedByTapeHead i = Finset.Icc (l i) (r i)) :
    (cleanAll k mark).TransformsWithinCells
      (p.last.tapes.withHelpers fun i => markedTape mark origin (p.visitedByTapeHead i))
      ⟨p.last.inputPos, fun _ _ => none, fun _ => 0, p.last.output⟩ (3 * p.space + 6 * k + 1)
      (Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1))
        fun i => Finset.Icc (l i - 1) (r i + 1)) := by
  have hx (i : Fin k) : p.last.workTapePos i ∈ Finset.Icc (l i) (r i) :=
    hvisited i ▸ p.mem_visitedByTapeHead.mpr ⟨_, p.last_mem, rfl⟩
  refine (transformsWithinCells_seqAll_extendTapes pairEmb pairEmb_injective
    (fun i => 3 * (p.visitedByTapeHead i).card + 6) (fun i => ?_) (by rfl) (by rfl)
    (fun j hj => ((exists_mem_range_pairEmb j).elim hj).elim) ?_).mono ?_ le_rfl
  · have h0 : 0 ∈ p.visitedByTapeHead i :=
      p.mem_visitedByTapeHead.mpr ⟨_, p.head_mem, by rw [hhead]; rfl⟩
    have htape (z : ℤ) (hz : p.last.workTapes i z ≠ none) : z ∈ p.visitedByTapeHead i :=
      p.mem_visitedByTapeHead_of_workTapes_ne (by rw [hhead]; exact hz)
    rw [hvisited i] at h0 htape
    simpa [hvisited i, Tapes.restrict, Tapes.pair, Tapes.withHelpers] using
      transformsWithinCells_cleanPair hmo h0 (hx i) htape
  · exact Fin.append_mem_append (fun i => Finset.Icc_subset_Icc (by lia) (by lia) (hx i))
      fun i => Finset.Icc_subset_Icc (by lia) (by lia) (hx i)
  · simp [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm]

end Turing.MultiTapeTM
