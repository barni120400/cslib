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

namespace CleanAll

variable {α : Type*}

/-- Replacing entry `i` by itself, in a tuple whose entries before `i` are `b`. -/
lemma update_self (f : Fin k → α) (b : α) (i : Fin k) :
    Function.update (fun j : Fin k => if (j : ℕ) < i then b else f j) i (f i) =
      fun j : Fin k => if (j : ℕ) < i then b else f j := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

/-- Replacing entry `i` by `b`, in a tuple whose entries before `i` are `b`. -/
lemma update_lt (f : Fin k → α) (b : α) (i : Fin k) :
    Function.update (fun j : Fin k => if (j : ℕ) < i then b else f j) i b =
      fun j : Fin k => if (j : ℕ) < i + 1 then b else f j := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · have := Fin.val_ne_of_ne hj
    rw [Function.update_of_ne hj]
    split_ifs <;> first | rfl | lia

end CleanAll

open CleanAll in
/-- **The run of `cleanAll`.** Started with each helper tape `i` marking the cells `l i, …, r i`,
which contain cell `0`, the head and every non-blank cell of work tape `i`, the machine halts with
all tapes blank and all heads on cell `0`. Its heads stay within `l i - 1, …, r i + 1`. -/
theorem runsWithin_cleanAll (hmo : mark ≠ origin) (c : Cfg k Symbol State input) (l r : Fin k → ℤ)
    (hl : ∀ i, l i ≤ 0) (hr : ∀ i, 0 ≤ r i) (hlx : ∀ i, l i ≤ c.workTapePos i)
    (hxr : ∀ i, c.workTapePos i ≤ r i)
    (htape : ∀ i z, c.workTapes i z ≠ none → l i ≤ z ∧ z ≤ r i) :
    (cleanAll k mark).RunsWithin
      (Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1)) fun i => Finset.Icc (l i - 1) (r i + 1))
      ((c.withHelpers fun i => markedTape mark origin (Finset.Icc (l i) (r i))).withState
        (some (cleanAll k mark).q₀))
      (Cfg.withHelpers ⟨none, c.inputPos, fun _ _ => none, fun _ => 0, c.output⟩ fun _ _ => none)
      (∑ i, (3 * (r i - l i).toNat + 9) + 1) := by
  -- the configuration in which the pairs before `j` are clean
  let B (j : ℕ) : Cfg k Symbol Unit input :=
    ⟨none, c.inputPos, fun i => if (i : ℕ) < j then fun _ => none else c.workTapes i,
      fun i => if (i : ℕ) < j then 0 else c.workTapePos i, c.output⟩
  let H (j : ℕ) : Fin k → ℤ → Option Symbol := fun i =>
    if (i : ℕ) < j then fun _ => none else markedTape mark origin (Finset.Icc (l i) (r i))
  have hB (j : ℕ) (i : Fin k) : (B j).workTapePos i ∈ Finset.Icc (l i - 1) (r i + 1) := by
    have := hl i
    have := hr i
    have := hlx i
    have := hxr i
    simp only [B, Finset.mem_Icc]
    split_ifs <;> lia
  have h := runsWithin_seqAll (fun i => (cleanPair mark).extendTapes (pairEmb i))
    (fun j => (B j).withHelpers (H j)) (fun i => 3 * (r i - l i).toNat + 9)
    (S := Fin.append (fun i => Finset.Icc (l i - 1) (r i + 1)) fun i =>
      Finset.Icc (l i - 1) (r i + 1))
    (fun i => by
      have h := runsWithin_extendTapes_pairEmb i (runsWithin_cleanPair hmo c.inputPos
        (c.workTapes i) (c.workTapePos i) c.output (hl i) (hr i) (hlx i) (hxr i) (htape i))
        (B i) (H i) (hB i) subset_rfl
      simp only [B, H, update_self (fun i => c.workTapes i), update_self (fun i => c.workTapePos i),
        update_self (fun i => markedTape mark origin (Finset.Icc (l i) (r i))),
        update_lt (fun i => c.workTapes i), update_lt (fun i => c.workTapePos i),
        update_lt (fun i => markedTape mark origin (Finset.Icc (l i) (r i)))] at h
      exact h)
    (Cfg.workTapePos_withHelpers_mem (hB 0) _)
  have h0 : (B 0).withHelpers (H 0) =
      (c.withHelpers fun i => markedTape mark origin (Finset.Icc (l i) (r i))).withState none := by
    simp [B, H, Cfg.withHelpers, Cfg.withState]
  have hk : (B k).withHelpers (H k) = Cfg.withHelpers
      ⟨none, c.inputPos, fun _ _ => none, fun _ => 0, c.output⟩ fun _ _ => none := by
    simp [B, H]
  rw [h0, hk] at h
  exact h

end Turing.MultiTapeTM
