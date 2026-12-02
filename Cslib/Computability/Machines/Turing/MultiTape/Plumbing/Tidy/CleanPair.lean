/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WalkOver
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Track

/-!
# Cleaning a work tape with the help of its helper tape

`cleanPair mark` is a machine on one work tape with its helper tape. It expects what
`Turing.MultiTapeTM.track` leaves: the helper tape marks an interval of cells that contains
cell `0`, the head and every non-blank cell of the work tape. It blanks both tapes and returns
the heads to cell `0`, in five steps:

1. `walkOver 1 true` walks right over the marked cells, to the first cell after them.
2. `walkOver (-1) false` steps back onto the last marked cell.
3. `walkOver (-1) true (some mark)` walks left over the marked cells and cleans them. It keeps the
   symbol on cell `0`, which is not `mark`.
4. `walkOver 1 false` walks right over the blank cells, to cell `0`.
5. `markHeads 1 none` erases the symbol on cell `0`.

## Main results

* `Turing.MultiTapeTM.cleanPair`: the machine.
* `Turing.MultiTapeTM.runsWithin_cleanPair`: its run from a marked interval to blank tapes.
-/

@[expose] public section

namespace Turing.MultiTapeTM

open WalkOver

variable {Symbol : Type*} {input : List Symbol} {mark origin : Symbol}
  {ip : Fin (input.length + 2)} {tape : ℤ → Option Symbol} {out : List Symbol} {l r x : ℤ}

/-- The machine that cleans a work tape and its helper tape, when the helper tape marks an interval
of cells that contains cell `0`, the head and every non-blank cell of the work tape. -/
noncomputable def cleanPair (mark : Symbol) :
    MultiTapeTM (1 + 1) Symbol ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) :=
  ((((walkOver 1 true).seq (walkOver (-1) false)).seq (walkOver (-1) true (some mark))).seq
    (walkOver 1 false)).seq (markHeads 1 none)

namespace CleanPair

/-- Step 1: from a marked cell, right to the first cell after the marked cells. -/
theorem runsWithin_right (hr : 0 ≤ r) (hlx : l ≤ x) (hxr : x ≤ r) :
    (walkOver 1 true).RunsWithin
      (Fin.append (fun _ => Finset.Icc (l - 1) (r + 1)) fun _ => Finset.Icc (l - 1) (r + 1))
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l r))
      (Cfg.withHelpers ⟨none, ip, fun _ => tape, fun _ => r + 1, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l r)) ((r - l).toNat + 2) := by
  have hn : x + ((1 : SignType) : ℤ) * ((r + 1 - x).toNat : ℤ) = r + 1 := by
    simp
    lia
  have h := runsWithin_walkOver_none 1 true ip tape (markedTape mark origin (Finset.Icc l r)) x out
    (r + 1 - x).toNat (S := Finset.Icc (l - 1) (r + 1))
    (fun z hz => by
      rw [cells_one, Finset.mem_Ico] at hz
      exact (isSome_markedTape ..).mpr (.inr (Finset.mem_Icc.mpr ⟨by lia, by lia⟩)))
    (by
      rw [hn]
      intro h
      rcases (isSome_markedTape ..).mp h with h | h
      · lia
      · rw [Finset.mem_Icc] at h
        lia)
    (fun z hz => by
      rw [cells_one, Finset.mem_Ico] at hz
      exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
  rw [hn] at h
  exact h.mono (fun _ => subset_rfl) (by lia)

/-- Step 2: from the first cell after the marked cells, back onto the last marked cell. -/
theorem runsWithin_back (hl : l ≤ 0) (hr : 0 ≤ r) :
    (walkOver (-1) false).RunsWithin
      (Fin.append (fun _ => Finset.Icc (l - 1) (r + 1)) fun _ => Finset.Icc (l - 1) (r + 1))
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => r + 1, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l r))
      (Cfg.withHelpers ⟨none, ip, fun _ => tape, fun _ => r, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l r)) 2 := by
  have hn : r + 1 + ((-1 : SignType) : ℤ) * ((1 : ℕ) : ℤ) = r := by simp
  have h := runsWithin_walkOver_none (-1) false ip tape (markedTape mark origin (Finset.Icc l r))
    (r + 1) out 1 (S := Finset.Icc (l - 1) (r + 1))
    (fun z hz => by
      rw [cells_neg_one, Finset.mem_Ioc] at hz
      refine Bool.eq_false_iff.mpr fun h => ?_
      rcases (isSome_markedTape ..).mp h with h | h
      · lia
      · rw [Finset.mem_Icc] at h
        lia)
    (by
      rw [hn]
      exact fun h => Bool.false_ne_true (h.symm.trans
        ((isSome_markedTape ..).mpr (.inr (Finset.mem_Icc.mpr ⟨by lia, le_rfl⟩)))))
    (fun z hz => by
      rw [cells_neg_one, Finset.mem_Ioc] at hz
      exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
  rwa [hn] at h

open scoped Classical in
/-- Step 3: from the last marked cell, left over the marked cells, cleaning them. Only the symbol
on cell `0` is left. -/
theorem runsWithin_erase (hmo : mark ≠ origin) (hl : l ≤ 0) (hr : 0 ≤ r)
    (htape : ∀ z, tape z ≠ none → l ≤ z ∧ z ≤ r) :
    (walkOver (-1) true (some mark)).RunsWithin
      (Fin.append (fun _ => Finset.Icc (l - 1) (r + 1)) fun _ => Finset.Icc (l - 1) (r + 1))
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => r, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l r))
      (Cfg.withHelpers ⟨none, ip, fun _ _ => none, fun _ => l - 1, out⟩ fun _ =>
        markedTape mark origin ∅) ((r - l).toNat + 2) := by
  have hn : r + ((-1 : SignType) : ℤ) * ((r - l + 1).toNat : ℤ) = l - 1 := by
    simp
    lia
  have h := runsWithin_walkOver (-1) true (some mark) ip tape
    (markedTape mark origin (Finset.Icc l r)) r out (r - l + 1).toNat
    (S := Finset.Icc (l - 1) (r + 1))
    (fun z hz => by
      rw [cells_neg_one, Finset.mem_Ioc] at hz
      exact (isSome_markedTape ..).mpr (.inr (Finset.mem_Icc.mpr ⟨by lia, by lia⟩)))
    (by
      rw [hn]
      intro h
      rcases (isSome_markedTape ..).mp h with h | h
      · lia
      · rw [Finset.mem_Icc] at h
        lia)
    (fun z hz => by
      rw [cells_neg_one, Finset.mem_Ioc] at hz
      exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
  -- the work tape is blank outside the cells of the walk
  have htape' : (cells r (-1) (r - l + 1).toNat).piecewise
      (fun z => if (some mark).isSome then none else tape z) tape = fun _ => none := by
    funext z
    by_cases hz : z ∈ cells r (-1) (r - l + 1).toNat
    · simp [Finset.piecewise_eq_of_mem _ _ _ hz]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hz]
      rw [cells_neg_one, Finset.mem_Ioc] at hz
      by_contra hne
      have := htape z hne
      lia
  -- the helper tape keeps the symbol on cell `0` only
  have hhelper' : (cells r (-1) (r - l + 1).toNat).piecewise
      (fun z => if markedTape mark origin (Finset.Icc l r) z = some mark then none
        else markedTape mark origin (Finset.Icc l r) z) (markedTape mark origin (Finset.Icc l r)) =
      markedTape mark origin ∅ := by
    funext z
    by_cases hz : z ∈ cells r (-1) (r - l + 1).toNat
    · rw [Finset.piecewise_eq_of_mem _ _ _ hz]
      rw [cells_neg_one, Finset.mem_Ioc] at hz
      by_cases h0 : z = 0
      · simp [markedTape, h0, hmo.symm]
      · have : z ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨by lia, by lia⟩
        simp [markedTape, h0, this]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hz]
      rw [cells_neg_one, Finset.mem_Ioc] at hz
      by_cases h0 : z = 0
      · simp [markedTape, h0]
      · have : z ∉ Finset.Icc l r := fun h => by
          rw [Finset.mem_Icc] at h
          lia
        simp [markedTape, h0, this]
  rw [hn, htape', hhelper'] at h
  exact h.mono (fun _ => subset_rfl) (by lia)

/-- Step 4: from the first cell before the marked cells, right over the blank cells to cell `0`. -/
theorem runsWithin_home (hl : l ≤ 0) (hr : 0 ≤ r) :
    (walkOver 1 false).RunsWithin
      (Fin.append (fun _ => Finset.Icc (l - 1) (r + 1)) fun _ => Finset.Icc (l - 1) (r + 1))
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => l - 1, out⟩ fun _ =>
        markedTape mark origin ∅)
      (Cfg.withHelpers ⟨none, ip, fun _ => tape, fun _ => 0, out⟩ fun _ =>
        markedTape mark origin ∅) ((r - l).toNat + 2) := by
  have hn : l - 1 + ((1 : SignType) : ℤ) * ((1 - l).toNat : ℤ) = 0 := by
    simp
    lia
  have h := runsWithin_walkOver_none 1 false ip tape (markedTape mark origin ∅) (l - 1) out
    (1 - l).toNat (S := Finset.Icc (l - 1) (r + 1))
    (fun z hz => by
      rw [cells_one, Finset.mem_Ico] at hz
      refine Bool.eq_false_iff.mpr fun h => ?_
      rcases (isSome_markedTape ..).mp h with h | h
      · lia
      · simp at h)
    (by
      rw [hn]
      exact fun h => Bool.false_ne_true (h.symm.trans ((isSome_markedTape ..).mpr (.inl rfl))))
    (fun z hz => by
      rw [cells_one, Finset.mem_Ico] at hz
      exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
  rw [hn] at h
  exact h.mono (fun _ => subset_rfl) (by lia)

end CleanPair

open CleanPair in
/-- **The run of `cleanPair`.** Started with the helper tape marking the cells `l, …, r`, which
contain cell `0`, the head and every non-blank cell of the work tape, the machine halts with both
tapes blank and the heads on cell `0`. It takes at most `3 * (r - l) + 9` steps and its heads stay
within `l - 1, …, r + 1`. -/
theorem runsWithin_cleanPair (hmo : mark ≠ origin) (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (x : ℤ) (out : List Symbol) {l r : ℤ} (hl : l ≤ 0) (hr : 0 ≤ r)
    (hlx : l ≤ x) (hxr : x ≤ r) (htape : ∀ z, tape z ≠ none → l ≤ z ∧ z ≤ r) :
    (cleanPair mark).RunsWithin
      (Fin.append (fun _ => Finset.Icc (l - 1) (r + 1)) fun _ => Finset.Icc (l - 1) (r + 1))
      (Cfg.withHelpers ⟨some (cleanPair mark).q₀, ip, fun _ => tape, fun _ => x, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l r))
      (Cfg.withHelpers ⟨none, ip, fun _ _ => none, fun _ => 0, out⟩ fun _ _ => none)
      (3 * (r - l).toNat + 9) := by
  have h₅ := runsWithin_markHeads (none : Option Symbol)
    (⟨none, ip, fun _ _ => none, fun _ => 0, out⟩ : Cfg 1 Symbol Unit input)
    (fun _ => markedTape mark origin ∅) (S := fun _ => Finset.Icc (l - 1) (r + 1))
    (fun _ => Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
  have hblank : markCell none (markedTape mark origin ∅) 0 = fun _ => none := by
    funext z
    by_cases h0 : z = 0 <;> simp [markCell, markedTape, h0]
  simp only [hblank] at h₅
  exact (runsWithin_seq (runsWithin_seq (runsWithin_seq (runsWithin_seq
    (runsWithin_right hr hlx hxr) rfl (runsWithin_back hl hr)) rfl
    (runsWithin_erase hmo hl hr htape)) rfl (runsWithin_home hl hr)) rfl h₅).mono
    (fun _ => subset_rfl) (by lia)

end Turing.MultiTapeTM
