/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.WalkOver
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Track

/-!
# Cleaning a work tape with the help of its helper tape

`cleanPair mark` is a machine on one work tape with its helper tape. It expects what
`Turing.MultiTapeTM.track` leaves: the helper tape marks an interval of cells that contains
cell `0`, the head and every non-blank cell of the work tape. It blanks both tapes and returns
the heads to cell `0`. It is five machines joined by `seq`:

1. `walkOver 1 true` walks right over the marked cells, to the first cell after them.
2. `walkOver (-1) false` steps back onto the last marked cell.
3. `walkOver (-1) true (some mark)` walks left over the marked cells and cleans them. It keeps the
   symbol on cell `0`, which is not `mark`.
4. `walkOver 1 false` walks right over the blank cells, to cell `0`.
5. `markHeads 1 none` erases the symbol on cell `0`.

## Main definitions

* `Turing.MultiTapeTM.cleanPair`: the machine.

## Main results

* `Turing.MultiTapeTM.transformsWithinCells_walkOver_clean`: the run of the walk that cleans the
  marked cells.
* `Turing.MultiTapeTM.transformsWithinCells_cleanPair`: the run of `cleanPair` from a marked
  interval to blank tapes.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol} {mark origin : Symbol}
  {ip : Fin (input.length + 2)} {tape : ℤ → Option Symbol} {out : List Symbol} {l r x a b : ℤ}

/-- The machine that blanks a work tape and its helper tape and returns their heads to cell `0`,
when the helper tape marks an interval of cells that contains cell `0`, the head and every
non-blank cell of the work tape. -/
noncomputable def cleanPair (mark : Symbol) :
    MultiTapeTM (1 + 1) Symbol ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) :=
  ((((walkOver 1 true).seq (walkOver (-1) false)).seq (walkOver (-1) true (some mark))).seq
    (walkOver 1 false)).seq (markHeads 1 none)

open WalkOver

open scoped Classical in
/-- Erasing `mark` on cell `x` of a helper tape that marks the cells `l, …, x` leaves it marking
`l, …, x - 1`. Cell `0` keeps its symbol, which is not `mark`. -/
lemma markedTape_erase (hmo : mark ≠ origin) (hlx : l ≤ x) :
    (if markedTape mark origin (Finset.Icc l x) x = some mark then
        Function.update (markedTape mark origin (Finset.Icc l x)) x none
      else markedTape mark origin (Finset.Icc l x)) =
      markedTape mark origin (Finset.Icc l (x - 1)) := by
  funext z
  by_cases hx : x = 0 <;> by_cases hz : z = x <;>
    simp [markedTape, hx, hz, hlx, hmo.symm] <;> grind

/-- Started on cell `x` with the helper tape marking the cells `l, …, x`, outside of which the work
tape is blank, `walkOver (-1) true (some mark)` walks left to cell `l - 1`, in one step per marked
cell and one more. It blanks the work tape and leaves only the symbol on cell `0` of the helper
tape. -/
theorem transformsWithinCells_walkOver_clean (hmo : mark ≠ origin) (hl : l ≤ 0) (hx : l - 1 ≤ x)
    (htape : ∀ z, tape z ≠ none → l ≤ z ∧ z ≤ x) (ha : a ≤ l - 1) (hb : x ≤ b) :
    (walkOver (-1) true (some mark)).TransformsWithinCells
      (.pair ip tape (markedTape mark origin (Finset.Icc l x)) x out)
      (.pair ip (fun _ => none) (markedTape mark origin ∅) (l - 1) out)
      ((x - (l - 1)).toNat + 1) fun _ => Finset.Icc a b := by
  induction hn : (x - (l - 1)).toNat generalizing x tape with
  | zero =>
    obtain rfl : x = l - 1 := by lia
    obtain rfl : tape = fun _ => none := funext fun z => by grind
    rw [Finset.Icc_eq_empty (by lia : ¬l ≤ l - 1)]
    exact .single (mem_stepRel_iff.mpr (step_stop (by simp [isSome_markedTape]; lia)))
      (by simp; lia) (by simp; lia)
  | succ n ih =>
    have h := ih (x := x - 1) (tape := Function.update tape x none) (by lia)
      (fun z hz => by grind [Function.update_apply]) (by lia) (by lia)
    refine .head (mem_stepRel_iff.mpr ?_) (by simp; lia) h
    rw [step_move (by simp [isSome_markedTape]; lia)]
    simp [markedTape_erase hmo (by lia : l ≤ x), sub_eq_add_neg]

/-- **The run of `cleanPair`.** Started with the helper tape marking the cells `l, …, r`, which
contain cell `0`, the head and every non-blank cell of the work tape, the machine halts with both
tapes blank and the heads on cell `0`. It takes at most three steps per marked cell and six more,
and its heads stay within `l - 1, …, r + 1`. -/
theorem transformsWithinCells_cleanPair (hmo : mark ≠ origin) (h0 : 0 ∈ Finset.Icc l r)
    (hx : x ∈ Finset.Icc l r) (htape : ∀ z, tape z ≠ none → z ∈ Finset.Icc l r) :
    (cleanPair mark).TransformsWithinCells
      (.pair ip tape (markedTape mark origin (Finset.Icc l r)) x out)
      (.pair ip (fun _ => none) (fun _ => none) 0 out) (3 * (Finset.Icc l r).card + 6)
      fun _ => Finset.Icc (l - 1) (r + 1) := by
  simp only [Finset.mem_Icc] at h0 hx htape
  -- the five machines, in the order of `cleanPair`; the symbol on cell `0` is erased last
  have h := ((((transformsWithinCells_walkOver (ip := ip) (tape := tape) (out := out)
      (cells := Finset.Icc (l - 1) (r + 1)) (helper := markedTape mark origin (Finset.Icc l r))
      (x := x) (y := r + 1) 1 true (r + 1 - x).toNat ?_ ?_ ?_ ?_).seq
    (transformsWithinCells_walkOver (y := r) (-1) false 1 ?_ ?_ ?_ ?_)).seq
    (transformsWithinCells_walkOver_clean (l := l) hmo ?_ ?_ htape ?_ ?_)).seq
    (transformsWithinCells_walkOver (y := 0) 1 false (1 - l).toNat ?_ ?_ ?_ ?_)).seq
    (transformsWithinCells_markHeads_pair none ?_)
  · rw [markCell_none_markedTape_empty] at h
    exact h.mono (by rw [Int.card_Icc]; lia) le_rfl
  all_goals grind [isSome_markedTape, SignType.coe_one, SignType.coe_neg_one]

end Turing.MultiTapeTM
