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
* `Turing.MultiTapeTM.runsWithin_walkOver_clean`: the run of the walk that cleans the marked cells.
* `Turing.MultiTapeTM.runsWithin_cleanPair`: its run from a marked interval to blank tapes.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol} {mark origin : Symbol}
  {ip : Fin (input.length + 2)} {tape : ℤ → Option Symbol} {out : List Symbol} {l r x a b : ℤ}

/-- The machine that cleans a work tape and its helper tape, when the helper tape marks an interval
of cells that contains cell `0`, the head and every non-blank cell of the work tape. -/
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

/-- **The cleaning walk.** Started on cell `x` with the helper tape marking the cells `l, …, x`,
outside of which the work tape is blank, `walkOver (-1) true (some mark)` walks left to cell
`l - 1`. It blanks the work tape and leaves only the symbol on cell `0` of the helper tape. -/
theorem runsWithin_walkOver_clean (hmo : mark ≠ origin) (hl : l ≤ 0) (hx : l - 1 ≤ x)
    (htape : ∀ z, tape z ≠ none → l ≤ z ∧ z ≤ x) (ha : a ≤ l - 1) (hb : x ≤ b) :
    (walkOver (-1) true (some mark)).RunsWithin (fun _ => Finset.Icc a b)
      (pairCfg (some ()) ip tape (markedTape mark origin (Finset.Icc l x)) x out)
      (pairCfg none ip (fun _ => none) (markedTape mark origin ∅) (l - 1) out)
      ((x - (l - 1)).toNat + 1) := by
  induction hn : (x - (l - 1)).toNat generalizing x tape with
  | zero =>
    obtain rfl : x = l - 1 := by lia
    obtain rfl : tape = fun _ => none := funext fun z => by grind
    rw [Finset.Icc_eq_empty (by lia : ¬l ≤ l - 1)]
    exact .single (step_iff.mpr (step_stop (by simp [isSome_markedTape]; lia))) (by simp; lia)
      (by simp; lia)
  | succ n ih =>
    have h := ih (x := x - 1) (tape := Function.update tape x none) (by lia)
      (fun z hz => by grind [Function.update_apply]) (by lia) (by lia)
    refine .head (step_iff.mpr ?_) (by simp; lia) h
    rw [step_move (by simp [isSome_markedTape]; lia)]
    simp [markedTape_erase hmo (by lia : l ≤ x), sub_eq_add_neg]

/-- **The run of `cleanPair`.** Started with the helper tape marking the cells `l, …, r`, which
contain cell `0`, the head and every non-blank cell of the work tape, the machine halts with both
tapes blank and the heads on cell `0`. It takes at most three steps per marked cell and six more,
and its heads stay within `l - 1, …, r + 1`. -/
theorem runsWithin_cleanPair (hmo : mark ≠ origin) (h0 : 0 ∈ Finset.Icc l r)
    (hx : x ∈ Finset.Icc l r) (htape : ∀ z, tape z ≠ none → z ∈ Finset.Icc l r) :
    (cleanPair mark).RunsWithin (fun _ => Finset.Icc (l - 1) (r + 1))
      (pairCfg (some (cleanPair mark).q₀) ip tape (markedTape mark origin (Finset.Icc l r)) x out)
      (pairCfg none ip (fun _ => none) (fun _ => none) 0 out) (3 * (Finset.Icc l r).card + 6) := by
  simp only [Finset.mem_Icc] at h0 hx htape
  -- 1. right over the marked cells, to the first cell after them
  have h₁ := runsWithin_walkOver_right (ip := ip) (tape := tape) (out := out) true
    (helper := markedTape mark origin (Finset.Icc l r)) (x := x) (y := r + 1) (a := l - 1)
    (b := r + 1) (by lia) (fun z _ _ => by simp [isSome_markedTape]; lia)
    (by simp [isSome_markedTape]; lia) (by lia) le_rfl
  -- 2. back onto the last marked cell
  have h₂ := runsWithin_walkOver_left (ip := ip) (tape := tape) (out := out) false
    (helper := markedTape mark origin (Finset.Icc l r)) (x := r + 1) (y := r) (a := l - 1)
    (b := r + 1) (by lia) (fun z _ _ => by simp [isSome_markedTape]; lia)
    (by simp [isSome_markedTape]; lia) (by lia) le_rfl
  -- 3. left over the marked cells, cleaning them: only the symbol on cell `0` is left
  have h₃ := runsWithin_walkOver_clean (ip := ip) (out := out) (a := l - 1) (b := r + 1) hmo
    (by lia) (by lia) htape le_rfl (by lia)
  -- 4. right over the blank cells, to cell `0`
  have h₄ := runsWithin_walkOver_right (ip := ip) (tape := fun _ => none) (out := out) false
    (helper := markedTape mark origin ∅) (x := l - 1) (y := 0) (a := l - 1) (b := r + 1) (by lia)
    (fun z _ _ => by simp [isSome_markedTape]; lia) (by simp [isSome_markedTape]) le_rfl (by lia)
  -- 5. erase the symbol on cell `0`
  have h₅ := runsWithin_markHeads_pair (ip := ip) (tape := fun _ => none) (out := out)
    (helper := markedTape mark origin ∅) (x := 0) (S := Finset.Icc (l - 1) (r + 1)) none
    (by simp; lia)
  rw [markCell_none_markedTape_empty] at h₅
  exact (runsWithin_seq (runsWithin_seq (runsWithin_seq (runsWithin_seq h₁ rfl h₂) rfl h₃) rfl h₄)
    rfl h₅).mono (fun _ => subset_rfl) (by rw [Int.card_Icc]; lia)

end Turing.MultiTapeTM
