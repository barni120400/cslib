/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Space.TransformsWithinCells
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.HelperTapes

/-!
# A machine that walks over the marked cells of a helper tape

`walkOver d marked erase` is a machine on one work tape with its helper tape (see
`Turing.Tapes.pair`). The two heads move together by `d`, for as long as the helper cell under
the head is marked (`marked = true`) or blank (`marked = false`), and the machine halts on the first
cell that is not. It never moves the input head and never outputs.

With `erase = some s` it also cleans the cells it walks over: it blanks the work cell, and the
helper cell if it holds `s`. A helper cell holding another symbol is kept, so that a cell can stay
marked while the others are cleaned.

## Main definitions

* `Turing.MultiTapeTM.walkOver`: the machine.

## Main results

* `Turing.MultiTapeTM.WalkOver.step_move` and `Turing.MultiTapeTM.WalkOver.step_stop`: the step of
  `walkOver` on a cell it walks over, and on the cell it halts on.
* `Turing.MultiTapeTM.transformsWithinCells_walkOver`: the run of `walkOver` over the cells it
  walks over, to the cell it halts on, when it does not erase.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol}

open scoped Classical in
/-- The machine on one work tape with its helper tape that moves both heads by `d` while the helper
cell under them is marked (`marked = true`) or blank (`marked = false`), and then halts. With
`erase = some s` it blanks the work cells it walks over, and the helper cells holding `s`. -/
noncomputable def walkOver (d : SignType) (marked : Bool) (erase : Option Symbol := none) :
    MultiTapeTM (1 + 1) Symbol Unit :=
  ofTr () fun _ _ work =>
    if (work 1).isSome = marked then
      pairAction (erase.map fun _ => none)
        (erase.bind fun s => if work 1 = some s then some none else none) d (some ())
    else pairAction none none 0 none

variable {d : SignType} {marked : Bool} {erase : Option Symbol} {ip : Fin (input.length + 2)}
  {tape helper : ℤ → Option Symbol} {x y : ℤ} {out : List Symbol}

namespace WalkOver

open scoped Classical in
/-- On a cell it walks over, `walkOver` moves both heads by `d`. With `erase = some s` it blanks the
work cell, and the helper cell if it holds `s`. -/
lemma step_move (h : (helper x).isSome = marked) :
    (walkOver d marked erase).step ((Tapes.pair ip tape helper x out).cfg (some ())) =
      (Tapes.pair ip (erase.elim tape fun _ => Function.update tape x none)
        (erase.elim helper fun s =>
          if helper x = some s then Function.update helper x none else helper) (x + d) out).cfg
        (some ()) := by
  cases erase with
  | none => simp [walkOver, h]
  | some s => simp [walkOver, h]; split_ifs with hs <;> simp [hs]

/-- On a cell it does not walk over, `walkOver` halts and changes nothing. -/
lemma step_stop (h : (helper x).isSome ≠ marked) :
    (walkOver d marked erase).step ((Tapes.pair ip tape helper x out).cfg (some ())) =
      (Tapes.pair ip tape helper x out).cfg none := by
  simp [walkOver, h]

end WalkOver

open WalkOver

/-- **The run of `walkOver` without erasing.** If the `n` cells from cell `x` in direction `d` are
walked over and the next cell `y` is not, the machine started on cell `x` halts on cell `y` after
`n + 1` steps and leaves the tapes as they are. -/
theorem transformsWithinCells_walkOver (d : SignType) (marked : Bool) (n : ℕ) {cells : Finset ℤ}
    (hy : y = x + d * n) (hwalk : ∀ j < n, (helper (x + d * j)).isSome = marked)
    (hstop : (helper y).isSome ≠ marked) (hcells : ∀ j ≤ n, x + d * j ∈ cells) :
    (walkOver d marked).TransformsWithinCells (.pair ip tape helper x out)
      (.pair ip tape helper y out) (n + 1) fun _ => cells := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := by simpa using hy.symm
    exact .single (mem_stepRel_iff.mpr (step_stop hstop)) (by simpa using hcells 0 le_rfl)
      (by simpa using hcells 0 le_rfl)
  | succ n ih =>
    have hj (j : ℕ) : x + d * ((j + 1 : ℕ) : ℤ) = x + d + d * j := by
      push_cast
      grind
    exact .head (mem_stepRel_iff.mpr (step_move (by simpa using hwalk 0 (by lia))))
        (by simpa using hcells 0 (by lia))
      (ih (x := x + d) (by rw [hy, hj]) (fun j hj' => hj j ▸ hwalk (j + 1) (by lia))
        fun j hj' => hj j ▸ hcells (j + 1) (by lia))

end Turing.MultiTapeTM
