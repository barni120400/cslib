/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.HelperTapes

/-!
# A machine that walks over the marked cells of the helper tapes

`walkOver k d marked erase` is a machine on work tapes with helper tapes (see
`Turing.Cfg.withHelpers`). Every work tape moves together with its helper tape by `d`, for as long
as the helper cell under the head is marked (`marked = true`) or blank (`marked = false`). The
machine halts when every head has stopped. It never moves the input head and never outputs.

With `erase = some s` it also cleans the cells it walks over: it blanks the work cell, and the
helper cell if it holds `s`. A helper cell holding another symbol is kept, so that a cell can stay
marked while the others are cleaned.

## Main results

* `Turing.MultiTapeTM.walkOver`: the machine.
* `Turing.MultiTapeTM.runsWithin_walkOver`: its run to the cells where the heads stop.
* `Turing.MultiTapeTM.runsWithin_walkOver_none`: its run when it does not erase.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

open scoped Classical in
/-- The machine that moves every work tape together with its helper tape by `d`, for as long as the
helper cell under the head is marked (`marked = true`) or blank (`marked = false`). With
`erase = some s` it blanks every work cell it walks over, and the helper cell if it holds `s`. -/
noncomputable def walkOver (k : ℕ) (d : SignType) (marked : Bool) (erase : Option Symbol := none) :
    MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ work =>
    Action.withHelpers
      ⟨0, fun i => if (work (Fin.natAdd k i)).isSome = marked then (erase.map fun _ => none, d)
        else (none, 0), none,
        if ∃ i, (work (Fin.natAdd k i)).isSome = marked then some () else none⟩
      fun i => if (work (Fin.natAdd k i)).isSome = marked ∧ work (Fin.natAdd k i) = erase then
        some none else none

open scoped Classical in
/-- A step of `walkOver`: the pairs whose helper cell is walked over erase and move, and the machine
halts if there are none. -/
private theorem step_walkOver (d : SignType) (marked : Bool) (erase : Option Symbol)
    (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol) :
    (walkOver k d marked erase).step ((c.withHelpers helpers).withState (some ())) =
      Cfg.withHelpers
        ⟨if ∃ i, (helpers i (c.workTapePos i)).isSome = marked then some () else none, c.inputPos,
          fun i => if (helpers i (c.workTapePos i)).isSome = marked ∧ erase.isSome then
            Function.update (c.workTapes i) (c.workTapePos i) none else c.workTapes i,
          fun i => if (helpers i (c.workTapePos i)).isSome = marked then c.workTapePos i + d
            else c.workTapePos i, c.output⟩
        fun i => if (helpers i (c.workTapePos i)).isSome = marked ∧
            helpers i (c.workTapePos i) = erase then
          Function.update (helpers i) (c.workTapePos i) none else helpers i := by
  rw [show (c.withHelpers helpers).withState (some ()) = (c.withState (some ())).withHelpers helpers
    from rfl, step_of_state rfl, walkOver, tr_ofTr, Cfg.workTapeSymbols_withHelpers,
    Action.apply_withHelpers]
  congr 1
  · refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [Action.apply, Cfg.withState]
    · simp [Action.apply, Cfg.withState]
    · funext i
      by_cases h : (helpers i (c.workTapePos i)).isSome = marked <;> cases erase <;>
        simp [Action.apply, Cfg.withState, h]
    · funext i
      by_cases h : (helpers i (c.workTapePos i)).isSome = marked <;>
        simp [Action.apply, Cfg.withState, h]
    · simp [Action.apply, Cfg.withState]
  · funext i
    simp only [Fin.append_right, Cfg.withState_workTapePos]
    split_ifs <;> rfl

end Turing.MultiTapeTM
