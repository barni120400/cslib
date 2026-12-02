/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.HelperTapes

/-!
# A machine that marks the helper cells under the heads

`markHeads k s` is a one-step machine on work tapes with helper tapes (see
`Turing.Cfg.withHelpers`). It writes on the helper cell under each head and halts. It never changes
a work tape, never moves a head and never outputs.

With `s = some a` it marks: a blank helper cell gets the symbol `a`, and a cell that already holds
a symbol keeps it. With `s = none` it erases the helper cell.

## Main results

* `Turing.MultiTapeTM.markCell`: what the machine writes on a helper tape.
* `Turing.MultiTapeTM.markHeads`: the machine.
* `Turing.MultiTapeTM.runsWithin_markHeads`: its run, of one step.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The tape `helper` with cell `x` marked by `s`: with `s = some a` a blank cell gets `a` and any
other cell keeps its symbol, and with `s = none` the cell is erased. -/
def markCell (s : Option Symbol) (helper : ℤ → Option Symbol) (x : ℤ) : ℤ → Option Symbol :=
  Function.update helper x (s.map (helper x).getD)

/-- Marking a cell twice is marking it once. -/
@[simp]
lemma markCell_markCell (s : Option Symbol) (helper : ℤ → Option Symbol) (x : ℤ) :
    markCell s (markCell s helper x) x = markCell s helper x := by
  cases s <;> simp [markCell]

/-- The one-step machine that marks the helper cell under each head by `s`, as `markCell` does. -/
def markHeads (k : ℕ) (s : Option Symbol) : MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ work =>
    Action.withHelpers ⟨0, fun _ => (none, 0), none, none⟩ fun i =>
      some (s.map (work (Fin.natAdd k i)).getD)

/-- **The step of `markHeads`.** On a configuration with helper tapes, it marks the helper cell
under each head and halts. -/
theorem step_markHeads (s : Option Symbol) (c : Cfg k Symbol State input)
    (helpers : Fin k → ℤ → Option Symbol) :
    (markHeads k s).step ((c.withHelpers helpers).withState (some ())) =
      (c.withHelpers fun i => markCell s (helpers i) (c.workTapePos i)).withState none := by
  rw [show (c.withHelpers helpers).withState (some ()) = (c.withState (some ())).withHelpers helpers
    from rfl, step_of_state rfl, markHeads, tr_ofTr, Cfg.workTapeSymbols_withHelpers,
    Action.apply_withHelpers]
  refine Cfg.ext rfl ?_ ?_ ?_ ?_ <;> simp [Action.apply, Cfg.withState, markCell]

/-- **The run of `markHeads`.** Started on a configuration with helper tapes, it halts after one
step, having marked the helper cell under each head. -/
theorem runsWithin_markHeads (s : Option Symbol) (c : Cfg k Symbol State input)
    (helpers : Fin k → ℤ → Option Symbol) {S : Fin k → Finset ℤ}
    (hS : ∀ i, c.workTapePos i ∈ S i) :
    (markHeads k s).RunsWithin (Fin.append S S) ((c.withHelpers helpers).withState (some ()))
      ((c.withHelpers fun i => markCell s (helpers i) (c.workTapePos i)).withState none) 1 :=
  have hS' := Cfg.workTapePos_withHelpers_mem hS helpers
  .single (step_iff.mpr (step_markHeads s c helpers)) hS' hS'

end Turing.MultiTapeTM
