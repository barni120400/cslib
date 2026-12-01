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

`markAndMove k s d` is a one-step machine on work tapes with helper tapes (see
`Turing.Cfg.withHelpers`). It writes on the helper cell under each head, moves every work tape
together with its helper tape by `d`, and halts. It never changes a work tape, never moves the
input head and never outputs.

With `s = some a` it marks: a blank helper cell gets the symbol `a`, and a cell that already holds
a symbol keeps it. With `s = none` it erases the helper cell.

## Main results

* `Turing.MultiTapeTM.markAndMove`: the machine.
* `Turing.MultiTapeTM.runsWithin_markAndMove`: its run, of one step.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The one-step machine that writes on the helper cell under each head and moves every work tape
together with its helper tape by `d`. With `s = some a` a blank helper cell gets `a` and any other
cell keeps its symbol, and with `s = none` the helper cell is erased. -/
def markAndMove (k : ℕ) (s : Option Symbol) (d : SignType) : MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ work =>
    Action.withHelpers ⟨0, fun _ => (none, d), none, none⟩ fun i =>
      some (s.map (work (Fin.natAdd k i)).getD)

/-- **The run of `markAndMove`.** Started on a configuration with helper tapes, it halts after one
step, having written on the helper cell under each head and moved every head by `d`. -/
theorem runsWithin_markAndMove (s : Option Symbol) (d : SignType) (c : Cfg k Symbol State input)
    (helpers : Fin k → ℤ → Option Symbol) {S : Fin k → Finset ℤ}
    (hS : ∀ i, c.workTapePos i ∈ S i) (hS' : ∀ i, c.workTapePos i + d ∈ S i) :
    (markAndMove k s d).RunsWithin (Fin.append S S) ((c.withHelpers helpers).withState (some ()))
      (Cfg.withHelpers ⟨none, c.inputPos, c.workTapes, fun i => c.workTapePos i + d, c.output⟩
        fun i => Function.update (helpers i) (c.workTapePos i)
          (s.map (helpers i (c.workTapePos i)).getD)) 1 := by
  refine .single (step_iff.mpr ?_) (Cfg.workTapePos_withHelpers_mem hS helpers)
    (Cfg.workTapePos_withHelpers_mem (c := ⟨none, _, _, _, _⟩) hS' _)
  rw [show (c.withHelpers helpers).withState (some ()) = (c.withState (some ())).withHelpers helpers
    from rfl, step_of_state rfl, markAndMove, tr_ofTr, Cfg.workTapeSymbols_withHelpers,
    Action.apply_withHelpers]
  refine Cfg.ext rfl ?_ ?_ ?_ ?_ <;> simp [Action.apply, Cfg.withState]

end Turing.MultiTapeTM
