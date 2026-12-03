/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.HelperTapes

/-!
# A machine that walks over the marked cells of a helper tape

`walkOver d marked erase` is a machine on one work tape with its helper tape (see
`Turing.Cfg.withHelpers`). The two heads move together by `d`, for as long as the helper cell under
the head is marked (`marked = true`) or blank (`marked = false`), and the machine halts on the first
cell that is not. It never moves the input head and never outputs.

With `erase = some s` it also cleans the cells it walks over: it blanks the work cell, and the
helper cell if it holds `s`. A helper cell holding another symbol is kept, so that a cell can stay
marked while the others are cleaned.

## Main results

* `Turing.MultiTapeTM.walkOver`: the machine.
* `Turing.MultiTapeTM.WalkOver.step_move` and `Turing.MultiTapeTM.WalkOver.step_stop`: its step
  on a cell it walks over, and on the cell it halts on.
* `Turing.MultiTapeTM.runsWithin_walkOver_right` and `Turing.MultiTapeTM.runsWithin_walkOver_left`:
  its run from cell `x` to cell `y` when it does not erase.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol}

open scoped Classical in
/-- The machine on a work tape with its helper tape that moves both heads by `d`, for as long as
the helper cell under the head is marked (`marked = true`) or blank (`marked = false`). With
`erase = some s` it blanks every work cell it walks over, and the helper cell if it holds `s`. -/
noncomputable def walkOver (d : SignType) (marked : Bool) (erase : Option Symbol := none) :
    MultiTapeTM (1 + 1) Symbol Unit :=
  ofTr () fun _ _ work =>
    if (work 1).isSome = marked then
      pairAction (erase.map fun _ => none)
        (erase.bind fun s => if work 1 = some s then some none else none) d (some ())
    else pairAction none none 0 none

variable {d : SignType} {marked : Bool} {erase : Option Symbol} {ip : Fin (input.length + 2)}
  {tape helper : ℤ → Option Symbol} {x y a b : ℤ} {out : List Symbol}

namespace WalkOver

open scoped Classical in
/-- Walking over a cell: the heads move by `d`. With `erase = some s` the work cell is blanked, and
the helper cell if it holds `s`. -/
lemma step_move (h : (helper x).isSome = marked) :
    (walkOver d marked erase).step (pairCfg (some ()) ip tape helper x out) =
      pairCfg (some ()) ip (erase.elim tape fun _ => Function.update tape x none)
        (erase.elim helper fun s =>
          if helper x = some s then Function.update helper x none else helper) (x + d) out := by
  cases erase with
  | none => simp [walkOver, h]
  | some s => simp [walkOver, h]; split_ifs with hs <;> simp [hs]

/-- Halting on a cell that is not walked over: nothing changes. -/
lemma step_stop (h : (helper x).isSome ≠ marked) :
    (walkOver d marked erase).step (pairCfg (some ()) ip tape helper x out) =
      pairCfg none ip tape helper x out := by
  simp [walkOver, h]

end WalkOver

open WalkOver

/-- **The run of `walkOver` to the right.** If the cells `x, …, y - 1` are walked over and cell `y`
is not, the machine started on cell `x` halts on cell `y` after `y - x + 1` steps. Without erasing,
it leaves the tapes as they are. Its heads stay within `a, …, b`. -/
theorem runsWithin_walkOver_right (marked : Bool) (hxy : x ≤ y)
    (hwalk : ∀ z, x ≤ z → z < y → (helper z).isSome = marked)
    (hstop : (helper y).isSome ≠ marked) (ha : a ≤ x) (hb : y ≤ b) :
    (walkOver 1 marked).RunsWithin (fun _ => Finset.Icc a b)
      (pairCfg (some ()) ip tape helper x out) (pairCfg none ip tape helper y out)
      ((y - x).toNat + 1) := by
  induction hn : (y - x).toNat generalizing x with
  | zero =>
    obtain rfl : x = y := by lia
    exact .single (step_iff.mpr (step_stop hstop)) (by simp; lia) (by simp; lia)
  | succ n ih =>
    exact (ih (x := x + 1) (by lia) (fun z _ h => hwalk z (by lia) h) (by lia) (by lia)).head
      (step_iff.mpr (step_move (hwalk x le_rfl (by lia)))) (by simp; lia)

/-- **The run of `walkOver` to the left.** If the cells `y + 1, …, x` are walked over and cell `y`
is not, the machine started on cell `x` halts on cell `y` after `x - y + 1` steps. Without erasing,
it leaves the tapes as they are. Its heads stay within `a, …, b`. -/
theorem runsWithin_walkOver_left (marked : Bool) (hyx : y ≤ x)
    (hwalk : ∀ z, y < z → z ≤ x → (helper z).isSome = marked)
    (hstop : (helper y).isSome ≠ marked) (ha : a ≤ y) (hb : x ≤ b) :
    (walkOver (-1) marked).RunsWithin (fun _ => Finset.Icc a b)
      (pairCfg (some ()) ip tape helper x out) (pairCfg none ip tape helper y out)
      ((x - y).toNat + 1) := by
  induction hn : (x - y).toNat generalizing x with
  | zero =>
    obtain rfl : x = y := by lia
    exact .single (step_iff.mpr (step_stop hstop)) (by simp; lia) (by simp; lia)
  | succ n ih =>
    exact (ih (x := x + (-1 : SignType)) (by simp; lia) (fun z h _ => hwalk z h (by simp at *; lia))
      (by simp; lia) (by simp; lia)).head
      (step_iff.mpr (step_move (hwalk x (by lia) le_rfl))) (by simp; lia)

end Turing.MultiTapeTM
