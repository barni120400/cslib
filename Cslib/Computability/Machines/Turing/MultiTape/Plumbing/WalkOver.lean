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
    if (work (Fin.natAdd 1 0)).isSome = marked then
      Action.withHelpers ⟨0, fun _ => (erase.map fun _ => none, d), none, some ()⟩ fun _ =>
        if work (Fin.natAdd 1 0) = erase then some none else none
    else Action.withHelpers ⟨0, fun _ => (none, 0), none, none⟩ fun _ => none

namespace WalkOver

variable {d : SignType} {marked : Bool} {erase : Option Symbol} {ip : Fin (input.length + 2)}
  {tape helper : ℤ → Option Symbol} {x : ℤ} {out : List Symbol}

open scoped Classical in
/-- Walking over a cell: the heads move by `d`. With `erase = some s` the work cell is blanked, and
the helper cell if it holds `s`. -/
lemma step_move (h : (helper x).isSome = marked) :
    (walkOver d marked erase).step
        (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper) =
      Cfg.withHelpers
        ⟨some (), ip, fun _ => erase.elim tape fun _ => Function.update tape x none,
          fun _ => x + d, out⟩
        fun _ => erase.elim helper fun s =>
          if helper x = some s then Function.update helper x none else helper := by
  rw [step_of_state rfl, walkOver, tr_ofTr, Cfg.workTapeSymbols_withHelpers]
  simp only [Fin.append_right, h, ↓reduceIte, Action.apply_withHelpers]
  congr 1
  · refine Cfg.ext rfl ?_ ?_ rfl ?_ <;> cases erase <;> simp [Action.apply]
  · funext i
    cases erase <;> split_ifs with hx <;> simp [hx]

/-- Halting on a cell that is not walked over: nothing changes. -/
lemma step_stop (h : (helper x).isSome ≠ marked) :
    (walkOver d marked erase).step
        (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper) =
      Cfg.withHelpers ⟨none, ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper := by
  rw [step_of_state rfl, walkOver, tr_ofTr, Cfg.workTapeSymbols_withHelpers]
  simp only [Fin.append_right, h, ↓reduceIte, Action.apply_withHelpers]
  congr 1
  refine Cfg.ext rfl ?_ ?_ ?_ ?_ <;> simp [Action.apply]

end WalkOver

open WalkOver

/-- **The run of `walkOver` to the right.** If the cells `x, …, y - 1` are walked over and cell `y`
is not, the machine started on cell `x` halts on cell `y` after `y - x + 1` steps. Without erasing,
it leaves the tapes as they are. -/
theorem runsWithin_walkOver_right (marked : Bool) (ip : Fin (input.length + 2))
    (tape helper : ℤ → Option Symbol) (out : List Symbol) {x y : ℤ} (hxy : x ≤ y) {S : Finset ℤ}
    (hwalk : ∀ z ∈ Finset.Ico x y, (helper z).isSome = marked)
    (hstop : (helper y).isSome ≠ marked) (hS : Finset.Icc x y ⊆ S) :
    (walkOver 1 marked).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper)
      (Cfg.withHelpers ⟨none, ip, fun _ => tape, fun _ => y, out⟩ fun _ => helper)
      ((y - x).toNat + 1) := by
  have hpos (q : Option Unit) {z : ℤ} (hz : z ∈ Finset.Icc x y) :=
    Cfg.workTapePos_withHelpers_mem (S := fun _ => S)
      (c := (⟨q, ip, fun _ => tape, fun _ => z, out⟩ : Cfg 1 Symbol Unit input))
      (fun _ => hS hz) fun _ => helper
  induction hn : (y - x).toNat generalizing x with
  | zero =>
    obtain rfl : x = y := by lia
    exact .single (step_iff.mpr (step_stop hstop)) (hpos _ (by simp)) (hpos _ (by simp))
  | succ n ih =>
    exact (ih (x := x + 1) (by lia) (fun z hz => hwalk z (by simp at hz ⊢; lia))
      (fun z hz => hS (by simp at hz ⊢; lia)) (fun q z hz => hpos q (by simp at hz ⊢; lia))
      (by lia)).head (step_iff.mpr (step_move (hwalk x (by simp; lia)))) (hpos _ (by simp; lia))

/-- **The run of `walkOver` to the left.** If the cells `y + 1, …, x` are walked over and cell `y`
is not, the machine started on cell `x` halts on cell `y` after `x - y + 1` steps. Without erasing,
it leaves the tapes as they are. -/
theorem runsWithin_walkOver_left (marked : Bool) (ip : Fin (input.length + 2))
    (tape helper : ℤ → Option Symbol) (out : List Symbol) {x y : ℤ} (hyx : y ≤ x) {S : Finset ℤ}
    (hwalk : ∀ z ∈ Finset.Ioc y x, (helper z).isSome = marked)
    (hstop : (helper y).isSome ≠ marked) (hS : Finset.Icc y x ⊆ S) :
    (walkOver (-1) marked).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper)
      (Cfg.withHelpers ⟨none, ip, fun _ => tape, fun _ => y, out⟩ fun _ => helper)
      ((x - y).toNat + 1) := by
  have hpos (q : Option Unit) {z : ℤ} (hz : z ∈ Finset.Icc y x) :=
    Cfg.workTapePos_withHelpers_mem (S := fun _ => S)
      (c := (⟨q, ip, fun _ => tape, fun _ => z, out⟩ : Cfg 1 Symbol Unit input))
      (fun _ => hS hz) fun _ => helper
  induction hn : (x - y).toNat generalizing x with
  | zero =>
    obtain rfl : x = y := by lia
    exact .single (step_iff.mpr (step_stop hstop)) (hpos _ (by simp)) (hpos _ (by simp))
  | succ n ih =>
    exact (ih (x := x + (-1 : SignType)) (by simp; lia)
      (fun z hz => hwalk z (by simp at hz ⊢; lia)) (fun z hz => hS (by simp at hz ⊢; lia))
      (fun q z hz => hpos q (by simp at hz ⊢; lia)) (by simp; lia)).head
      (step_iff.mpr (step_move (hwalk x (by simp; lia)))) (hpos _ (by simp; lia))

end Turing.MultiTapeTM
