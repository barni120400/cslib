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
* `Turing.MultiTapeTM.runsWithin_walkOver`: its run over `n` cells.
* `Turing.MultiTapeTM.runsWithin_walkOver_none`: its run when it does not erase.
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
/-- Walking over a cell: the cell is erased as `erase` says and the heads move by `d`. -/
lemma step_move (h : (helper x).isSome = marked) :
    (walkOver d marked erase).step
        (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper) =
      Cfg.withHelpers
        ⟨some (), ip, fun _ => if erase.isSome then Function.update tape x none else tape,
          fun _ => x + d, out⟩
        fun _ => if helper x = erase then Function.update helper x none else helper := by
  rw [step_of_state rfl, walkOver, tr_ofTr, Cfg.workTapeSymbols_withHelpers]
  simp only [Fin.append_right, h, ↓reduceIte, Action.apply_withHelpers]
  congr 1
  · refine Cfg.ext rfl ?_ ?_ rfl ?_ <;> cases erase <;> simp [Action.apply]
  · funext i
    split_ifs <;> rfl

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

open scoped Classical in
/-- **The run of `walkOver`.** If the `n` cells from the head in direction `d` are walked over and
the next one is not, the machine halts after `n + 1` steps with the heads on that cell. It has
erased the `n` cells as `erase` says, and has changed nothing else. -/
theorem runsWithin_walkOver (d : SignType) (marked : Bool) (erase : Option Symbol)
    (ip : Fin (input.length + 2)) (tape helper : ℤ → Option Symbol) (x : ℤ) (out : List Symbol)
    (n : ℕ) {S : Finset ℤ} (hwalk : ∀ j < n, (helper (x + d * j)).isSome = marked)
    (hstop : (helper (x + d * n)).isSome ≠ marked) (hS : ∀ j ≤ n, x + d * j ∈ S) :
    (walkOver d marked erase).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper)
      (Cfg.withHelpers
        ⟨none, ip, fun _ z => if erase.isSome ∧ ∃ j < n, z = x + d * j then none else tape z,
          fun _ => x + d * n, out⟩
        fun _ z => if helper z = erase ∧ ∃ j < n, z = x + d * j then none else helper z)
      (n + 1) := by
  have hmem (q : Option Unit) (tape helper : ℤ → Option Symbol) {y : ℤ} (hy : y ∈ S) :=
    Cfg.workTapePos_withHelpers_mem (S := fun _ => S)
      (c := (⟨q, ip, fun _ => tape, fun _ => y, out⟩ : Cfg 1 Symbol Unit input)) (fun _ => hy)
      fun _ => helper
  induction n generalizing tape helper x with
  | zero =>
    have hx : x ∈ S := by simpa using hS 0 le_rfl
    simpa using MultiTapeNTM.RunsWithin.single
      (step_iff.mpr (step_stop (erase := erase) (ip := ip) (tape := tape) (out := out)
        (by simpa using hstop))) (hmem _ tape helper hx) (hmem _ tape helper hx)
  | succ n ih =>
    have h0 : (helper x).isSome = marked := by simpa using hwalk 0 n.succ_pos
    have hx : x ∈ S := by simpa using hS 0 (Nat.zero_le _)
    -- the walk has a direction, since the first cell is walked over and the last one is not
    have hd : (d : ℤ) = 1 ∨ (d : ℤ) = -1 := by
      rcases d with _ | _ | _
      · exact absurd h0 (by simpa using hstop)
      · exact .inr (by simp)
      · exact .inl (by simp)
    have hne (j : ℕ) : x + d + d * j ≠ x := by
      rcases hd with hd | hd <;> rw [hd] <;> omega
    have hsucc (j : ℕ) : x + d * ((j + 1 : ℕ) : ℤ) = x + d + d * j := by
      push_cast
      grind
    -- the rest of the walk, from the next cell
    have hrest := ih (if erase.isSome then Function.update tape x none else tape)
      (if helper x = erase then Function.update helper x none else helper) (x + d)
      (fun j hj => by
        have := hwalk (j + 1) (by omega)
        rw [hsucc] at this
        split_ifs <;> simpa [Function.update_of_ne (hne j)] using this)
      (by
        rw [hsucc] at hstop
        split_ifs <;> simpa [Function.update_of_ne (hne n)] using hstop)
      (fun j hj => hsucc j ▸ hS (j + 1) (by omega))
    have hrun := (MultiTapeNTM.RunsWithin.single (step_iff.mpr (step_move (erase := erase)
      (ip := ip) (tape := tape) (out := out) h0)) (hmem _ tape helper hx)
      (hmem _ _ _ (by simpa using hS 1 (by omega)))).trans hrest
    -- the cells of the walk are the first cell and the cells of the rest of the walk
    have hcells (z : ℤ) : (∃ j < n + 1, z = x + d * j) ↔ z = x ∨ ∃ j < n, z = x + d + d * j := by
      rw [Nat.exists_lt_succ_left]
      simp only [hsucc, Nat.cast_zero, mul_zero, add_zero]
    have hx' : ¬∃ j < n, x = x + d + d * j := fun ⟨j, _, hj⟩ => hne j hj.symm
    have htape : (fun z => if erase.isSome ∧ ∃ j < n + 1, z = x + d * j then none else tape z) =
        fun z => if erase.isSome ∧ ∃ j < n, z = x + d + d * j then none
          else (if erase.isSome then Function.update tape x none else tape) z := by
      funext z
      simp only [hcells]
      by_cases hE : erase.isSome <;> by_cases hz : z = x
      · subst hz
        simp [hE, hx']
      · simp [hE, hz]
      · simp [hE]
      · simp [hE]
    have hhelper : (fun z => if helper z = erase ∧ ∃ j < n + 1, z = x + d * j then none
        else helper z) = fun z =>
          if (if helper x = erase then Function.update helper x none else helper) z = erase ∧
            ∃ j < n, z = x + d + d * j then none
          else (if helper x = erase then Function.update helper x none else helper) z := by
      funext z
      simp only [hcells]
      by_cases hH : helper x = erase <;> by_cases hz : z = x
      · subst hz
        simp [hH, hx']
      · simp [hH, hz]
      · subst hz
        simp [hH, hx']
      · simp [hH, hz]
    rw [htape, hhelper, hsucc n]
    exact hrun.mono (fun _ => subset_rfl) (by omega)

/-- **The run of `walkOver` without erasing.** As `runsWithin_walkOver`, and the tapes are left as
they are. -/
theorem runsWithin_walkOver_none (d : SignType) (marked : Bool) (ip : Fin (input.length + 2))
    (tape helper : ℤ → Option Symbol) (x : ℤ) (out : List Symbol) (n : ℕ) {S : Finset ℤ}
    (hwalk : ∀ j < n, (helper (x + d * j)).isSome = marked)
    (hstop : (helper (x + d * n)).isSome ≠ marked) (hS : ∀ j ≤ n, x + d * j ∈ S) :
    (walkOver d marked).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper)
      (Cfg.withHelpers ⟨none, ip, fun _ => tape, fun _ => x + d * n, out⟩ fun _ => helper)
      (n + 1) := by
  have h := runsWithin_walkOver d marked none ip tape helper x out n hwalk hstop hS
  have hhelper : (fun z => if helper z = none ∧ ∃ j < n, z = x + d * j then none else helper z) =
      helper := funext fun z => by
    rw [ite_eq_right_iff]
    exact fun hz => hz.1.symm
  rw [hhelper] at h
  simpa using h

end Turing.MultiTapeTM
