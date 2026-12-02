/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Finset.Range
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
* `Turing.MultiTapeTM.runsWithin_walkOver_right`: its run to the right, from cell `x` to cell `y`.
* `Turing.MultiTapeTM.runsWithin_walkOver_left`: its run to the left, from cell `x` to cell `y`.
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

/-- The cells that a walk of `n` steps from cell `x` in direction `d` goes over. -/
private def cells (x : ℤ) (d : SignType) (n : ℕ) : Finset ℤ :=
  (Finset.range n).image fun j : ℕ => x + d * j

private lemma mem_cells {n : ℕ} {z : ℤ} : z ∈ cells x d n ↔ ∃ j < n, x + d * j = z := by
  simp [cells]

/-- One more step goes over one more cell. -/
private lemma cells_succ (x : ℤ) (d : SignType) (n : ℕ) :
    cells x d (n + 1) = insert (x + d * n) (cells x d n) := by
  simp [cells, Finset.range_add_one]

/-- A walk to the right from `x` to `y` goes over the cells `x, …, y - 1`. -/
private lemma cells_one {x y : ℤ} (h : x ≤ y) : cells x 1 (y - x).toNat = Finset.Ico x y := by
  ext z
  simp only [mem_cells, Finset.mem_Ico, SignType.coe_one, one_mul]
  exact ⟨by rintro ⟨j, hj, rfl⟩; lia, fun h => ⟨(z - x).toNat, by lia, by lia⟩⟩

/-- A walk to the left from `x` to `y` goes over the cells `y + 1, …, x`. -/
private lemma cells_neg_one {x y : ℤ} (h : y ≤ x) :
    cells x (-1) (x - y).toNat = Finset.Ioc y x := by
  ext z
  simp only [mem_cells, Finset.mem_Ioc, SignType.coe_neg_one, neg_mul, one_mul]
  exact ⟨by rintro ⟨j, hj, rfl⟩; lia, fun h => ⟨(x - z).toNat, by lia, by lia⟩⟩

open scoped Classical in
/-- Walking over a cell: the cell is erased as `erase` says and the heads move by `d`. -/
lemma step_move (h : (helper x).isSome = marked) :
    (walkOver d marked erase).step
        (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper) =
      Cfg.withHelpers
        ⟨some (), ip, fun _ => Function.update tape x (if erase.isSome then none else tape x),
          fun _ => x + d, out⟩
        fun _ => Function.update helper x (if helper x = erase then none else helper x) := by
  rw [step_of_state rfl, walkOver, tr_ofTr, Cfg.workTapeSymbols_withHelpers]
  simp only [Fin.append_right, h, ↓reduceIte, Action.apply_withHelpers]
  congr 1
  · refine Cfg.ext rfl ?_ ?_ rfl ?_ <;> cases erase <;> simp [Action.apply]
  · funext i
    split_ifs <;> simp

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
/-- The run of `walkOver` over `n` cells: if the `n` cells from the head in direction `d` are
walked over and the next one is not, the machine halts after `n + 1` steps with the heads on that
cell. It has erased the `n` cells as `erase` says, and has changed nothing else. -/
private theorem runsWithin_cells (d : SignType) (marked : Bool) (erase : Option Symbol)
    (ip : Fin (input.length + 2)) (tape helper : ℤ → Option Symbol) (x : ℤ) (out : List Symbol)
    (n : ℕ) {S : Finset ℤ} (hwalk : ∀ z ∈ cells x d n, (helper z).isSome = marked)
    (hstop : (helper (x + d * n)).isSome ≠ marked) (hS : cells x d (n + 1) ⊆ S) :
    (walkOver d marked erase).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper)
      (Cfg.withHelpers
        ⟨none, ip, fun _ => erase.elim tape fun _ => (cells x d n).piecewise (fun _ => none) tape,
          fun _ => x + d * n, out⟩
        fun _ => erase.elim helper fun s =>
          (cells x d n).piecewise (fun z => if helper z = some s then none else helper z) helper)
      (n + 1) := by
  -- the configuration after `j` cells, in state `q`
  let C (q : Option Unit) (j : ℕ) : Cfg (1 + 1) Symbol Unit input :=
    Cfg.withHelpers
      ⟨q, ip, fun _ => (cells x d j).piecewise (fun z => if erase.isSome then none else tape z)
        tape, fun _ => x + d * j, out⟩
      fun _ => (cells x d j).piecewise (fun z => if helper z = erase then none else helper z) helper
  have hC (q : Option Unit) (j : ℕ) (hj : j ≤ n) (l : Fin (1 + 1)) :
      (C q j).workTapePos l ∈ Fin.append (fun _ => S) (fun _ => S) l :=
    Cfg.workTapePos_withHelpers_mem (S := fun _ => S)
      (fun _ => hS (mem_cells.mpr ⟨j, by lia, rfl⟩)) _ l
  -- a cell of the walk is not walked over twice
  have hnew (j : ℕ) (hj : j ≤ n) : x + d * j ∉ cells x d j := fun h => by
    obtain ⟨i, hi, h⟩ := mem_cells.mp h
    have hd : (d : ℤ) = 0 := by
      by_contra hd
      exact hi.ne (by exact_mod_cast mul_left_cancel₀ hd (add_left_cancel h))
    exact hstop (by simpa [hd] using hwalk x (mem_cells.mpr ⟨0, by lia, by simp⟩))
  have hstep (j : ℕ) (hj : j < n) : (walkOver d marked erase).Step (C (some ()) j)
      (C (some ()) (j + 1)) := by
    have hy := hnew j hj.le
    have hsucc : x + d * ((j + 1 : ℕ) : ℤ) = x + d * j + d := by
      push_cast
      grind
    refine step_iff.mpr ?_
    simp only [C]
    rw [step_move (by
      rw [Finset.piecewise_eq_of_notMem _ _ _ hy]
      exact hwalk _ (mem_cells.mpr ⟨j, hj, rfl⟩)), cells_succ, Finset.piecewise_insert,
      Finset.piecewise_insert, hsucc, Finset.piecewise_eq_of_notMem _ _ _ hy,
      Finset.piecewise_eq_of_notMem _ _ _ hy]
  have h0 : C (some ()) 0 =
      Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper := by
    have hempty (f g : ℤ → Option Symbol) : (cells x d 0).piecewise f g = g :=
      funext fun z => Finset.piecewise_eq_of_notMem _ _ _ (by simp [cells])
    simp only [C, hempty, Nat.cast_zero, mul_zero, add_zero]
  have hrun := (MultiTapeNTM.RunsWithin.of_forall_step (C (some ())) hstep
    fun j hj => hC _ j hj).tail (step_iff.mpr (step_stop (by
      rw [Finset.piecewise_eq_of_notMem _ _ _ (hnew n le_rfl)]
      exact hstop))) (hC none n le_rfl)
  rw [h0] at hrun
  cases erase with
  | none =>
    have hhelper : (fun z => if helper z = none then none else helper z) = helper :=
      funext fun z => ite_eq_right_iff.mpr fun hz => hz.symm
    simpa [C, hhelper, Finset.piecewise_same] using hrun
  | some s => simpa [C] using hrun

open scoped Classical in
/-- **The run of `walkOver` to the right.** If the cells `x, …, y - 1` are walked over and cell `y`
is not, the machine started on cell `x` halts on cell `y` after `y - x + 1` steps. With
`erase = some s` it has blanked the work cells `x, …, y - 1` and the helper cells among them that
hold `s`, and it has changed nothing else. -/
theorem runsWithin_walkOver_right (marked : Bool) (erase : Option Symbol)
    (ip : Fin (input.length + 2)) (tape helper : ℤ → Option Symbol) (out : List Symbol) {x y : ℤ}
    (hxy : x ≤ y) {S : Finset ℤ} (hwalk : ∀ z ∈ Finset.Ico x y, (helper z).isSome = marked)
    (hstop : (helper y).isSome ≠ marked) (hS : Finset.Icc x y ⊆ S) :
    (walkOver 1 marked erase).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper)
      (Cfg.withHelpers
        ⟨none, ip,
          fun _ => erase.elim tape fun _ => (Finset.Ico x y).piecewise (fun _ => none) tape,
          fun _ => y, out⟩
        fun _ => erase.elim helper fun s =>
          (Finset.Ico x y).piecewise (fun z => if helper z = some s then none else helper z) helper)
      ((y - x).toNat + 1) := by
  have hy : x + ((1 : SignType) : ℤ) * ((y - x).toNat : ℤ) = y := by
    simp
    lia
  have h := runsWithin_cells 1 marked erase ip tape helper x out (y - x).toNat (S := S)
    (cells_one hxy ▸ hwalk) (by rwa [hy]) fun z hz => hS (by
      obtain ⟨j, hj, rfl⟩ := mem_cells.mp hz
      simp
      lia)
  rwa [hy, cells_one hxy] at h

open scoped Classical in
/-- **The run of `walkOver` to the left.** If the cells `y + 1, …, x` are walked over and cell `y`
is not, the machine started on cell `x` halts on cell `y` after `x - y + 1` steps. With
`erase = some s` it has blanked the work cells `y + 1, …, x` and the helper cells among them that
hold `s`, and it has changed nothing else. -/
theorem runsWithin_walkOver_left (marked : Bool) (erase : Option Symbol)
    (ip : Fin (input.length + 2)) (tape helper : ℤ → Option Symbol) (out : List Symbol) {x y : ℤ}
    (hyx : y ≤ x) {S : Finset ℤ} (hwalk : ∀ z ∈ Finset.Ioc y x, (helper z).isSome = marked)
    (hstop : (helper y).isSome ≠ marked) (hS : Finset.Icc y x ⊆ S) :
    (walkOver (-1) marked erase).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper)
      (Cfg.withHelpers
        ⟨none, ip,
          fun _ => erase.elim tape fun _ => (Finset.Ioc y x).piecewise (fun _ => none) tape,
          fun _ => y, out⟩
        fun _ => erase.elim helper fun s =>
          (Finset.Ioc y x).piecewise (fun z => if helper z = some s then none else helper z) helper)
      ((x - y).toNat + 1) := by
  have hy : x + ((-1 : SignType) : ℤ) * ((x - y).toNat : ℤ) = y := by
    simp
    lia
  have h := runsWithin_cells (-1) marked erase ip tape helper x out (x - y).toNat (S := S)
    (cells_neg_one hyx ▸ hwalk) (by rwa [hy]) fun z hz => hS (by
      obtain ⟨j, hj, rfl⟩ := mem_cells.mp hz
      simp
      lia)
  rwa [hy, cells_neg_one hyx] at h

end Turing.MultiTapeTM
