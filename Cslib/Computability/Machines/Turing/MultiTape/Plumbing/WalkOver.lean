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

/-- If no helper cell under a head is walked over, `walkOver` halts in one step and leaves the
configuration as it is. -/
private theorem runsWithin_walkOver_stopped (d : SignType) (marked : Bool) (erase : Option Symbol)
    (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol) {S : Fin k → Finset ℤ}
    (hstop : ∀ i, ¬(helpers i (c.workTapePos i)).isSome = marked)
    (hS : ∀ i, c.workTapePos i ∈ S i) :
    (walkOver k d marked erase).RunsWithin (Fin.append S S)
      ((c.withHelpers helpers).withState (some ()))
      (Cfg.withHelpers ⟨none, c.inputPos, c.workTapes, c.workTapePos, c.output⟩ helpers) 1 := by
  have hmem := Cfg.workTapePos_withHelpers_mem hS helpers
  refine .single (step_iff.mpr ?_) hmem hmem
  rw [step_walkOver]
  simp [hstop]

open scoped Classical in
/-- **The run of `walkOver`.** Let `heads' i` be the cell where pair `i` stops: it lies in direction
`d` from the head, at most `N` cells away, the cells before it are walked over and it is not. Then
the machine halts within `N + 1` steps with the heads on `heads'`. The tapes `tapes'` and `helpers'`
it leaves are the tapes it started on, with the cells it walked over erased as `erase` says. -/
theorem runsWithin_walkOver (d : SignType) (marked : Bool) (erase : Option Symbol)
    (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol)
    {heads' : Fin k → ℤ} {tapes' helpers' : Fin k → ℤ → Option Symbol} {N : ℕ}
    {S : Fin k → Finset ℤ}
    (hdist : ∀ i, ∃ n : ℕ, n ≤ N ∧ heads' i = c.workTapePos i + d * n)
    (hcells : ∀ i, ∀ z ∈ Finset.uIcc (c.workTapePos i) (heads' i),
      ((helpers i z).isSome = marked ↔ z ≠ heads' i))
    (htapes : ∀ i z, tapes' i z =
      if z ∈ Finset.uIcc (c.workTapePos i) (heads' i) ∧ z ≠ heads' i ∧ erase.isSome then none
      else c.workTapes i z)
    (hhelpers : ∀ i z, helpers' i z =
      if z ∈ Finset.uIcc (c.workTapePos i) (heads' i) ∧ z ≠ heads' i ∧ helpers i z = erase then none
      else helpers i z)
    (hS : ∀ i, Finset.uIcc (c.workTapePos i) (heads' i) ⊆ S i) :
    (walkOver k d marked erase).RunsWithin (Fin.append S S)
      ((c.withHelpers helpers).withState (some ()))
      (Cfg.withHelpers ⟨none, c.inputPos, tapes', heads', c.output⟩ helpers') (N + 1) := by
  -- if every head is on its last cell, the machine halts and nothing is erased
  have hstopped (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol)
      (hcells : ∀ i, ∀ z ∈ Finset.uIcc (c.workTapePos i) (heads' i),
        ((helpers i z).isSome = marked ↔ z ≠ heads' i))
      (htapes : ∀ i z, tapes' i z =
        if z ∈ Finset.uIcc (c.workTapePos i) (heads' i) ∧ z ≠ heads' i ∧ erase.isSome then none
        else c.workTapes i z)
      (hhelpers : ∀ i z, helpers' i z =
        if z ∈ Finset.uIcc (c.workTapePos i) (heads' i) ∧ z ≠ heads' i ∧ helpers i z = erase then
          none
        else helpers i z)
      (hS : ∀ i, Finset.uIcc (c.workTapePos i) (heads' i) ⊆ S i)
      (h : ∀ i, heads' i = c.workTapePos i) :
      (walkOver k d marked erase).RunsWithin (Fin.append S S)
        ((c.withHelpers helpers).withState (some ()))
        (Cfg.withHelpers ⟨none, c.inputPos, tapes', heads', c.output⟩ helpers') 1 := by
    obtain rfl : heads' = c.workTapePos := funext h
    obtain rfl : tapes' = c.workTapes := funext₂ fun i z => by
      rw [htapes, ite_eq_right_iff]
      exact fun hz => absurd (by simpa using hz.1) hz.2.1
    obtain rfl : helpers' = helpers := funext₂ fun i z => by
      rw [hhelpers, ite_eq_right_iff]
      exact fun hz => absurd (by simpa using hz.1) hz.2.1
    exact runsWithin_walkOver_stopped d marked erase c _
      (fun i hi => (hcells i _ Finset.left_mem_uIcc).mp hi rfl) fun i => hS i Finset.left_mem_uIcc
  induction N generalizing c helpers with
  | zero =>
    refine hstopped c helpers hcells htapes hhelpers hS fun i => ?_
    obtain ⟨n, hn, h⟩ := hdist i
    simpa [Nat.le_zero.mp hn] using h
  | succ N ih =>
    by_cases hex : ∃ i, c.workTapePos i ≠ heads' i
    swap
    · exact (hstopped c helpers hcells htapes hhelpers hS fun i =>
        (not_not.mp fun hi => hex ⟨i, hi⟩).symm).mono (fun _ => subset_rfl) (by lia)
    have hgo (i : Fin k) : (helpers i (c.workTapePos i)).isSome = marked ↔
        c.workTapePos i ≠ heads' i := hcells i _ Finset.left_mem_uIcc
    -- a pair that moves has at most `N` further cells to walk, in direction `d`
    have hmove (i : Fin k) (hi : c.workTapePos i ≠ heads' i) : ((d : ℤ) = 1 ∨ (d : ℤ) = -1) ∧
        ∃ m : ℕ, m ≤ N ∧ heads' i = c.workTapePos i + d + d * m := by
      obtain ⟨n, hn, h⟩ := hdist i
      obtain _ | m := n
      · exact absurd (by simpa using h.symm) hi
      · refine ⟨?_, m, by lia, by rw [h]; push_cast; grind⟩
        rcases d with _ | _ | _
        · exact absurd (by simpa using h.symm) hi
        · exact .inr (by simp)
        · exact .inl (by simp)
    -- the cells it still has to walk are those of the walk, without the cell it leaves
    have hcell (i : Fin k) (hi : c.workTapePos i ≠ heads' i) (z : ℤ) :
        z ∈ Finset.uIcc (c.workTapePos i + d) (heads' i) ↔
          z ∈ Finset.uIcc (c.workTapePos i) (heads' i) ∧ z ≠ c.workTapePos i := by
      obtain ⟨hd, m, -, h⟩ := hmove i hi
      simp only [Finset.mem_uIcc]
      rcases hd with hd | hd <;> rw [hd] at h ⊢ <;> omega
    -- the configuration after one step
    let c₁ : Cfg k Symbol State input :=
      ⟨c.state, c.inputPos,
        fun i => if c.workTapePos i ≠ heads' i ∧ erase.isSome then
          Function.update (c.workTapes i) (c.workTapePos i) none else c.workTapes i,
        fun i => if c.workTapePos i ≠ heads' i then c.workTapePos i + d else c.workTapePos i,
        c.output⟩
    let helpers₁ : Fin k → ℤ → Option Symbol := fun i =>
      if c.workTapePos i ≠ heads' i ∧ helpers i (c.workTapePos i) = erase then
        Function.update (helpers i) (c.workTapePos i) none else helpers i
    have hstep : (walkOver k d marked erase).step ((c.withHelpers helpers).withState (some ())) =
        (c₁.withHelpers helpers₁).withState (some ()) := by
      rw [step_walkOver]
      simp only [hgo, hex, ↓reduceIte]
      rfl
    have hrest := ih c₁ helpers₁ ?_ ?_ ?_ ?_ ?_
    · exact ((MultiTapeNTM.RunsWithin.single (step_iff.mpr hstep)
        (Cfg.workTapePos_withHelpers_mem (fun i => hS i Finset.left_mem_uIcc) helpers)
        (Cfg.workTapePos_withHelpers_mem (c := c₁) (fun i => by
          by_cases hi : c.workTapePos i = heads' i
          · simpa [c₁, hi] using hS i Finset.right_mem_uIcc
          · exact hS i (((hcell i hi _).mp (by simp [c₁, hi])).1)) helpers₁)).trans hrest).mono
        (fun _ => subset_rfl) (by lia)
    · intro i
      by_cases hi : c.workTapePos i = heads' i
      · exact ⟨0, Nat.zero_le _, by simp [c₁, hi]⟩
      · obtain ⟨-, m, hm, h⟩ := hmove i hi
        exact ⟨m, hm, by simpa [c₁, hi] using h⟩
    · intro i z hz
      by_cases hi : c.workTapePos i = heads' i
      · simpa [c₁, helpers₁, hi] using hcells i z (by simpa [c₁, hi] using hz)
      · obtain ⟨hz, hzx⟩ := (hcell i hi z).mp (by simpa [c₁, hi] using hz)
        have h : helpers₁ i z = helpers i z := by
          simp only [helpers₁]
          split_ifs <;> simp [hzx]
        rw [h]
        exact hcells i z hz
    · intro i z
      rw [htapes]
      by_cases hi : c.workTapePos i = heads' i
      · simp [c₁, hi]
      · by_cases hzx : z = c.workTapePos i <;> by_cases hE : erase.isSome <;>
          simp [c₁, hi, hcell i hi z, hzx, hE]
    · intro i z
      rw [hhelpers]
      by_cases hi : c.workTapePos i = heads' i
      · simp [c₁, helpers₁, hi]
      · by_cases hzx : z = c.workTapePos i <;>
          by_cases hE : helpers i (c.workTapePos i) = erase <;>
          simp [c₁, helpers₁, hi, hcell i hi z, hzx, hE]
    · intro i z hz
      by_cases hi : c.workTapePos i = heads' i
      · exact hS i (by simpa [c₁, hi] using hz)
      · exact hS i ((hcell i hi z).mp (by simpa [c₁, hi] using hz)).1

/-- **The run of `walkOver` without erasing.** As `runsWithin_walkOver`, and the tapes are left as
they are. -/
theorem runsWithin_walkOver_none (d : SignType) (marked : Bool) (c : Cfg k Symbol State input)
    (helpers : Fin k → ℤ → Option Symbol) {heads' : Fin k → ℤ} {N : ℕ} {S : Fin k → Finset ℤ}
    (hdist : ∀ i, ∃ n : ℕ, n ≤ N ∧ heads' i = c.workTapePos i + d * n)
    (hcells : ∀ i, ∀ z ∈ Finset.uIcc (c.workTapePos i) (heads' i),
      ((helpers i z).isSome = marked ↔ z ≠ heads' i))
    (hS : ∀ i, Finset.uIcc (c.workTapePos i) (heads' i) ⊆ S i) :
    (walkOver k d marked).RunsWithin (Fin.append S S) ((c.withHelpers helpers).withState (some ()))
      (Cfg.withHelpers ⟨none, c.inputPos, c.workTapes, heads', c.output⟩ helpers) (N + 1) :=
  runsWithin_walkOver d marked none c helpers hdist hcells (fun _ _ => by simp)
    (fun i z => by rw [eq_comm, ite_eq_right_iff]; exact fun h => h.2.2.symm) hS

end Turing.MultiTapeTM
