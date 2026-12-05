/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Head movement along run paths

This file collects how a step moves the work-tape heads and changes the work tapes, and what this
implies for the cells visited along a run path: a head moves by at most one cell per step, so it
visits every cell between its first and last positions, and a cell changes only under its head.

-/

@[expose] public section

namespace Turing.MultiTapeNTM

variable {k k' : ℕ} {State State' Symbol : Type*} {input input' : List Symbol}
variable {ntm : MultiTapeNTM k Symbol State} {ntm' : MultiTapeNTM k' Symbol State'}

/-- A work-tape head moves by at most one cell in a single step. -/
lemma Step.workTapePos_le {c c' : Cfg k Symbol State input} (h : ntm.Step c c') (i : Fin k) :
    |c'.workTapePos i - c.workTapePos i| ≤ 1 := by
  unfold Step at h
  split at h
  · simp [h]
  · obtain ⟨a, _, rfl⟩ := h
    exact workTapePos_apply_le a c i

/-- A step does not change a work-tape cell away from its head. -/
lemma Step.workTapes_eq_of_ne {c c' : Cfg k Symbol State input} (h : ntm.Step c c') {i : Fin k}
    {z : ℤ} (hz : z ≠ c.workTapePos i) : c'.workTapes i z = c.workTapes i z := by
  unfold Step at h
  split at h
  · simp [h]
  · obtain ⟨a, _, rfl⟩ := h
    rw [Action.apply_workTapes]
    cases ha : (a.workTapes i).1 <;> simp [ha, hz]

namespace RunPath

/-- **The cells a head visits form an interval.** A cell lies in the interval of a head exactly when
the head is on it in some configuration of the path, since the head moves by at most one cell per
step. -/
lemma mem_visitedByTapeHead (p : ntm.RunPath input) {i : Fin k} {z : ℤ} :
    z ∈ p.visitedByTapeHead i ↔ ∃ c ∈ p, c.workTapePos i = z := by
  refine ⟨fun hz => ?_, fun ⟨c, hc, h⟩ => h ▸ p.workTapePos_mem_visitedByTapeHead hc i⟩
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    refine ⟨c, ⟨0, rfl⟩, ?_⟩
    simpa [visitedByTapeHead, RelSeries.singleton, eq_comm] using hz
  | snoc p c h ih =>
    have hp : ∀ d ∈ p, d ∈ p.snoc c h := fun _ hd => RelSeries.mem_snoc.mpr (.inl hd)
    by_cases hzp : z ∈ visitedByTapeHead p i
    · obtain ⟨d, hd, rfl⟩ := ih hzp
      exact ⟨d, hp d hd, rfl⟩
    refine ⟨c, RelSeries.mem_snoc.mpr (.inr rfl), ?_⟩
    -- the new cell is next to the last one, so the interval grows by at most this cell
    have hle : visitedByTapeHead (p.snoc c h) i ≤
        visitedByTapeHead p i ⊔ .pure (c.workTapePos i) :=
      visitedByTapeHead_le _ fun d hd => (RelSeries.mem_snoc.mp hd).elim
        (fun hd => NonemptyInterval.coe_subset_coe.mpr le_sup_left
          (workTapePos_mem_visitedByTapeHead p hd i))
        fun hd => hd ▸ NonemptyInterval.coe_subset_coe.mpr le_sup_right
          (NonemptyInterval.mem_pure_self _)
    have hlast := workTapePos_mem_visitedByTapeHead p p.last_mem i
    have := abs_le.mp (Step.workTapePos_le h i)
    rw [NonemptyInterval.mem_def] at hz hzp hlast
    simp only [NonemptyInterval.le_def, NonemptyInterval.fst_sup, NonemptyInterval.snd_sup,
      NonemptyInterval.pure_fst, NonemptyInterval.pure_snd] at hle
    omega

/-- A work-tape cell that differs between the first and the last configuration of a path was
visited by its head. -/
lemma mem_visitedByTapeHead_of_workTapes_ne (p : ntm.RunPath input) {i : Fin k} {z : ℤ}
    (h : p.last.workTapes i z ≠ p.head.workTapes i z) : z ∈ p.visitedByTapeHead i := by
  induction p using RelSeries.inductionOn' with
  | singleton c => exact absurd rfl h
  | snoc p c hs ih =>
    have hp : ∀ d ∈ p, d ∈ p.snoc c hs := fun _ hd => RelSeries.mem_snoc.mpr (.inl hd)
    by_cases hz : z = p.last.workTapePos i
    · exact hz ▸ workTapePos_mem_visitedByTapeHead _ (hp _ p.last_mem) i
    · rw [RelSeries.last_snoc, RelSeries.head_snoc, Step.workTapes_eq_of_ne hs hz] at h
      exact NonemptyInterval.coe_subset_coe.mpr (visitedByTapeHead_le_of_subset hp i) (ih h)

end RunPath

end Turing.MultiTapeNTM
