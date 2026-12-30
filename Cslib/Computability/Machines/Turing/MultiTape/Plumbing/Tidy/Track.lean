/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.MarkHeads
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential

/-!
# Tracking the cells a machine visits

`track tm mark origin` runs `tm` on its work tapes and gives each of them a helper tape (see
`Turing.Tapes.withHelpers`) that ends up marking the cells the head of the work tape has visited:
`origin` on cell `0` and `mark` on the other visited cells. A machine that runs after it can read
off the helper tapes where `tm` has been, and find cell `0` again.

It is the sequential composition of three machines:

* `markHeads k (some origin)` writes `origin` on cell `0` of every helper tape.
* `tm.withHelpers mark` performs the steps of `tm`, and at every step it writes `mark` on the helper
  cell under each head, unless the cell already holds a symbol.
* `markHeads k (some mark)` marks the cells the heads end on, which the second machine has not
  marked yet.

## Main definitions

* `Turing.MultiTapeTM.withHelpers`: a machine with helper tapes, marking the cells its heads leave.
* `Turing.MultiTapeTM.markedTape`: the helper tape that marks a set of cells.
* `Turing.MultiTapeTM.track`: the tracking machine.

## Main results

* `Turing.MultiTapeTM.step_withHelpers`: a step of `tm.withHelpers mark` is a step of `tm` that
  marks the helper cells under the heads.
* `Turing.MultiTapeTM.transformsWithinCells_track`: `track tm mark origin` follows a halting run
  path of `tm`, and its helper tapes end up marking exactly the cells the path visits.
-/

@[expose] public section

namespace Turing.MultiTapeTM

open MultiTapeNTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- `tm` with a helper tape for each work tape: it performs the steps of `tm`, and at every step it
also writes `mark` on the helper cell under each head, unless that cell already holds a symbol. -/
noncomputable def withHelpers (tm : MultiTapeTM k Symbol State) (mark : Symbol) :
    MultiTapeTM (k + k) Symbol State :=
  tm.adapt
    { read := fun heads => ⟨heads.inputSymbol, heads.workTapeSymbols ∘ Fin.castAdd k⟩
      action := fun heads a => a.withHelpers fun i =>
        some (some ((heads.workTapeSymbols (Fin.natAdd k i)).getD mark)) }

/-- A step of `tm.withHelpers mark` from a running configuration is a step of `tm` that marks the
helper cells under the heads. -/
theorem step_withHelpers (tm : MultiTapeTM k Symbol State) (mark : Symbol)
    {c : Cfg k Symbol State input} {q : State} (hq : c.state = some q)
    (helpers : Fin k → ℤ → Option Symbol) :
    (tm.withHelpers mark).step (c.withHelpers helpers) = (tm.step c).withHelpers fun i =>
      markCell (some mark) (helpers i) (c.workTapePos i) := by
  rw [withHelpers, step_adapt (cfg := c.withHelpers helpers) hq, step_of_state hq]
  simp [Cfg.workTapeSymbols_withHelpers, Action.apply_withHelpers, Function.comp_def, markCell]

/-- The helper tape that marks the cells `s`: cell `0` holds `origin`, the other cells of `s` hold
`mark`, and the remaining cells are blank. -/
def markedTape (mark origin : Symbol) (s : Finset ℤ) (z : ℤ) : Option Symbol :=
  if z = 0 then some origin else if z ∈ s then some mark else none

/-- The helper tape that marks the cells `s` is non-blank exactly on cell `0` and on the cells of
`s`. -/
lemma isSome_markedTape (mark origin : Symbol) (s : Finset ℤ) (z : ℤ) :
    (markedTape mark origin s z).isSome = decide (z = 0 ∨ z ∈ s) := by
  simp only [markedTape]
  split_ifs <;> simp [*]

/-- Writing `origin` on cell `0` of a blank tape gives the helper tape that marks no cell. -/
lemma markCell_origin (mark origin : Symbol) :
    markCell (some origin) (fun _ => none) 0 = markedTape mark origin ∅ := by
  funext z
  simp [markCell, markedTape, Function.update_apply]

/-- Erasing cell `0` of the helper tape that marks no cell leaves a blank tape. -/
@[simp]
lemma markCell_none_markedTape_empty (mark origin : Symbol) :
    markCell none (markedTape mark origin ∅) 0 = fun _ => none := by
  funext z
  by_cases hz : z = 0 <;> simp [markCell, markedTape, hz]

/-- Marking a cell of a helper tape adds the cell to the cells it marks. -/
lemma markCell_markedTape (mark origin : Symbol) (s : Finset ℤ) (x : ℤ) :
    markCell (some mark) (markedTape mark origin s) x = markedTape mark origin (insert x s) := by
  funext z
  simp only [markCell, Option.map_some]
  grind [markedTape, Function.update_apply]

variable {tm : MultiTapeTM k Symbol State} {mark origin : Symbol}

/-- Started on helper tapes that hold only `origin`, `tm.withHelpers mark` follows a run path of
`tm` and reaches helper tapes that mark the cells the path visits once the cells under the heads
are marked as well. -/
private theorem runsWithinCells_withHelpers (p : tm.RunPath input) {cells : Fin k → Finset ℤ}
    (hcells : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ cells i) :
    ∃ helpers, (tm.withHelpers mark).RunsWithinCells
        (p.head.withHelpers fun _ => markedTape mark origin ∅) (p.last.withHelpers helpers)
        p.length (Fin.append cells cells) ∧
      ∀ i, markCell (some mark) (helpers i) (p.last.workTapePos i) =
        markedTape mark origin (p.visitedByTapeHead i) := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    have hc := hcells c ⟨0, rfl⟩
    exact ⟨_, .refl (Fin.append_mem_append hc hc), fun i => by simp [markCell_markedTape]⟩
  | snoc p c hc ih =>
    obtain ⟨helpers, hrun, hhelpers⟩ := ih fun d hd => hcells d (RelSeries.mem_snoc.mpr (.inl hd))
    rcases p.last.state.eq_none_or_eq_some with hq | ⟨q, hq⟩
    · -- a halted configuration does not move, and neither does `tm.withHelpers mark`
      obtain rfl : c = p.last := (MultiTapeNTM.step_of_halt hq).mp hc
      refine ⟨helpers, by simpa using hrun.mono (Nat.le_succ _) subset_rfl, fun i => ?_⟩
      simp [hhelpers, RunPath.visitedByTapeHead_snoc,
        (RunPath.mem_visitedByTapeHead p).mpr ⟨_, p.last_mem, rfl⟩]
    · -- a running configuration takes a step, which marks the cells under its heads
      obtain rfl : tm.step p.last = c := step_iff.mp hc
      refine ⟨fun i => markCell (some mark) (helpers i) (p.last.workTapePos i), ?_, fun i => by
        simp [RunPath.visitedByTapeHead_snoc, hhelpers, markCell_markedTape]⟩
      have hc := hcells _ (RelSeries.mem_snoc.mpr (.inr rfl))
      rw [RelSeries.head_snoc, RelSeries.last_snoc]
      exact hrun.trans (.single (mem_stepRel_iff.mpr (step_withHelpers tm mark hq helpers))
        hrun.last_mem (Fin.append_mem_append hc hc))

/-- `tm` with helper tapes that end up marking the cells its heads visit: it writes `origin` on
cell `0` of every helper tape, runs `tm.withHelpers mark`, and marks the cells the heads end on. -/
noncomputable def track (tm : MultiTapeTM k Symbol State) (mark origin : Symbol) :
    MultiTapeTM (k + k) Symbol ((Unit ⊕ State) ⊕ Unit) :=
  ((markHeads k (some origin)).seq (tm.withHelpers mark)).seq (markHeads k (some mark))

/-- **The run of `track`.** The machine follows a halting run path of `tm` from its initial
configuration, taking two more steps and staying within the cells of the path. It halts on the
tapes the path ends on, with helper tape `i` marking exactly the cells that the head of work tape
`i` visits on the path. -/
theorem transformsWithinCells_track (tm : MultiTapeTM k Symbol State) (mark origin : Symbol)
    {p : tm.RunPath input} (hhead : p.head = tm.initCfg input) (hlast : p.last.Halted) :
    (track tm mark origin).TransformsWithinCells (.init (k + k) input)
      (p.last.tapes.withHelpers fun i => markedTape mark origin (p.visitedByTapeHead i))
      (p.length + 2) (Fin.append p.visitedByTapeHead p.visitedByTapeHead) := by
  have hcells : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ p.visitedByTapeHead i := fun c hc i =>
    p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩
  obtain ⟨helpers, hrun, hhelpers⟩ :=
    runsWithinCells_withHelpers (mark := mark) (origin := origin) p hcells
  rw [hhead, ← markCell_origin, show p.last.withHelpers helpers =
    (p.last.withHelpers helpers).tapes.cfg none from Cfg.ext hlast rfl rfl rfl rfl] at hrun
  have h₀ := transformsWithinCells_markHeads (some origin) (.init k input) (fun _ _ => none)
    (hhead ▸ hcells _ p.head_mem : ∀ i, (tm.initCfg input).workTapePos i ∈ _)
  rw [Tapes.init_withHelpers] at h₀
  have h₂ := transformsWithinCells_markHeads (some mark) p.last.tapes helpers
    (hcells _ p.last_mem)
  simp only [Cfg.tapes_workTapePos, hhelpers] at h₂
  exact ((h₀.seq hrun).seq h₂).mono (by lia) le_rfl

end Turing.MultiTapeTM
