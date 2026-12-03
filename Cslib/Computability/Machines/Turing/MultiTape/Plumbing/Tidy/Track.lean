/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.MarkHeads
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential

/-!
# Tracking the cells a machine visits

`track tm mark origin` runs `tm` on its work tapes and gives each of them a helper tape (see
`Turing.Cfg.withHelpers`) that ends up marking the cells the head of the work tape has visited:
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
* `Turing.MultiTapeTM.runsWithin_track`: `track tm mark origin` follows a halting run path of `tm`,
  and its helper tapes end up marking exactly the cells the path visits.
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

/-- The helper tape that marks the cells `V`: cell `0` holds `origin`, the other cells of `V` hold
`mark`, and the remaining cells are blank. -/
def markedTape (mark origin : Symbol) (V : Finset ℤ) (z : ℤ) : Option Symbol :=
  if z = 0 then some origin else if z ∈ V then some mark else none

/-- A helper tape that marks the cells `V` is non-blank on cell `0` and on the cells of `V`. -/
lemma isSome_markedTape (mark origin : Symbol) (V : Finset ℤ) (z : ℤ) :
    (markedTape mark origin V z).isSome = decide (z = 0 ∨ z ∈ V) := by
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
lemma markCell_markedTape (mark origin : Symbol) (V : Finset ℤ) (x : ℤ) :
    markCell (some mark) (markedTape mark origin V) x = markedTape mark origin (insert x V) := by
  funext z
  simp only [markCell, Option.map_some]
  grind [markedTape, Function.update_apply]

variable {tm : MultiTapeTM k Symbol State} {mark origin : Symbol}

/-- **Following a run and marking the last cells.** `tm.withHelpers mark`, followed by
`markHeads k (some mark)`, follows a halting run path of `tm`. Started on helper tapes that mark
the cells `V`, it ends with helper tapes that mark `V` and the cells the path visits. -/
private theorem runsWithin_withHelpers_seq_markHeads (p : tm.RunPath input) (hlast : p.last.Halted)
    (V : Fin k → Finset ℤ) {S : Fin k → Finset ℤ} (hS : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ S i) :
    ((tm.withHelpers mark).seq (markHeads k (some mark))).RunsWithin (Fin.append S S)
      ((p.head.withHelpers fun i => markedTape mark origin (V i)).mapState (handOver ()))
      (((p.last.withHelpers fun i => markedTape mark origin (p.visitedByTapeHead i ∪ V i)).withState
        none).mapState (Option.map .inr)) (p.length + 1) := by
  induction p using RelSeries.inductionOn generalizing V with
  | singleton c =>
    have hc := hS c ⟨0, rfl⟩
    simpa [markCell_markedTape] using runsWithin_seq (tm₀ := tm.withHelpers mark)
      (.refl (Cfg.workTapePos_withHelpers_mem hc _)) hlast
      (runsWithin_markHeads (some mark) c (fun i => markedTape mark origin (V i)) hc)
  | cons p c hc ih =>
    have hmem {d} : d ∈ p.cons c hc ↔ d = c ∨ d ∈ p := by
      simp [← RelSeries.mem_toList, RelSeries.toList_cons]
    have hp (d) (hd : d ∈ p) := hS d (hmem.mpr (.inr hd))
    rw [RelSeries.last_cons] at hlast
    rcases c.state.eq_none_or_eq_some with hq | ⟨q, hq⟩
    · -- a halted configuration does not move: the path stays where it is
      obtain rfl : p.head = c := (MultiTapeNTM.step_of_halt hq).mp hc
      have hhead (i : Fin k) : p.head.workTapePos i ∈ RunPath.visitedByTapeHead p i ∪ V i :=
        Finset.mem_union_left _ ((RunPath.mem_visitedByTapeHead p).mpr ⟨_, p.head_mem, rfl⟩)
      simpa [RunPath.visitedByTapeHead_cons, hhead] using
        (ih hlast V hp).mono (fun _ => subset_rfl) (Nat.le_succ _)
    · -- a running configuration takes a step, which marks the cells under its heads
      have hstep : tm.step c = p.head := step_iff.mp hc
      have h := ih hlast (fun i => insert (c.workTapePos i) (V i)) hp
      simp only [← markCell_markedTape, ← hstep, ← step_withHelpers tm mark hq] at h
      have hseq : ((tm.withHelpers mark).seq (markHeads k (some mark))).Step
          ((c.withHelpers fun i => markedTape mark origin (V i)).mapState (handOver ())) _ :=
        (combineLeftHom (handOver_some _)).map_rel ⟨by simp [hq], step_iff.mpr rfl⟩
      simpa [RunPath.visitedByTapeHead_cons, ← hstep] using
        h.head hseq (Cfg.workTapePos_withHelpers_mem (hS c (hmem.mpr (.inl rfl))) fun i =>
          markedTape mark origin (V i))

/-- `tm` with helper tapes that end up marking the cells its heads visit: it writes `origin` on
cell `0` of every helper tape, runs `tm.withHelpers mark`, and marks the cells the heads end on. -/
noncomputable def track (tm : MultiTapeTM k Symbol State) (mark origin : Symbol) :
    MultiTapeTM (k + k) Symbol (Unit ⊕ (State ⊕ Unit)) :=
  (markHeads k (some origin)).seq ((tm.withHelpers mark).seq (markHeads k (some mark)))

/-- **Tracking a run.** `track tm mark origin` follows a halting run path of `tm` from its initial
configuration, taking two more steps and staying within the cells of the path. It halts in the last
configuration of the path, with helper tape `i` marking exactly the cells that the head of work
tape `i` visits on the path. -/
theorem runsWithin_track (tm : MultiTapeTM k Symbol State) (mark origin : Symbol)
    {p : tm.RunPath input} (hhead : p.head = tm.initCfg input) (hlast : p.last.Halted) :
    (track tm mark origin).RunsWithin
      (Fin.append p.visitedByTapeHead p.visitedByTapeHead) ((track tm mark origin).initCfg input)
      ((p.last.withHelpers fun i => markedTape mark origin (p.visitedByTapeHead i)).withState none)
      (p.length + 2) := by
  have hS : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ p.visitedByTapeHead i := fun c hc i =>
    p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩
  have h₀ := runsWithin_markHeads (some origin) (tm.initCfg input) (fun _ _ => none)
    (hhead ▸ hS _ p.head_mem : ∀ i, (tm.initCfg input).workTapePos i ∈ _)
  rw [initCfg, Cfg.init_withHelpers] at h₀
  have h₁ := runsWithin_withHelpers_seq_markHeads (mark := mark) (origin := origin) p hlast
    (fun _ => ∅) hS
  simp only [hhead, ← markCell_origin, Finset.union_empty] at h₁
  exact (runsWithin_seq h₀ rfl h₁).mono (fun _ => subset_rfl) (by lia)

end Turing.MultiTapeTM
