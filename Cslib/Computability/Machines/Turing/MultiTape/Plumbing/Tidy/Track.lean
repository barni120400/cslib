/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.HelperTapes

/-!
# Tracking the cells a machine visits

`track tm mark` runs `tm` on its work tapes and gives each of them a helper tape (see
`Turing.Cfg.withHelpers`). At every step it writes `mark` on the helper cell under each head, unless
that cell already holds a symbol. A machine that runs after it can read off the helper tapes which
cells `tm` may have written to.

The helper tapes are started with a symbol `origin` on cell `0`, so that cell `0` can be found
again. The cells a head has left form an interval `l, …, r`, and the helper tape is then
`Track.helperTape mark origin l r`. The last cell a head moves to is not marked: the head ends on or
next to the interval.

## Main definitions

* `Turing.MultiTapeTM.track`: the tracking machine.
* `Turing.MultiTapeTM.Track.helperTape`: the helper tape that marks an interval of cells.
* `Turing.MultiTapeTM.Track.Marked`: an interval of cells contains cell `0` and the non-blank cells
  of a tape, and the head is on or next to it.

## Main results

* `Turing.MultiTapeTM.step_track`: a step of `track tm mark` is a step of `tm` that marks the helper
  cells under the heads.
* `Turing.MultiTapeTM.runsWithin_track`: `track tm mark` follows a run path of `tm` step by step,
  within the cells of the path, and ends with every helper tape marking an interval as above.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- `tm` run on its work tapes with a helper tape for each of them: at every step it also writes
`mark` on the helper cell under each head, unless that cell already holds a symbol. -/
noncomputable def track (tm : MultiTapeTM k Symbol State) (mark : Symbol) :
    MultiTapeTM (k + k) Symbol State :=
  tm.adapt
    { read := fun heads => ⟨heads.inputSymbol, heads.workTapeSymbols ∘ Fin.castAdd k⟩
      action := fun heads a => a.withHelpers fun i =>
        some (some ((heads.workTapeSymbols (Fin.natAdd k i)).getD mark)) }

/-- A step of `track tm mark` from a running configuration is a step of `tm` that marks the helper
cells under the heads. -/
theorem step_track (tm : MultiTapeTM k Symbol State) (mark : Symbol)
    {c : Cfg k Symbol State input} {q : State} (hq : c.state = some q)
    (helpers : Fin k → ℤ → Option Symbol) :
    (track tm mark).step (c.withHelpers helpers) = (tm.step c).withHelpers fun i =>
      Function.update (helpers i) (c.workTapePos i)
        (some ((helpers i (c.workTapePos i)).getD mark)) := by
  rw [track, step_adapt (cfg := c.withHelpers helpers) hq, step_of_state hq]
  simp [Cfg.workTapeSymbols_withHelpers, Action.apply_withHelpers, Function.comp_def]

namespace Track

variable {mark origin : Symbol} {l r : ℤ}

/-- The helper tape that marks the cells `l, …, r`: cell `0` holds `origin`, the other cells of
`l, …, r` hold `mark`, and the remaining cells are blank. -/
def helperTape (mark origin : Symbol) (l r z : ℤ) : Option Symbol :=
  if z = 0 then some origin else if l ≤ z ∧ z ≤ r then some mark else none

/-- The cells `l, …, r` contain cell `0` and every non-blank cell of `tape`, and `head` is on or
next to them. -/
structure Marked (tape : ℤ → Option Symbol) (head l r : ℤ) : Prop where
  /-- cell `0` is not to the left of the cells -/
  left_le : l ≤ 0
  /-- cell `0` is not to the right of the cells -/
  le_right : 0 ≤ r
  /-- the head is at most one cell to the left of the cells -/
  left_le_head : l - 1 ≤ head
  /-- the head is at most one cell to the right of the cells -/
  head_le_right : head ≤ r + 1
  /-- the tape is blank outside the cells -/
  mem_of_ne_none : ∀ z, tape z ≠ none → l ≤ z ∧ z ≤ r

variable {tape tape' : ℤ → Option Symbol} {head head' : ℤ}

/-- Marking the cell under a head on or next to the cells `l, …, r` extends them by that cell. -/
lemma update_helperTape (h : Marked tape head l r) :
    Function.update (helperTape mark origin l r) head
      (some ((helperTape mark origin l r head).getD mark)) =
        helperTape mark origin (min l head) (max r head) := by
  have := h.left_le
  have := h.le_right
  have := h.left_le_head
  have := h.head_le_right
  funext z
  grind [helperTape, Function.update_apply]

/-- A step that writes only under the head and moves it by at most one cell extends the cells
`l, …, r` by the cell the head leaves. -/
lemma Marked.step (h : Marked tape head l r) (htape : ∀ z, z ≠ head → tape' z = tape z)
    (hhead : |head' - head| ≤ 1) : Marked tape' head' (min l head) (max r head) := by
  have := h.mem_of_ne_none
  constructor <;> grind [h.left_le, h.le_right, h.left_le_head, h.head_le_right]

end Track

open Track in
/-- **Tracking a run.** `track tm mark`, started on helper tapes that hold `origin` on cell `0`,
follows a run path of `tm` from its initial configuration step by step, within the cells of the
path. It ends with each helper tape marking cells `l i, …, r i` that the path visits, which contain
cell `0` and every non-blank cell of work tape `i`, with the head on or next to them. -/
theorem runsWithin_track (tm : MultiTapeTM k Symbol State) (mark origin : Symbol)
    {p : tm.RunPath input} (hp : p.head = tm.initCfg input) {S : Fin k → Finset ℤ}
    (hS : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ S i) :
    ∃ l r : Fin k → ℤ,
      (track tm mark).RunsWithin (Fin.append S S)
        ((tm.initCfg input).withHelpers fun _ => helperTape mark origin 0 0)
        (p.last.withHelpers fun i => helperTape mark origin (l i) (r i)) p.length ∧
      ∀ i, Marked (p.last.workTapes i) (p.last.workTapePos i) (l i) (r i) ∧
        Finset.Icc (l i) (r i) ⊆ S i := by
  -- the heads of a configuration on the path stay in the paired cells
  have hmem (c : Cfg k Symbol State input) (hc : ∀ i, c.workTapePos i ∈ S i)
      (helpers : Fin k → ℤ → Option Symbol) (j : Fin (k + k)) :
      (c.withHelpers helpers).workTapePos j ∈ Fin.append S S j := by
    cases j using Fin.addCases <;> simp [hc]
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    obtain rfl : c = tm.initCfg input := hp
    have h0 : ∀ i, (tm.initCfg input).workTapePos i ∈ S i := hS _ ⟨0, rfl⟩
    exact ⟨fun _ => 0, fun _ => 0, .refl (hmem _ h0 _), fun i =>
      ⟨⟨le_rfl, le_rfl, by simp, by simp, by simp⟩, by simpa using h0 i⟩⟩
  | snoc p c hc ih =>
    obtain ⟨l, r, hrun, hinv⟩ := ih (by simpa using hp) fun d hd =>
      hS d (RelSeries.mem_snoc.mpr (.inl hd))
    have hlast := hS _ (RelSeries.mem_snoc.mpr (.inl p.last_mem))
    have hc' := hS c (RelSeries.mem_snoc.mpr (.inr rfl))
    rw [RelSeries.last_snoc]
    rcases p.last.state.eq_none_or_eq_some with hq | ⟨q, hq⟩
    · -- a halted configuration stays as it is
      obtain rfl : c = p.last := (MultiTapeNTM.step_of_halt hq).mp hc
      exact ⟨l, r, hrun.mono (fun _ => subset_rfl) (Nat.le_succ _), hinv⟩
    · -- a running configuration takes a step, which `track tm mark` follows
      obtain rfl : tm.step p.last = c := step_iff.mp hc
      refine ⟨fun i => min (l i) (p.last.workTapePos i), fun i => max (r i) (p.last.workTapePos i),
        hrun.trans (.single (step_iff.mpr ?_) (hmem _ hlast _) (hmem _ hc' _)), fun i => ⟨?_, ?_⟩⟩
      · rw [step_track tm mark hq]
        exact congrArg _ (funext fun i => update_helperTape (hinv i).1)
      · refine (hinv i).1.step (fun z hz => ?_) ?_
        · rw [step_workTapes_of_state hq]
          split <;> simp [hz]
        · rw [step_of_state hq]
          exact workTapePos_apply_le ..
      · intro z hz
        have := (hinv i).1.left_le_head
        have := (hinv i).1.head_le_right
        have := (hinv i).2
        have := hlast i
        grind

end Turing.MultiTapeTM
