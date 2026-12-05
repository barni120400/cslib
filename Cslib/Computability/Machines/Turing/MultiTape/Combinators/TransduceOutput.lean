/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Automata.DA.Transducer
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Basic.Finite.Prod

/-!
# Transducing the output of a machine

Composing a Turing machine with a subsequential transducer:
`tm.transduceOutput tr n` behaves like `tm`, but pipes its output through the subsequential
transducer `tr`. The word that `tr` emits on the output of a step of `tm` is emitted one symbol per
step, with the tape heads standing still, and the step of `tm` is performed together with the last
symbol. While the heads stand still, `tm` reads the same symbols, so the machine recomputes the
word at each step and only counts the symbols emitted, up to `n`. On the step where `tm` halts, the
word includes the final output of `tr`. A step of `tm` thus takes `max 1 w.length` steps for its
word `w`, and the whole run at most the time of `tm` plus the length of the output. If `m` and `l`
bound the words emitted on transitions and at the end, the capacity `n = m + l` suffices.

## Main definitions

* `Turing.MultiTapeTM.transduceOutput`: the machine with transduced output.

## Main results

* `Turing.MultiTapeTM.ComputesInTimeAndSpace.transduceOutput`: if `tm` outputs `out` in time `t`
  and space `s`, and the words emitted by `tr` on transitions and at the end have length at most
  `m` and `l`, then `tm.transduceOutput tr (m + l)` outputs `tr.eval out` in time
  `t + (tr.eval out).length` and space `s`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.transduceOutput`: the same for computable functions.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Automata

variable {k : ℕ} {Symbol State StateT : Type*} {input : List Symbol}

/-- The output of `tr` on `w` from state `q`, including the final output if and only if
`halted` holds. -/
def transduced (tr : SubsequentialTransducer StateT Symbol Symbol) :
    (halted : Bool) → StateT → List Symbol → List Symbol
  | true, q, w => tr.evalFrom q w
  | false, q, w => tr.toSequentialTransducer.evalFrom q w

attribute [simp] transduced.eq_1 transduced.eq_2

/-- The machine that behaves like `tm`, but pipes its output through the subsequential
transducer `tr`. In state `(q, qT, i)`, `tm` is in state `q`, `tr` is in state `qT`, and `i`
symbols have been emitted of the word `w` that `tr` emits on the output of the next step of `tm`
(including the final output if this step halts). The machine emits the symbols of `w` one per step
with its heads standing still, so `tm` reads the same symbols and `w` stays the same, and performs
the step of `tm` together with the last one.

The counter has `n + 1` values, so the machine outputs what `tr` emits only if `n` bounds the
lengths of all these words. -/
noncomputable def transduceOutput (tm : MultiTapeTM k Symbol State)
    (tr : SubsequentialTransducer StateT Symbol Symbol) (n : ℕ) :
    MultiTapeTM k Symbol (State × StateT × Fin (n + 1)) :=
  ofTr (tm.q₀, tr.start, 0) fun ⟨q, qT, i⟩ inp work =>
    let a := tm.tr q inp work
    let w := transduced tr a.state.isNone qT a.output.toList
    if i.val + 1 < w.length then ⟨0, fun _ => (none, 0), w[i.val]?, some (q, qT, i + 1)⟩
    else ⟨a.inputTape, a.workTapes, w[i.val]?, a.state.map (·, a.output.toList.foldl tr.tr qT, 0)⟩

namespace TransduceOutput

variable (tr : SubsequentialTransducer StateT Symbol Symbol) {n : ℕ}
  {tm : MultiTapeTM k Symbol State}

/-- The word that `tr` emits on the output of a step of `tm` is short. -/
private lemma length_transduced_le {m l : ℕ} (hemit : ∀ q b, (tr.emit q b).length ≤ m)
    (hfinal : ∀ q, (tr.finalOut q).length ≤ l) (halted : Bool) (q : StateT) (b : Option Symbol) :
    (transduced tr halted q b.toList).length ≤ m + if halted then l else 0 := by
  rcases b <;> cases halted <;> simp <;> grind

private lemma transduced_append (halted : Bool) (q : StateT) (x y : List Symbol) :
    transduced tr halted q (x ++ y) =
      tr.toSequentialTransducer.evalFrom q x ++ transduced tr halted (x.foldl tr.tr q) y := by
  cases halted <;> apply SubsequentialTransducer.evalFrom_append

/-- The configuration of `tm.transduceOutput tr n` that simulates the configuration `c` of `tm`,
with nothing of the next word emitted. It is halted if `c` is. -/
def cfg (c : Cfg k Symbol State input) : Cfg k Symbol (State × StateT × Fin (n + 1)) input :=
  ⟨c.state.map (·, c.output.foldl tr.tr tr.start, 0), c.inputPos, c.workTapes, c.workTapePos,
    transduced tr c.state.isNone tr.start c.output⟩

section Steps

variable {e : Cfg k Symbol (State × StateT × Fin (n + 1)) input} {q : State} {qT : StateT}
  {i : Fin (n + 1)} {a : Action k Symbol State} {w : List Symbol}

/-- Before the last symbol of the word `w`, the machine emits the next one. -/
lemma step_of_lt (he : e.state = some (q, qT, i))
    (ha : tm.tr q e.inputSymbol e.workTapeSymbols = a)
    (hw : transduced tr a.state.isNone qT a.output.toList = w) (hi : i.val + 1 < w.length) :
    (tm.transduceOutput tr n).step e =
      { e with state := some (q, qT, i + 1), output := e.output ++ w[i.val]?.toList } := by
  rw [step_of_state he, transduceOutput, tr_ofTr]
  ext <;> simp [Action.apply, ha, hw, hi]

/-- With the last symbol of the word `w`, the machine performs the step `a` of `tm`. -/
lemma step_of_not_lt (he : e.state = some (q, qT, i))
    (ha : tm.tr q e.inputSymbol e.workTapeSymbols = a)
    (hw : transduced tr a.state.isNone qT a.output.toList = w) (hi : ¬i.val + 1 < w.length) :
    (tm.transduceOutput tr n).step e =
      Action.apply ⟨a.inputTape, a.workTapes, w[i.val]?,
        a.state.map (·, a.output.toList.foldl tr.tr qT, 0)⟩ e := by
  rw [step_of_state he, transduceOutput, tr_ofTr]
  simp [ha, hw, hi]

end Steps

/-- A step of `tm` from `c` is simulated by `max 1 w.length` steps, where `w` is the word that `tr`
emits on its output. Their work heads are those of `c` or of the successor of `c`. -/
lemma exists_runPath_step {m l : ℕ} (hemit : ∀ q b, (tr.emit q b).length ≤ m)
    (hfinal : ∀ q, (tr.finalOut q).length ≤ l) {c : Cfg k Symbol State input} (hc : ¬c.Halted) :
    ∃ p : (tm.transduceOutput tr (m + l)).RunPath input, p.head = cfg tr c ∧
      p.last = cfg tr (tm.step c) ∧
      p.length + (transduced tr c.state.isNone tr.start c.output).length ≤
        1 + (transduced tr (tm.step c).state.isNone tr.start (tm.step c).output).length ∧
      ∀ e ∈ p, e.workTapePos = c.workTapePos ∨ e.workTapePos = (tm.step c).workTapePos := by
  obtain ⟨_ | q, pos, tapes, heads, out⟩ := c
  · exact absurd rfl hc
  set c : Cfg k Symbol State input := ⟨some q, pos, tapes, heads, out⟩
  set a := tm.tr q c.inputSymbol c.workTapeSymbols
  set w := transduced tr a.state.isNone (out.foldl tr.tr tr.start) a.output.toList with hw_def
  have hw : w.length ≤ m + l :=
    (length_transduced_le tr hemit hfinal a.state.isNone _ a.output).trans (by split <;> lia)
  -- after `j` steps, the first `j` symbols of `w` are emitted
  have emit (j : ℕ) (hj : j + 1 ≤ max 1 w.length) :
      (tm.transduceOutput tr (m + l)).runFrom (cfg tr c) j =
        { cfg (n := m + l) tr c with
          state := some (q, out.foldl tr.tr tr.start, ⟨j, by lia⟩)
          output := (cfg (n := m + l) tr c).output ++ w.take j } := by
    induction j with
    | zero => ext <;> simp [runFrom, cfg, c]
    | succ j ih =>
      have hfin : (⟨j, by omega⟩ : Fin (m + l + 1)) + 1 = ⟨j + 1, by omega⟩ :=
        Fin.ext (Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega))
      rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih (by lia),
        step_of_lt tr (a := a) (w := w) rfl rfl rfl (by simp; omega)]
      ext <;> simp [List.take_add_one, hfin]
  obtain ⟨L, hL⟩ : ∃ L, max 1 w.length = L + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [show tm.step c = a.apply c from step_of_state rfl]
  -- the last step performs the step of `tm` with the last symbol
  have hlast : (tm.transduceOutput tr (m + l)).runFrom (cfg tr c) (L + 1) = cfg tr (a.apply c) := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, emit L (by omega),
      step_of_not_lt tr (a := a) (w := w) rfl rfl rfl (by simp; omega)]
    have hword : w.take L ++ w[L]?.toList = w := by
      rw [← List.take_add_one, List.take_of_length_le (by omega)]
    ext <;> simp [cfg, Action.apply, c, List.foldl_append, transduced_append, hword, ← hw_def]
  refine ⟨.ofDeterministic _ (cfg tr c) (L + 1), rfl, hlast, ?_, ?_⟩
  · change L + 1 + _ ≤ _
    simp only [c, Action.apply, transduced_append, List.length_append, Option.isNone_some,
      transduced.eq_2]
    change _ ≤ 1 + (_ + w.length)
    omega
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    change ((tm.transduceOutput tr (m + l)).runFrom (cfg tr c) i).workTapePos = _ ∨ _
    rcases Nat.lt_or_ge i (L + 1) with h | h
    · exact .inl (by rw [emit i (by omega)]; rfl)
    · obtain rfl : i = L + 1 := by change i < L + 1 + 1 at hi; omega
      exact .inr (congrArg Cfg.workTapePos hlast)

/-- `t` steps of `tm` are simulated by a run path of at most `t` steps plus one step per symbol
of output added, whose work heads are those of the run of `tm`. -/
lemma exists_runPath {m l : ℕ} (hemit : ∀ q b, (tr.emit q b).length ≤ m)
    (hfinal : ∀ q, (tr.finalOut q).length ≤ l) (c : Cfg k Symbol State input) (t : ℕ) :
    ∃ p : (tm.transduceOutput tr (m + l)).RunPath input, p.head = cfg tr c ∧
      p.last = cfg tr (tm.runFrom c t) ∧
      p.length + (transduced tr c.state.isNone tr.start c.output).length ≤
        t + (transduced tr (tm.runFrom c t).state.isNone tr.start
          (tm.runFrom c t).output).length ∧
      ∀ e ∈ p, ∃ i ≤ t, e.workTapePos = (tm.runFrom c i).workTapePos := by
  induction t with
  | zero =>
    exact ⟨.singleton _ (cfg tr c), rfl, rfl, by simp [runFrom],
      fun _ ⟨_, h⟩ => ⟨0, le_rfl, h ▸ rfl⟩⟩
  | succ t ih =>
    obtain ⟨p, hh, hl, hlen, hmem⟩ := ih
    have hsucc : tm.runFrom c (t + 1) = tm.step (tm.runFrom c t) := by
      rw [runFrom, Function.iterate_succ_apply', ← runFrom]
    rw [hsucc]
    by_cases hc : (tm.runFrom c t).Halted
    · rw [step_of_halt hc]
      exact ⟨p, hh, hl, by lia, fun e he => (hmem e he).imp fun _ ⟨hi, h⟩ => ⟨by lia, h⟩⟩
    · obtain ⟨p', hh', hl', hlen', hmem'⟩ := exists_runPath_step tr hemit hfinal hc
      refine ⟨p.smash p' (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; omega,
        fun e he => ?_⟩
      rcases RelSeries.mem_or_mem_of_mem_smash he with he | he
      · exact (hmem e he).imp fun _ ⟨hi, h⟩ => ⟨by lia, h⟩
      · exact (hmem' e he).elim (⟨t, by lia, ·⟩) (⟨t + 1, le_rfl, hsucc ▸ ·⟩)

end TransduceOutput

open TransduceOutput in
/-- If `tm` outputs `out` in time `t` and space `s`, and the words emitted by `tr` on its
transitions and at the end have length at most `m` and `l`, then `tm.transduceOutput tr (m + l)`
outputs `tr.eval out` in time `t + (tr.eval out).length` and space `s`. -/
theorem ComputesInTimeAndSpace.transduceOutput {tm : MultiTapeTM k Symbol State}
    (tr : SubsequentialTransducer StateT Symbol Symbol) {m l : ℕ}
    (hemit : ∀ q b, (tr.emit q b).length ≤ m) (hfinal : ∀ q, (tr.finalOut q).length ≤ l)
    {out : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input out t s) :
    (tm.transduceOutput tr (m + l)).ComputesInTimeAndSpace input (tr.eval out)
      (t + (tr.eval out).length) s := by
  obtain ⟨p, hh, halt, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  obtain ⟨q, hqh, hql, hlen, hmem⟩ := exists_runPath tr hemit hfinal p.head p.length
  rw [← runPath_last_eq_runFrom] at hql hlen
  simp only [hh, show p.last.state.isNone from Option.isNone_iff_eq_none.mpr halt] at hlen
  simp [MultiTapeNTM.initCfg, Cfg.init] at hlen
  refine computesInTimeAndSpace_iff_exists_runPath.mpr ⟨q, by rw [hqh, hh]; rfl,
    by rw [hql]; simp [cfg, halt], by rw [hql]; simp [cfg, halt],
    by lia, ?_⟩
  refine (MultiTapeNTM.RunPath.space_le_sum_card _ (S := p.visitedByTapeHead)
    fun e he l => ?_).trans hs
  obtain ⟨i, hi, h⟩ := hmem e he
  exact p.mem_visitedByTapeHead.mpr
    ⟨_, ⟨⟨i, by lia⟩, runPath_apply_eq_runFrom ..⟩, (congrFun h l).symm⟩

/-- If `f` is computable in time `t` and space `s` with output encoding `encOut`, and the finite
subsequential transducer `tr` translates `encOut b` to `encOut' (g b)`, then `g ∘ f` is
computable in the time of `f` plus the length of the output, and in space `s`, with output
encoding `encOut'`. -/
theorem ComputableInTimeAndSpace.transduceOutput {α β γ : Type*} {f : α → β} {g : β → γ}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {encOut' : γ ↪ List Bool} {t s : α → ℕ}
    {StateT : Type} [Finite StateT] (tr : SubsequentialTransducer StateT Bool Bool)
    (hg : ∀ b, tr.eval (encOut b) = encOut' (g b))
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ComputableInTimeAndSpace (g ∘ f) encIn encOut' (fun a => t a + (encOut' (g (f a))).length)
      s := by
  obtain ⟨m, hm⟩ := tr.exists_outputBoundedBy_of_finite
  obtain ⟨k, State, _, tm, htm⟩ := h
  exact ⟨k, _, inferInstance, tm.transduceOutput tr (m + m),
    fun a => by
      simpa [hg] using (htm a).transduceOutput tr (fun q b => hm q (some b)) fun q => hm q none⟩

end Turing.MultiTapeTM
