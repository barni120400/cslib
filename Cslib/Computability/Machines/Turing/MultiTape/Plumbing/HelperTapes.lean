/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Fin.Tuple

/-!
# Helper tapes

A machine with `k + k` work tapes can use the last `k` as *helper tapes* of the first `k`: the head
of helper tape `i` moves together with the head of work tape `i`, so the helper tape can record
something about each cell of the work tape, for instance that its head has visited the cell.

Work tape `i` is tape `Fin.castAdd k i` and its helper tape is tape `Fin.natAdd k i`.

## Main definitions

* `Turing.Cfg.withHelpers`: a configuration with a helper tape for each work tape.
* `Turing.Action.withHelpers`: an action that also writes on the helper tapes and moves their heads
  with the heads of the work tapes.

## Main results

* `Turing.Action.apply_withHelpers`: such an action acts on such a configuration as the action acts
  on the configuration, and it writes on the helper cells under the heads.
* `Turing.MultiTapeTM.step_ofTr_withHelpers`: the step of a machine whose transition function
  answers with such an action.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The configuration `c` with a helper tape for each work tape: helper tape `i` holds `helpers i`
and its head is where the head of work tape `i` is. -/
@[simps -fullyApplied]
def Cfg.withHelpers (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol) :
    Cfg (k + k) Symbol State input :=
  ⟨c.state, c.inputPos, Fin.append c.workTapes helpers, Fin.append c.workTapePos c.workTapePos,
    c.output⟩

/-- The action `a` with helper tapes: it also performs `write i` on helper tape `i` and moves its
head as `a` moves the head of work tape `i`. -/
@[simps -fullyApplied]
def Action.withHelpers (a : Action k Symbol State) (write : Fin k → Option (Option Symbol)) :
    Action (k + k) Symbol State :=
  ⟨a.inputTape, Fin.append a.workTapes fun i => (write i, (a.workTapes i).2), a.output, a.state⟩

variable {c : Cfg k Symbol State input} {helpers : Fin k → ℤ → Option Symbol}

/-- The input symbol does not depend on the helper tapes. -/
@[simp]
lemma Cfg.inputSymbol_withHelpers : (c.withHelpers helpers).inputSymbol = c.inputSymbol :=
  rfl

/-- The heads read the symbols of `c` on the work tapes, and on each helper tape the cell under the
head of its work tape. -/
lemma Cfg.workTapeSymbols_withHelpers : (c.withHelpers helpers).workTapeSymbols =
    Fin.append c.workTapeSymbols fun i => helpers i (c.workTapePos i) := by
  funext l
  cases l using Fin.addCases <;> simp [Cfg.workTapeSymbols]

/-- If the heads of `c` are in the cells `S`, then with helper tapes the heads of both the work
tapes and the helper tapes are in them. -/
lemma Cfg.workTapePos_withHelpers_mem {S : Fin k → Finset ℤ} (hc : ∀ i, c.workTapePos i ∈ S i)
    (helpers : Fin k → ℤ → Option Symbol) (j : Fin (k + k)) :
    (c.withHelpers helpers).workTapePos j ∈ Fin.append S S j := by
  cases j using Fin.addCases <;> simp [hc]

/-- The initial configuration with blank helper tapes is the initial configuration on `k + k` work
tapes. -/
lemma Cfg.init_withHelpers (q₀ : State) (input : List Symbol) :
    (Cfg.init (k := k) q₀ input).withHelpers (fun _ _ => none) = Cfg.init q₀ input := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> cases l using Fin.addCases <;> simp

/-- An action with helper tapes acts on a configuration with helper tapes as the action acts on the
configuration, and it writes on the helper cells under the heads. -/
lemma Action.apply_withHelpers (a : Action k Symbol State) (write : Fin k → Option (Option Symbol))
    (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol) :
    (a.withHelpers write).apply (c.withHelpers helpers) = (a.apply c).withHelpers fun i =>
      (write i).elim (helpers i) (Function.update (helpers i) (c.workTapePos i)) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> cases l using Fin.addCases with
  | left i => simp [Action.apply]
  | right i => cases h : write i <;> simp [Action.apply, h]

/-- The heads of a configuration with helper tapes are in the cells `S` exactly when the heads of
the configuration are. This is the form `simp` reaches. -/
@[simp]
lemma forall_append_mem_append {heads : Fin k → ℤ} {S : Fin k → Finset ℤ} :
    (∀ j, Fin.append heads heads j ∈ Fin.append S S j) ↔ ∀ i, heads i ∈ S i := by
  simp [Fin.forall_fin_add]

/-- **The step of a machine with helper tapes.** If the transition function of the machine answers
the symbols under the heads by an action with helper tapes, then its step on a configuration with
helper tapes is that action on the configuration, with the helper cells under the heads written. -/
theorem MultiTapeTM.step_ofTr_withHelpers {q₀ q : State}
    {f : State → Option Symbol → (Fin (k + k) → Option Symbol) → Action (k + k) Symbol State}
    (hq : c.state = some q) (helpers : Fin k → ℤ → Option Symbol) {a : Action k Symbol State}
    {write : Fin k → Option (Option Symbol)}
    (hf : f q c.inputSymbol (Fin.append c.workTapeSymbols fun i => helpers i (c.workTapePos i)) =
      a.withHelpers write) :
    (MultiTapeTM.ofTr q₀ f).step (c.withHelpers helpers) = (a.apply c).withHelpers fun i =>
      (write i).elim (helpers i) (Function.update (helpers i) (c.workTapePos i)) := by
  rw [MultiTapeTM.step_of_state (cfg := c.withHelpers helpers) hq, MultiTapeTM.tr_ofTr,
    Cfg.workTapeSymbols_withHelpers, Cfg.inputSymbol_withHelpers, hf, Action.apply_withHelpers]

/-! ### One work tape with its helper tape -/

section Pair

variable {q q' : Option State} {ip : Fin (input.length + 2)} {tape helper : ℤ → Option Symbol}
  {x : ℤ} {out : List Symbol}

/-- The configuration of one work tape with its helper tape: the tapes hold `tape` and `helper`
and both heads are on cell `x`. -/
def pairCfg (q : Option State) (ip : Fin (input.length + 2)) (tape helper : ℤ → Option Symbol)
    (x : ℤ) (out : List Symbol) : Cfg (1 + 1) Symbol State input :=
  Cfg.withHelpers ⟨q, ip, fun _ => tape, fun _ => x, out⟩ fun _ => helper

/-- The action on one work tape with its helper tape that writes `w` and `h` on the two cells under
the heads, moves both heads by `d` and goes to state `q`. It leaves the input head and the output
as they are. -/
def pairAction (w h : Option (Option Symbol)) (d : SignType) (q : Option State) :
    Action (1 + 1) Symbol State :=
  Action.withHelpers ⟨0, fun _ => (w, d), none, q⟩ fun _ => h

@[simp]
lemma pairCfg_state : (pairCfg q ip tape helper x out).state = q :=
  rfl

@[simp]
lemma pairCfg_withState : (pairCfg q ip tape helper x out).withState q' =
    pairCfg q' ip tape helper x out :=
  rfl

/-- The heads read the two cells on cell `x`. -/
@[simp]
lemma workTapeSymbols_pairCfg : (pairCfg q ip tape helper x out).workTapeSymbols =
    Fin.append (fun _ => tape x) fun _ => helper x :=
  Cfg.workTapeSymbols_withHelpers

/-- Both heads of a pair are on cell `x`. -/
@[simp]
lemma pairCfg_workTapePos (j : Fin (1 + 1)) :
    (pairCfg q ip tape helper x out).workTapePos j = x := by
  simp [pairCfg]

/-- A pair action writes on the two cells under the heads and moves both heads. -/
@[simp]
lemma pairAction_apply {w h : Option (Option Symbol)} {d : SignType} :
    (pairAction w h d q').apply (pairCfg q ip tape helper x out) =
      pairCfg q' ip (w.elim tape (Function.update tape x))
        (h.elim helper (Function.update helper x)) (x + d) out := by
  rw [pairAction, pairCfg, Action.apply_withHelpers, pairCfg]
  congr 1
  refine Cfg.ext rfl ?_ ?_ rfl ?_ <;> cases w <;> simp [Action.apply]

/-- The step of a machine on one work tape with its helper tape: the action that its transition
function gives for the two cells under the heads. -/
@[simp]
theorem MultiTapeTM.step_pairCfg (tm : MultiTapeTM (1 + 1) Symbol State) (q : State) :
    tm.step (pairCfg (some q) ip tape helper x out) =
      (tm.tr q (pairCfg (some q) ip tape helper x out).inputSymbol
        (Fin.append (fun _ => tape x) fun _ => helper x)).apply
        (pairCfg (some q) ip tape helper x out) := by
  rw [MultiTapeTM.step_of_state rfl, workTapeSymbols_pairCfg]

end Pair

end Turing
