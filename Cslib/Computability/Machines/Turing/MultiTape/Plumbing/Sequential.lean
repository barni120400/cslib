/-
Copyright (c) 2026 Christian Reitwiessner and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Sum
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sequential composition of machines on shared tapes

`seq tm₀ tm₁` behaves like `tm₀` until `tm₀` would halt, at which point it continues as `tm₁`,
started in its initial state on the tapes as `tm₀` left them. The state space is
`State₀ ⊕ State₁`, and the *halting transition* of the first phase is mapped to the initial state
of the second, so the handoff costs no extra step.

At the specification level this is `transformsTapes_seq`: transformations compose, with the time
bounds adding. The postcondition of `TransformsTapes` is what makes the proof direct:
the first machine halts on `Tapes.words`, which are exactly starting tapes for the second.

## Main results

* `Turing.MultiTapeTM.seq`: the composed machine.
* `Turing.MultiTapeTM.TransformsWithinCells.seq`: transformations of tapes compose, and their
  times add up.
* `Turing.MultiTapeTM.transformsTapes_seq`: the same for `TransformsTapes`, when the postcondition
  of the first machine implies the precondition of the second.
* `Turing.MultiTapeTM.seqAll`: a family of machines run one after the other, and
  `Turing.MultiTapeTM.transformsWithinCells_seqAll_extendTapes`: the transformation of one machine
  placed on each of several disjoint groups of tapes in turn.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State₀ State₁ : Type*} {input : List Symbol}

namespace MultiTapeTM

/-- The sequential composition of `tm₀` and `tm₁`: it behaves like `tm₀` until `tm₀` would halt,
at which point it switches to the initial state of `tm₁` and behaves like `tm₁`. The switch is
folded into the halting transition of `tm₀`, so it costs no step. -/
noncomputable abbrev seq (tm₀ : MultiTapeTM k Symbol State₀) (tm₁ : MultiTapeTM k Symbol State₁) :
    MultiTapeTM k Symbol (State₀ ⊕ State₁) :=
  combine tm₀ tm₁ (handOver tm₁.q₀) (Option.map .inr) (.inl tm₀.q₀)

variable {tm₀ : MultiTapeTM k Symbol State₀} {tm₁ : MultiTapeTM k Symbol State₁}

/-- **Sequential composition of runs.** If `tm₀` transforms `d` into `d'` and `tm₁` transforms
`d'` into `d''`, both within `cells`, then `seq tm₀ tm₁` transforms `d` into `d''` within `cells`,
with the time bounds adding. -/
theorem TransformsWithinCells.seq {d d' d'' : Tapes k Symbol input} {t₀ t₁ : ℕ}
    {cells : Fin k → Finset ℤ} (h₀ : tm₀.TransformsWithinCells d d' t₀ cells)
    (h₁ : tm₁.TransformsWithinCells d' d'' t₁ cells) :
    (tm₀.seq tm₁).TransformsWithinCells d d'' (t₀ + t₁) cells :=
  (h₀.mapRefl (combineLeftHom (handOver_some _)) fun _ h => h).trans
    (h₁.map combineRightHom fun _ h => h)

/-- **Sequential composition of transformations.** If the postcondition of the first
transformation implies the precondition of the second, the composed machine performs the two
transformations one after the other, with the time bounds adding and the emitted words
concatenating. -/
theorem transformsTapes_seq
    {P₀ P₁ : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q₀ Q₁ : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop}
    {t₀ t₁ : ℕ} {cells : Fin k → Finset ℤ}
    (h₀ : TransformsTapes tm₀ P₀ Q₀ t₀ cells) (h₁ : TransformsTapes tm₁ P₁ Q₁ t₁ cells)
    (hmid : ∀ input ws ws' e, P₀ input ws → Q₀ input ws ws' e → P₁ input ws') :
    TransformsTapes (tm₀.seq tm₁) P₀
      (fun input ws ws'' e => ∃ ws' e₀ e₁, Q₀ input ws ws' e₀ ∧ Q₁ input ws' ws'' e₁ ∧
        e = e₀ ++ e₁)
      (t₀ + t₁) cells := by
  intro input ws out hP₀
  obtain ⟨ws', e₀, hQ₀, r₀⟩ := h₀ input ws out hP₀
  obtain ⟨ws'', e₁, hQ₁, r₁⟩ := h₁ input ws' (out ++ e₀) (hmid input ws ws' e₀ hP₀ hQ₀)
  exact ⟨ws'', e₀ ++ e₁, ⟨ws', e₀, e₁, hQ₀, hQ₁, rfl⟩, List.append_assoc out e₀ e₁ ▸ r₀.seq r₁⟩

section SeqAll

universe u

variable {State : Type u}

/-- The states of `seqAll n m`: the states of each of its `n` machines, and one state for the
machine that does nothing when `n = 0`. -/
def SeqAllState (State : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => SeqAllState State n ⊕ State

instance SeqAllState.finite [Finite State] (n : ℕ) : Finite (SeqAllState State n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ n ih =>
    have := ih
    exact inferInstanceAs (Finite (SeqAllState State n ⊕ State))

/-- The machines `m 0, …, m (n - 1)` run one after the other on shared tapes, each started where
the previous one halted. With no machine at all it halts in one step and changes nothing. -/
noncomputable def seqAll : (n : ℕ) → (Fin n → MultiTapeTM k Symbol State) →
    MultiTapeTM k Symbol (SeqAllState State n)
  | 0, _ => ofTr PUnit.unit fun _ _ _ => ⟨0, fun _ => (none, 0), none, none⟩
  | n + 1, m => (seqAll n fun i => m i.castSucc).seq (m (Fin.last n))

open scoped Classical in
/-- **A machine on each of several disjoint groups of tapes in turn.** If `tm` transforms each
group of tapes of `D` into that group of `D'`, and `D'` is `D` on the remaining tapes, then the
machines `tm.extendTapes (e i)` run in turn transform `D` into `D'`. The times add. -/
theorem transformsWithinCells_seqAll_extendTapes {n j : ℕ} {tm : MultiTapeTM j Symbol State}
    (e : Fin n → Fin j ↪ Fin k) (he : ∀ i i' a b, e i a = e i' b → i = i')
    {D D' : Tapes k Symbol input} {cells : Fin k → Finset ℤ} (t : Fin n → ℕ)
    (h : ∀ i, tm.TransformsWithinCells (D.restrict (e i)) (D'.restrict (e i)) (t i)
      fun a => cells (e i a))
    (hin : D'.inputPos = D.inputPos) (hout : D'.output = D.output)
    (hD : ∀ l, (∀ i, l ∉ Set.range (e i)) →
      D'.workTapes l = D.workTapes l ∧ D'.workTapePos l = D.workTapePos l)
    (hcells : ∀ l, D.workTapePos l ∈ cells l) :
    (seqAll n fun i => tm.extendTapes (e i)).TransformsWithinCells D D' (∑ i, t i + 1) cells := by
  induction n generalizing D' with
  | zero =>
    obtain rfl : D' = D :=
      Tapes.ext hin (funext fun l => (hD l nofun).1) (funext fun l => (hD l nofun).2) hout
    refine TransformsWithinCells.mono (.single ?_ hcells hcells) (by lia) le_rfl
    simp only [Set.mem_ofPred_eq, MultiTapeNTM.Step, seqAll, ofTr, Tapes.cfg_state, exists_eq_left']
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [Action.apply]
  | succ n ih =>
    -- the tapes when all groups but the last are done
    let M : Tapes k Symbol input := ⟨D.inputPos,
      fun l => if l ∈ Set.range (e (Fin.last n)) then D.workTapes l else D'.workTapes l,
      fun l => if l ∈ Set.range (e (Fin.last n)) then D.workTapePos l else D'.workTapePos l,
      D.output⟩
    have hne (i : Fin n) (a : Fin j) : e i.castSucc a ∉ Set.range (e (Fin.last n)) :=
      fun ⟨b, hb⟩ => (Fin.castSucc_lt_last i).ne' (he _ _ _ _ hb)
    have hM (i : Fin n) : M.restrict (e i.castSucc) = D'.restrict (e i.castSucc) :=
      Tapes.ext hin.symm (funext fun a => ite_eq_right (hne i a))
        (funext fun a => ite_eq_right (hne i a)) hout.symm
    have h₀ := ih (fun i => e i.castSucc)
      (fun _ _ _ _ hab => Fin.castSucc_injective _ (he _ _ _ _ hab)) (D' := M)
      (fun i => t i.castSucc) (fun i => hM i ▸ h i.castSucc) rfl rfl
      fun l hl => by
        by_cases hl' : l ∈ Set.range (e (Fin.last n))
        · simp [M, hl']
        · simpa [M, hl'] using hD l (Fin.lastCases hl' hl)
    have h₁ := TransformsWithinCells.extendTapes (e (Fin.last n)) (D := M) (D' := D')
      (cells := cells)
      (by
        rw [show M.restrict (e (Fin.last n)) = D.restrict (e (Fin.last n)) from Tapes.ext rfl
          (funext fun a => ite_eq_left ⟨a, rfl⟩) (funext fun a => ite_eq_left ⟨a, rfl⟩) rfl]
        exact h (Fin.last n))
      (fun l hl => ⟨(ite_eq_right hl).symm, (ite_eq_right hl).symm⟩)
      fun l _ => h₀.last_mem l
    exact (h₀.seq h₁).mono (by rw [Fin.sum_univ_castSucc]; lia) le_rfl

end SeqAll

end MultiTapeTM

end Turing
