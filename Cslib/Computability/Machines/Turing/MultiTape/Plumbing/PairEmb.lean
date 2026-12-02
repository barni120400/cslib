/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.HelperTapes

/-!
# Placing a machine on one work tape and its helper tape

A machine on one work tape with its helper tape (see `Turing.Cfg.withHelpers`) can be run on work
tape `i` and helper tape `i` of a machine with `k` work tapes and their helper tapes:
`tm.extendTapes (pairEmb i)`. The other tapes are left as they are.

## Main results

* `Turing.MultiTapeTM.pairEmb`: the embedding of the two tapes.
* `Turing.MultiTapeTM.embed_pairEmb`: a configuration of the two tapes, placed on pair `i`, is the
  configuration with helper tapes whose pair `i` is replaced.
* `Turing.MultiTapeTM.runsWithin_extendTapes_pairEmb`: a run of the machine on pair `i` of a
  configuration is a run of `tm.extendTapes (pairEmb i)`, with the other tapes left as they are.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State State' : Type*} {input : List Symbol}

/-- The embedding that places a work tape and its helper tape on work tape `i` and helper tape `i`
of `k` work tapes with helper tapes. -/
def pairEmb (i : Fin k) : Fin (1 + 1) ↪ Fin (k + k) :=
  (finSumFinEquiv.symm.toEmbedding.trans ((tapeEmb i).sumMap (tapeEmb i))).trans
    finSumFinEquiv.toEmbedding

lemma pairEmb_zero (i : Fin k) : pairEmb i 0 = Fin.castAdd k i :=
  rfl

lemma pairEmb_one (i : Fin k) : pairEmb i 1 = Fin.natAdd k i :=
  rfl

/-- Work tape `i` is the image of the work tape of the pair, and no other work tape is in it. -/
@[simp]
lemma partialInv_pairEmb_castAdd (i j : Fin k) :
    partialInv (pairEmb i) (Fin.castAdd k j) = if j = i then some 0 else none := by
  split_ifs with h
  · exact h ▸ partialInv_embed (pairEmb i) 0
  · exact partialInv_eq_none _ (by
      simp [Fin.exists_fin_two, pairEmb_zero, pairEmb_one, Ne.symm h,
        (Fin.castAdd_ne_natAdd _ _).symm, -Fin.natAdd_eq_addNat])

/-- Helper tape `i` is the image of the helper tape of the pair, and no other helper tape is in
it. The helper tape is written `j.addNat k`, as `simp` writes `Fin.natAdd k j`. -/
@[simp]
lemma partialInv_pairEmb_addNat (i j : Fin k) :
    partialInv (pairEmb i) (j.addNat k) = if j = i then some 1 else none := by
  rw [← Fin.natAdd_eq_addNat]
  split_ifs with h
  · exact h ▸ partialInv_embed (pairEmb i) 1
  · exact partialInv_eq_none _ (by
      simp [Fin.exists_fin_two, pairEmb_zero, pairEmb_one, Ne.symm h, Fin.castAdd_ne_natAdd,
        -Fin.natAdd_eq_addNat])

/-- **A pair placed on pair `i`.** A configuration of one work tape with its helper tape, placed
on pair `i` of a configuration with helper tapes, is that configuration with its work tape `i`,
head `i` and helper tape `i` replaced. -/
theorem embed_pairEmb (i : Fin k) (c₁ : Cfg 1 Symbol State input)
    (helper₁ : Fin 1 → ℤ → Option Symbol) (c : Cfg k Symbol State' input)
    (helpers : Fin k → ℤ → Option Symbol) :
    embed (pairEmb i) (c₁.withHelpers helper₁) (c.withHelpers helpers).workTapes
        (c.withHelpers helpers).workTapePos =
      Cfg.withHelpers
        ⟨c₁.state, c₁.inputPos, Function.update c.workTapes i (c₁.workTapes 0),
          Function.update c.workTapePos i (c₁.workTapePos 0), c₁.output⟩
        (Function.update helpers i (helper₁ 0)) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> cases l using Fin.addCases with
    | _ j => by_cases hj : j = i <;> simp [embed, hj]

/-- **Running a machine on pair `i`.** A run of a machine on one work tape with its helper tape,
started on work tape `i` and helper tape `i` of a configuration with helper tapes, is a run of
`tm.extendTapes (pairEmb i)` from that configuration. It replaces pair `i` and leaves the other
tapes and heads as they are. A run of `t` steps keeps the heads of pair `i` within `t` cells of the
cell they start on. -/
theorem runsWithin_extendTapes_pairEmb {tm : MultiTapeTM (1 + 1) Symbol State} (i : Fin k)
    (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol)
    {c₁ : Cfg 1 Symbol State input} {helper₁ : Fin 1 → ℤ → Option Symbol} {t : ℕ}
    {S : Fin k → Finset ℤ}
    (h : tm.Runs
      (Cfg.withHelpers ⟨c.state, c.inputPos, fun _ => c.workTapes i, fun _ => c.workTapePos i,
        c.output⟩ fun _ => helpers i) (c₁.withHelpers helper₁) t)
    (hS : ∀ j, c.workTapePos j ∈ S j)
    (hi : Finset.Icc (c.workTapePos i - t) (c.workTapePos i + t) ⊆ S i) :
    (tm.extendTapes (pairEmb i)).RunsWithin (Fin.append S S) (c.withHelpers helpers)
      (Cfg.withHelpers
        ⟨c₁.state, c₁.inputPos, Function.update c.workTapes i (c₁.workTapes 0),
          Function.update c.workTapePos i (c₁.workTapePos 0), c₁.output⟩
        (Function.update helpers i (helper₁ 0))) t := by
  have h := runsWithin_extendTapes (pairEmb i) h.runsWithin (c.withHelpers helpers).workTapes
    (c.withHelpers helpers).workTapePos (T := Fin.append S S)
    (by simpa [Fin.forall_fin_two, pairEmb_zero, pairEmb_one] using hi)
    fun l _ => Cfg.workTapePos_withHelpers_mem hS helpers l
  rw [embed_pairEmb, embed_pairEmb] at h
  simpa using h

end Turing.MultiTapeTM
