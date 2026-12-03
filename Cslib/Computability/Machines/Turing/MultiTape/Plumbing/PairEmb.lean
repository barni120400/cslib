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
* `Turing.MultiTapeTM.restrict_pairEmb`: the part of a configuration with helper tapes on pair
  `i` is the pair of work tape `i` and helper tape `i`.
* `Turing.MultiTapeTM.embed_pairEmb`: a pair, placed on pair `i`, replaces work tape `i`, head `i`
  and helper tape `i`.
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

/-- **Pair `i` of a configuration.** The part of a configuration with helper tapes on work tape
`i` and helper tape `i` is the pair of that work tape and that helper tape. -/
@[simp]
theorem restrict_pairEmb (i : Fin k) (c : Cfg k Symbol State input)
    (helpers : Fin k → ℤ → Option Symbol) :
    restrict (pairEmb i) (c.withHelpers helpers) =
      pairCfg c.state c.inputPos (c.workTapes i) (helpers i) (c.workTapePos i) c.output := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext j <;> revert j <;>
    simp [Fin.forall_fin_two, pairEmb_zero, pairEmb_one, pairCfg, restrict]

/-- **A pair placed on pair `i`.** A pair, placed on pair `i` of a configuration with helper
tapes, replaces its work tape `i`, head `i` and helper tape `i`. -/
theorem embed_pairEmb (i : Fin k) (c : Cfg k Symbol State' input)
    (helpers : Fin k → ℤ → Option Symbol) (q : Option State) (ip : Fin (input.length + 2))
    (tape helper : ℤ → Option Symbol) (x : ℤ) (out : List Symbol) :
    embed (pairEmb i) (pairCfg q ip tape helper x out) (c.withHelpers helpers).workTapes
        (c.withHelpers helpers).workTapePos =
      Cfg.withHelpers ⟨q, ip, Function.update c.workTapes i tape,
        Function.update c.workTapePos i x, out⟩ (Function.update helpers i helper) := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> cases l using Fin.addCases with
    | _ j => by_cases hj : j = i <;> simp [embed, pairCfg, hj]

/-- Work tape `i` and helper tape `i` share their cells. -/
lemma subset_append_pairEmb (i : Fin k) (S : Fin k → Finset ℤ) (j : Fin (1 + 1)) :
    S i ⊆ Fin.append S S (pairEmb i j) := by
  revert j
  simp [Fin.forall_fin_two, pairEmb_zero, pairEmb_one]

end Turing.MultiTapeTM
