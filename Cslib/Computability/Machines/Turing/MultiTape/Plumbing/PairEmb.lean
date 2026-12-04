/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Foundations.Data.Fin.Tuple

/-!
# Placing a machine on one work tape and its helper tape

A machine on one work tape with its helper tape (see `Turing.Tapes.pair`) can be run on work tape
`i` and helper tape `i` of a machine with `k` work tapes and their helper tapes:
`tm.extendTapes (pairEmb i)`. The other tapes are left as they are.

## Main results

* `Turing.MultiTapeTM.pairEmb`: the embedding of the two tapes.
* `Turing.MultiTapeTM.pairEmb_injective` and `Turing.MultiTapeTM.exists_mem_range_pairEmb`: the
  pairs are disjoint, and they cover all tapes.
* `Turing.MultiTapeTM.append_pairEmb`: the entries of pair `i` in work tapes with helper tapes.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ}

/-- The embedding that places a work tape and its helper tape on work tape `i` and helper tape `i`
of `k` work tapes with helper tapes. -/
def pairEmb (i : Fin k) : Fin (1 + 1) ↪ Fin (k + k) :=
  (finSumFinEquiv.symm.toEmbedding.trans ((tapeEmb i).sumMap (tapeEmb i))).trans
    finSumFinEquiv.toEmbedding

lemma pairEmb_zero (i : Fin k) : pairEmb i 0 = Fin.castAdd k i :=
  rfl

lemma pairEmb_one (i : Fin k) : pairEmb i 1 = Fin.natAdd k i :=
  rfl

/-- Different pairs share no tape. -/
lemma pairEmb_injective : ∀ (i i' : Fin k) (a b : Fin (1 + 1)),
    pairEmb i a = pairEmb i' b → i = i' := by
  simp [Fin.forall_fin_two, pairEmb_zero, pairEmb_one, Fin.castAdd_ne_natAdd,
    (Fin.castAdd_ne_natAdd _ _).symm, -Fin.natAdd_eq_addNat]

/-- Every tape is in a pair. -/
lemma exists_mem_range_pairEmb (l : Fin (k + k)) : ∃ i, l ∈ Set.range (pairEmb i) := by
  cases l using Fin.addCases with
  | left i => exact ⟨i, 0, rfl⟩
  | right i => exact ⟨i, 1, rfl⟩

/-- The entries of pair `i` in a tuple of work tapes with helper tapes. -/
@[simp]
lemma append_pairEmb {α : Type*} (f g : Fin k → α) (i : Fin k) : ∀ a : Fin (1 + 1),
    Fin.append f g (pairEmb i a) = Fin.append (fun _ => f i) (fun _ => g i) a := by
  simp [Fin.forall_fin_two, pairEmb_zero, pairEmb_one, -Fin.natAdd_eq_addNat]

end Turing.MultiTapeTM
