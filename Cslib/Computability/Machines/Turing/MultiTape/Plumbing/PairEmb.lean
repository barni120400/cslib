/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.HelperTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential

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
tapes and heads as they are. -/
theorem runsWithin_extendTapes_pairEmb {tm : MultiTapeTM (1 + 1) Symbol State} (i : Fin k)
    (c : Cfg k Symbol State input) (helpers : Fin k → ℤ → Option Symbol) {q : Option State}
    {ip : Fin (input.length + 2)} {tape helper : ℤ → Option Symbol} {x : ℤ} {out : List Symbol}
    {t : ℕ} {S : Fin k → Finset ℤ}
    (h : tm.RunsWithin (fun _ => S i)
      (pairCfg c.state c.inputPos (c.workTapes i) (helpers i) (c.workTapePos i) c.output)
      (pairCfg q ip tape helper x out) t)
    (hS : ∀ j, c.workTapePos j ∈ S j) :
    (tm.extendTapes (pairEmb i)).RunsWithin (Fin.append S S) (c.withHelpers helpers)
      (Cfg.withHelpers ⟨q, ip, Function.update c.workTapes i tape,
        Function.update c.workTapePos i x, out⟩ (Function.update helpers i helper)) t := by
  have h := runsWithin_extendTapes (pairEmb i) h (c.withHelpers helpers).workTapes
    (c.withHelpers helpers).workTapePos (T := Fin.append S S)
    (by simp [Fin.forall_fin_two, pairEmb_zero, pairEmb_one])
    fun l _ => Cfg.workTapePos_withHelpers_mem hS helpers l
  rw [pairCfg, pairCfg, embed_pairEmb, embed_pairEmb] at h
  simpa using h

/-- Replacing entry `i` by `g i`, in a tuple whose entries before `i` are those of `g`. -/
private lemma update_ite_lt {α : Type*} (f g : Fin k → α) (i : Fin k) :
    Function.update (fun j : Fin k => if j < i then g j else f j) i (g i) =
      fun j : Fin k => if (j : ℕ) < i + 1 then g j else f j := by
  funext j
  grind [Function.update_apply]

/-- **Running a machine on every pair in turn.** If a machine on one work tape with its helper tape
runs from pair `i` of a configuration to the pair `tapes' i`, `helpers' i` with heads on
`heads' i`, for every `i`, and leaves the input head and the output as they are, then the machine
placed on each pair in turn runs from the configuration to the configuration with these pairs. -/
theorem runsWithin_seqAll_pairEmb {σ : Type*} {tm : MultiTapeTM (1 + 1) Symbol State}
    (c : Cfg k Symbol σ input) (helpers tapes' helpers' : Fin k → ℤ → Option Symbol)
    (heads' : Fin k → ℤ) (t : Fin k → ℕ) {S : Fin k → Finset ℤ}
    (h : ∀ i, tm.RunsWithin (fun _ => S i)
      (pairCfg (some tm.q₀) c.inputPos (c.workTapes i) (helpers i) (c.workTapePos i) c.output)
      (pairCfg none c.inputPos (tapes' i) (helpers' i) (heads' i) c.output) (t i)) :
    (seqAll k fun i => tm.extendTapes (pairEmb i)).RunsWithin (Fin.append S S)
      ((c.withHelpers helpers).withState (some (seqAll k fun i => tm.extendTapes (pairEmb i)).q₀))
      (Cfg.withHelpers ⟨none, c.inputPos, tapes', heads', c.output⟩ helpers') (∑ i, t i + 1) := by
  -- the configuration in which the pairs before `j` are done
  let B (j : ℕ) : Cfg k Symbol Unit input :=
    ⟨none, c.inputPos, fun i => if (i : ℕ) < j then tapes' i else c.workTapes i,
      fun i => if (i : ℕ) < j then heads' i else c.workTapePos i, c.output⟩
  let H (j : ℕ) (i : Fin k) : ℤ → Option Symbol := if (i : ℕ) < j then helpers' i else helpers i
  have hB (j : ℕ) (i : Fin k) : (B j).workTapePos i ∈ S i := by
    have h₁ := (h i).workTapePos_mem_left 0
    have h₂ := (h i).workTapePos_mem_right 0
    simp only [B, pairCfg_workTapePos] at *
    split_ifs <;> assumption
  have hrun := runsWithin_seqAll (fun i => tm.extendTapes (pairEmb i))
    (fun j => (B j).withHelpers (H j)) t (S := Fin.append S S)
    (fun i => by
      have hi := runsWithin_extendTapes_pairEmb i ((B i).withState (some tm.q₀)) (H i)
        (by simpa [B, H, Cfg.withState] using h i) (hB i)
      simpa [B, H, update_ite_lt, Cfg.withHelpers, Cfg.withState] using hi)
    (Cfg.workTapePos_withHelpers_mem (hB 0) _)
  simpa [B, H, Cfg.withHelpers, Cfg.withState] using hrun

end Turing.MultiTapeTM
