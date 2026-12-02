/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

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
* `Turing.MultiTapeTM.runsWithin_extendTapes_pairEmb`: a run of the machine on the two tapes is a
  run of `tm.extendTapes (pairEmb i)` on pair `i`, with the other tapes left as they are.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State State' : Type*} {input : List Symbol}

/-- The embedding that places a work tape and its helper tape on work tape `i` and helper tape `i`
of `k` work tapes with helper tapes. -/
def pairEmb (i : Fin k) : Fin (1 + 1) ↪ Fin (k + k) where
  toFun := Fin.append (fun _ => Fin.castAdd k i) fun _ => Fin.natAdd k i
  inj' a b h := by
    cases a using Fin.addCases with
    | left a =>
      cases b using Fin.addCases with
      | left b => rw [Subsingleton.elim a b]
      | right b =>
        exact absurd ((Fin.append_left _ _ a).symm.trans (h.trans (Fin.append_right _ _ b)))
          (Fin.castAdd_ne_natAdd i i)
    | right a =>
      cases b using Fin.addCases with
      | left b =>
        exact absurd ((Fin.append_left _ _ b).symm.trans (h.symm.trans (Fin.append_right _ _ a)))
          (Fin.castAdd_ne_natAdd i i)
      | right b => rw [Subsingleton.elim a b]

lemma pairEmb_castAdd (i : Fin k) (a : Fin 1) : pairEmb i (Fin.castAdd 1 a) = Fin.castAdd k i :=
  Fin.append_left (fun _ => Fin.castAdd k i) (fun _ => Fin.natAdd k i) a

lemma pairEmb_natAdd (i : Fin k) (a : Fin 1) : pairEmb i (Fin.natAdd 1 a) = Fin.natAdd k i :=
  Fin.append_right (fun _ => Fin.castAdd k i) (fun _ => Fin.natAdd k i) a

/-- A work tape other than tape `i` is not in the pair `i`. -/
lemma castAdd_notMem_range_pairEmb {i j : Fin k} (h : j ≠ i) :
    Fin.castAdd k j ∉ Set.range (pairEmb i) := by
  rintro ⟨a, ha⟩
  cases a using Fin.addCases with
  | left a => exact h (Fin.castAdd_injective k k ((pairEmb_castAdd i a).symm.trans ha).symm)
  | right a => exact Fin.castAdd_ne_natAdd j i ((pairEmb_natAdd i a).symm.trans ha).symm

/-- A helper tape other than helper tape `i` is not in the pair `i`. -/
lemma natAdd_notMem_range_pairEmb {i j : Fin k} (h : j ≠ i) :
    Fin.natAdd k j ∉ Set.range (pairEmb i) := by
  rintro ⟨a, ha⟩
  cases a using Fin.addCases with
  | left a => exact Fin.castAdd_ne_natAdd i j ((pairEmb_castAdd i a).symm.trans ha)
  | right a => exact h (Fin.natAdd_injective k k ((pairEmb_natAdd i a).symm.trans ha).symm)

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
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext l
    simp only [Cfg.withHelpers_workTapes]
    cases l using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      by_cases hj : j = i
      · subst hj
        rw [← pairEmb_castAdd j 0, embed_workTapes_embed, Cfg.withHelpers_workTapes,
          Fin.append_left, Function.update_self]
      · rw [embed_workTapes_of_notMem_range _ _ _ _ (castAdd_notMem_range_pairEmb hj),
          Fin.append_left, Function.update_of_ne hj]
    | right j =>
      rw [Fin.append_right]
      by_cases hj : j = i
      · subst hj
        rw [← pairEmb_natAdd j 0, embed_workTapes_embed, Cfg.withHelpers_workTapes,
          Fin.append_right, Function.update_self]
      · rw [embed_workTapes_of_notMem_range _ _ _ _ (natAdd_notMem_range_pairEmb hj),
          Fin.append_right, Function.update_of_ne hj]
  · funext l
    simp only [Cfg.withHelpers_workTapePos]
    cases l using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      by_cases hj : j = i
      · subst hj
        rw [← pairEmb_castAdd j 0, embed_workTapePos_embed, Cfg.withHelpers_workTapePos,
          Fin.append_left, Function.update_self]
      · rw [embed_workTapePos_of_notMem_range _ _ _ _ (castAdd_notMem_range_pairEmb hj),
          Fin.append_left, Function.update_of_ne hj]
    | right j =>
      rw [Fin.append_right]
      by_cases hj : j = i
      · subst hj
        rw [← pairEmb_natAdd j 0, embed_workTapePos_embed, Cfg.withHelpers_workTapePos,
          Fin.append_right, Function.update_self]
      · rw [embed_workTapePos_of_notMem_range _ _ _ _ (natAdd_notMem_range_pairEmb hj),
          Fin.append_right, Function.update_of_ne hj]

/-- **Running a machine on pair `i`.** A run of a machine on one work tape with its helper tape is
a run of `tm.extendTapes (pairEmb i)` on work tape `i` and helper tape `i` of a configuration with
helper tapes. The other tapes and heads are left as they are. -/
theorem runsWithin_extendTapes_pairEmb {tm : MultiTapeTM (1 + 1) Symbol State} (i : Fin k)
    {S₁ : Finset ℤ} {c₁ c₁' : Cfg 1 Symbol State input}
    {helper₁ helper₁' : Fin 1 → ℤ → Option Symbol} {t : ℕ}
    (h : tm.RunsWithin (Fin.append (fun _ => S₁) fun _ => S₁) (c₁.withHelpers helper₁)
      (c₁'.withHelpers helper₁') t)
    (c : Cfg k Symbol State' input) (helpers : Fin k → ℤ → Option Symbol) {S : Fin k → Finset ℤ}
    (hS : ∀ j, c.workTapePos j ∈ S j) (hi : S₁ ⊆ S i) :
    (tm.extendTapes (pairEmb i)).RunsWithin (Fin.append S S)
      (Cfg.withHelpers
        ⟨c₁.state, c₁.inputPos, Function.update c.workTapes i (c₁.workTapes 0),
          Function.update c.workTapePos i (c₁.workTapePos 0), c₁.output⟩
        (Function.update helpers i (helper₁ 0)))
      (Cfg.withHelpers
        ⟨c₁'.state, c₁'.inputPos, Function.update c.workTapes i (c₁'.workTapes 0),
          Function.update c.workTapePos i (c₁'.workTapePos 0), c₁'.output⟩
        (Function.update helpers i (helper₁' 0))) t := by
  have h := h.map (embedHom tm (pairEmb i) (c.withHelpers helpers).workTapes
    (c.withHelpers helpers).workTapePos) (T := Fin.append S S) fun d hd l => by
      rw [embedHom_apply]
      simp only [Cfg.withHelpers_workTapePos]
      cases l using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        by_cases hj : j = i
        · subst hj
          rw [← pairEmb_castAdd j 0, embed_workTapePos_embed]
          have hd := hd (Fin.castAdd 1 0)
          rw [Fin.append_left] at hd
          exact hi hd
        · rw [embed_workTapePos_of_notMem_range _ _ _ _ (castAdd_notMem_range_pairEmb hj),
            Fin.append_left]
          exact hS j
      | right j =>
        rw [Fin.append_right]
        by_cases hj : j = i
        · subst hj
          rw [← pairEmb_natAdd j 0, embed_workTapePos_embed]
          have hd := hd (Fin.natAdd 1 0)
          rw [Fin.append_right] at hd
          exact hi hd
        · rw [embed_workTapePos_of_notMem_range _ _ _ _ (natAdd_notMem_range_pairEmb hj),
            Fin.append_right]
          exact hS j
  rwa [embedHom_apply, embedHom_apply, embed_pairEmb, embed_pairEmb] at h

end Turing.MultiTapeTM
