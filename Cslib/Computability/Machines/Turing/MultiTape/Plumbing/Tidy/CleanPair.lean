/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WalkOver
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Track

/-!
# Cleaning a work tape with the help of its helper tape

`cleanPair mark` is a machine on one work tape with its helper tape. It expects what
`Turing.MultiTapeTM.track` leaves: the helper tape marks an interval of cells that contains
cell `0`, the head and every non-blank cell of the work tape. It blanks both tapes and returns
the heads to cell `0`, in five steps:

1. `walkOver 1 true` walks right over the marked cells, to the first cell after them.
2. `walkOver (-1) false` steps back onto the last marked cell.
3. `walkOver (-1) true (some mark)` walks left over the marked cells and cleans them. It keeps the
   symbol on cell `0`, which is not `mark`.
4. `walkOver 1 false` walks right over the blank cells, to cell `0`.
5. `markHeads 1 none` erases the symbol on cell `0`.

## Main results

* `Turing.MultiTapeTM.cleanPair`: the machine.
* `Turing.MultiTapeTM.runsWithin_cleanPair`: its run from a marked interval to blank tapes.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol} {mark origin : Symbol}

/-- The machine that cleans a work tape and its helper tape, when the helper tape marks an interval
of cells that contains cell `0`, the head and every non-blank cell of the work tape. -/
noncomputable def cleanPair (mark : Symbol) :
    MultiTapeTM (1 + 1) Symbol ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) :=
  ((((walkOver 1 true).seq (walkOver (-1) false)).seq (walkOver (-1) true (some mark))).seq
    (walkOver 1 false)).seq (markHeads 1 none)

open scoped Classical in
/-- Erasing `mark` on the cells `W` of a helper tape that marks `V` leaves it marking `V \ W`.
Cell `0` keeps its symbol, which is not `mark`. -/
lemma piecewise_markedTape (hmo : mark ≠ origin) (V W : Finset ℤ) :
    W.piecewise (fun z => if markedTape mark origin V z = some mark then none
      else markedTape mark origin V z) (markedTape mark origin V) =
      markedTape mark origin (V \ W) := by
  funext z
  by_cases hz : z ∈ W
  · rw [Finset.piecewise_eq_of_mem _ _ _ hz]
    by_cases h0 : z = 0 <;> by_cases hV : z ∈ V <;> simp [markedTape, hz, h0, hV, hmo.symm]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hz]
    by_cases h0 : z = 0 <;> by_cases hV : z ∈ V <;> simp [markedTape, hz, h0, hV]

/-- **The run of `cleanPair`.** Started with the helper tape marking the cells `l, …, r`, which
contain cell `0`, the head and every non-blank cell of the work tape, the machine halts with both
tapes blank and the heads on cell `0`. It takes at most three steps per marked cell and six more,
and its heads stay within `l - 1, …, r + 1`. -/
theorem runsWithin_cleanPair (hmo : mark ≠ origin) (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (x : ℤ) (out : List Symbol) {l r : ℤ} (h0 : 0 ∈ Finset.Icc l r)
    (hx : x ∈ Finset.Icc l r) (htape : ∀ z, tape z ≠ none → z ∈ Finset.Icc l r) :
    (cleanPair mark).RunsWithin
      (Fin.append (fun _ => Finset.Icc (l - 1) (r + 1)) fun _ => Finset.Icc (l - 1) (r + 1))
      (Cfg.withHelpers ⟨some (cleanPair mark).q₀, ip, fun _ => tape, fun _ => x, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l r))
      (Cfg.withHelpers ⟨none, ip, fun _ _ => none, fun _ => 0, out⟩ fun _ _ => none)
      (3 * (Finset.Icc l r).card + 6) := by
  simp only [Finset.mem_Icc] at h0 hx htape
  -- 1. right over the marked cells, to the first cell after them
  have h₁ := runsWithin_walkOver_right true none ip tape (markedTape mark origin (Finset.Icc l r))
    out (x := x) (y := r + 1) (S := Finset.Icc (l - 1) (r + 1)) (by lia)
    (fun z hz => by simp [isSome_markedTape] at hz ⊢; lia) (by simp [isSome_markedTape]; lia)
    (Finset.Icc_subset_Icc (by lia) le_rfl)
  -- 2. back onto the last marked cell
  have h₂ := runsWithin_walkOver_left false none ip tape (markedTape mark origin (Finset.Icc l r))
    out (x := r + 1) (y := r) (S := Finset.Icc (l - 1) (r + 1)) (by lia)
    (fun z hz => by simp [isSome_markedTape] at hz ⊢; lia) (by simp [isSome_markedTape]; lia)
    (Finset.Icc_subset_Icc (by lia) le_rfl)
  -- 3. left over the marked cells, cleaning them: only the symbol on cell `0` is left
  have h₃ := runsWithin_walkOver_left true (some mark) ip tape
    (markedTape mark origin (Finset.Icc l r)) out (x := r) (y := l - 1)
    (S := Finset.Icc (l - 1) (r + 1)) (by lia)
    (fun z hz => by simp [isSome_markedTape] at hz ⊢; lia) (by simp [isSome_markedTape]; lia)
    (Finset.Icc_subset_Icc le_rfl (by lia))
  have hblank : (Finset.Ioc (l - 1) r).piecewise (fun _ => none) tape = fun _ => none := by
    funext z
    by_cases hz : z ∈ Finset.Ioc (l - 1) r
    · simp [hz]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hz]
      by_contra hne
      exact hz (Finset.mem_Ioc.mpr (by have := htape z hne; lia))
  have hsdiff : Finset.Icc l r \ Finset.Ioc (l - 1) r = ∅ := by
    ext z
    simp
    lia
  simp only [Option.elim_some, piecewise_markedTape hmo, hblank, hsdiff] at h₃
  -- 4. right over the blank cells, to cell `0`
  have h₄ := runsWithin_walkOver_right false none ip (fun _ => none) (markedTape mark origin ∅) out
    (x := l - 1) (y := 0) (S := Finset.Icc (l - 1) (r + 1)) (by lia)
    (fun z hz => by simp [isSome_markedTape] at hz ⊢; lia) (by simp [isSome_markedTape])
    (Finset.Icc_subset_Icc le_rfl (by lia))
  -- 5. erase the symbol on cell `0`
  have h₅ := runsWithin_markHeads (none : Option Symbol)
    (⟨none, ip, fun _ _ => none, fun _ => 0, out⟩ : Cfg 1 Symbol Unit input)
    (fun _ => markedTape mark origin ∅) (S := fun _ => Finset.Icc (l - 1) (r + 1))
    (fun _ => Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
  have horigin : markCell none (markedTape mark origin ∅) 0 = fun _ => none := by
    funext z
    by_cases hz : z = 0 <;> simp [markCell, markedTape, hz]
  simp only [horigin] at h₅
  exact (runsWithin_seq (runsWithin_seq (runsWithin_seq (runsWithin_seq h₁ rfl h₂) rfl h₃) rfl h₄)
    rfl h₅).mono (fun _ => subset_rfl) (by rw [Int.card_Icc]; lia)

end Turing.MultiTapeTM
