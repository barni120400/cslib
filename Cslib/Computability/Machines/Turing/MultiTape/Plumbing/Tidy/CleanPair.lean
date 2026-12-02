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
* `Turing.MultiTapeTM.runsWithin_walkOver_clean`: the run of the walk that cleans the marked cells.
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

open WalkOver

open scoped Classical in
/-- Erasing `mark` on cell `x` of a helper tape that marks `V` leaves it marking `V` without `x`.
Cell `0` keeps its symbol, which is not `mark`. -/
lemma markedTape_erase (hmo : mark ≠ origin) (V : Finset ℤ) (x : ℤ) :
    (if markedTape mark origin V x = some mark then
        Function.update (markedTape mark origin V) x none
      else markedTape mark origin V) = markedTape mark origin (V.erase x) := by
  funext z
  by_cases hx : x = 0 <;> by_cases hz : z = x <;> by_cases hV : x ∈ V <;>
    simp [markedTape, hx, hz, hV, hmo.symm] <;> grind

/-- **The cleaning walk.** Started on cell `x` with the helper tape marking the cells `l, …, x`,
outside of which the work tape is blank, `walkOver (-1) true (some mark)` walks left to cell
`l - 1`. It blanks the work tape and leaves only the symbol on cell `0` of the helper tape. -/
theorem runsWithin_walkOver_clean (hmo : mark ≠ origin) (ip : Fin (input.length + 2))
    (tape : ℤ → Option Symbol) (out : List Symbol) {l x : ℤ} (hl : l ≤ 0) (hx : l - 1 ≤ x)
    {S : Finset ℤ} (hS : Finset.Icc (l - 1) x ⊆ S)
    (htape : ∀ z, tape z ≠ none → z ∈ Finset.Icc l x) :
    (walkOver (-1) true (some mark)).RunsWithin (Fin.append (fun _ => S) fun _ => S)
      (Cfg.withHelpers ⟨some (), ip, fun _ => tape, fun _ => x, out⟩ fun _ =>
        markedTape mark origin (Finset.Icc l x))
      (Cfg.withHelpers ⟨none, ip, fun _ _ => none, fun _ => l - 1, out⟩ fun _ =>
        markedTape mark origin ∅) ((x - (l - 1)).toNat + 1) := by
  have hpos (q : Option Unit) (tape helper : ℤ → Option Symbol) {z : ℤ}
      (hz : z ∈ Finset.Icc (l - 1) x) :=
    Cfg.workTapePos_withHelpers_mem (S := fun _ => S)
      (c := (⟨q, ip, fun _ => tape, fun _ => z, out⟩ : Cfg 1 Symbol Unit input))
      (fun _ => hS hz) fun _ => helper
  induction hn : (x - (l - 1)).toNat generalizing x tape with
  | zero =>
    obtain rfl : x = l - 1 := by lia
    obtain rfl : tape = fun _ => none := funext fun z => by
      by_contra h
      simpa using htape z h
    rw [Finset.Icc_eq_empty (by lia)]
    exact .single (step_iff.mpr (step_stop (by simp [isSome_markedTape]; lia)))
      (hpos _ _ _ (by simp)) (hpos _ _ _ (by simp))
  | succ n ih =>
    have h := ih (x := x + (-1 : SignType)) (Function.update tape x none) (by simp; lia)
      (fun z hz => hS (by simp at hz ⊢; lia))
      (fun z hz => by
        have := htape z (by grind [Function.update_apply])
        simp at this ⊢
        grind [Function.update_apply])
      (fun q t h z hz => hpos q t h (by simp at hz ⊢; lia)) (by simp; lia)
    refine .head (step_iff.mpr ?_) (hpos _ _ _ (by simp; lia)) h
    rw [step_move (by simp [isSome_markedTape]; lia)]
    simp only [Option.elim_some, markedTape_erase hmo]
    rw [show (Finset.Icc l x).erase x = Finset.Icc l (x + ((-1 : SignType) : ℤ)) by
      ext z
      simp
      lia]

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
  simp only [Finset.mem_Icc] at h0 hx
  -- 1. right over the marked cells, to the first cell after them
  have h₁ := runsWithin_walkOver_right true ip tape (markedTape mark origin (Finset.Icc l r)) out
    (x := x) (y := r + 1) (S := Finset.Icc (l - 1) (r + 1)) (by lia)
    (fun z hz => by simp [isSome_markedTape] at hz ⊢; lia) (by simp [isSome_markedTape]; lia)
    (Finset.Icc_subset_Icc (by lia) le_rfl)
  -- 2. back onto the last marked cell
  have h₂ := runsWithin_walkOver_left false ip tape (markedTape mark origin (Finset.Icc l r)) out
    (x := r + 1) (y := r) (S := Finset.Icc (l - 1) (r + 1)) (by lia)
    (fun z hz => by simp [isSome_markedTape] at hz ⊢; lia) (by simp [isSome_markedTape]; lia)
    (Finset.Icc_subset_Icc (by lia) le_rfl)
  -- 3. left over the marked cells, cleaning them: only the symbol on cell `0` is left
  have h₃ := runsWithin_walkOver_clean hmo ip tape out (l := l) (x := r)
    (S := Finset.Icc (l - 1) (r + 1)) (by lia) (by lia) (Finset.Icc_subset_Icc le_rfl (by lia))
    htape
  -- 4. right over the blank cells, to cell `0`
  have h₄ := runsWithin_walkOver_right false ip (fun _ => none) (markedTape mark origin ∅) out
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
