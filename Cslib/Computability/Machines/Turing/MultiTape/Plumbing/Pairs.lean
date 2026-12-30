/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
public import Cslib.Foundations.Data.Fin.Tuple

/-!
# Pairs of work tapes

A machine with `k + k` work tapes groups them into `k` pairs: the work tape `Fin.castAdd k i` and
its helper tape `Fin.natAdd k i`, whose heads move together. A helper cell is *marked* if it holds
a symbol and *blank* otherwise. Two machines act on all pairs at once.

## Main definitions

* `Turing.MultiTapeTM.markAndMove`: one step, which writes on the helper cell under each head and
  moves every pair.
* `Turing.MultiTapeTM.walkOver`: every pair moves in one direction over the marked cells, or over
  the blank cells, and stops on the first cell of the other kind.

## Main results

* `Turing.MultiTapeTM.exists_runPath_markAndMove`: the run of `markAndMove`.
* `Turing.MultiTapeTM.exists_runPath_walkOver`: the run of `walkOver`, and
  `Turing.MultiTapeTM.exists_runPath_walkOver_none` for a walk that does not erase.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol : Type*} {input : List Symbol}

/-- **Mark and move.** One step: write `s` on the helper cell under each head, move every pair by
`d` and halt. A helper cell that already holds a symbol keeps it, and `s = none` erases the
cell. -/
def markAndMove (s : Option Symbol) (d : SignType) : MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ work =>
    ⟨0, Fin.append (fun _ => (none, d)) fun i => (some (s.map (work (Fin.natAdd k i)).getD), d),
      none, none⟩

/-- **Walk over.** Every pair moves in direction `d` as long as the helper cell under its head is
marked (`marked = true`), or as long as it is blank (`marked = false`). A pair that has reached a
cell of the other kind waits there, and the machine halts once every pair has.

With `erase = some s`, a pair also blanks the cells it leaves: every work cell, and the helper
cells that hold `s`. -/
def walkOver [DecidableEq Symbol] (d : SignType) (marked : Bool) (erase : Option Symbol := none) :
    MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ work =>
    let go i := (work (Fin.natAdd k i)).isSome == marked
    ⟨0, Fin.append (fun i => if go i then (erase.map fun _ => none, d) else (none, 0))
        fun i => if go i then (if work (Fin.natAdd k i) = erase then some none else none, d)
          else (none, 0),
      none, if ∀ i, go i = false then none else some ()⟩

variable {ip : Fin (input.length + 2)} {tapes helpers tapes' helpers' : Fin k → ℤ → Option Symbol}
  {heads heads' : Fin k → ℤ} {out : List Symbol} {S : Fin k → Finset ℤ} {s erase : Option Symbol}
  {d : SignType} {marked : Bool} {n : ℕ}

/-- Both heads of every pair are in `S` exactly when the position of every pair is. -/
lemma forall_append_mem_append :
    (∀ j, Fin.append heads heads j ∈ Fin.append S S j) ↔ ∀ i, heads i ∈ S i :=
  ⟨fun h i => by simpa using h (Fin.castAdd k i),
    fun h => Fin.addCases (by simpa using h) (by simpa using h)⟩

/-- The step of `markAndMove`. -/
lemma step_markAndMove :
    (markAndMove s d).step ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ =
      ⟨none, ip, Fin.append tapes fun i =>
          Function.update (helpers i) (heads i) (s.map (helpers i (heads i)).getD),
        Fin.append (fun i => heads i + d) fun i => heads i + d, out⟩ := by
  rw [step_of_state rfl]
  simp only [markAndMove, tr_ofTr]
  refine Cfg.ext rfl (by simp [Action.apply]) (funext fun j => ?_) (funext fun j => ?_)
    (by simp [Action.apply]) <;>
    cases j using Fin.addCases <;> simp [Action.apply, Cfg.workTapeSymbols]

/-- **The run of `markAndMove`.** In one step, the helper cell under each head gets `s`, unless it
holds a symbol and `s` is one, and every pair moves by `d`. The tapes `helpers'` and the positions
`heads'` are what this leaves. -/
theorem exists_runPath_markAndMove (s : Option Symbol) (d : SignType)
    (hhelpers : ∀ i,
      Function.update (helpers i) (heads i) (s.map (helpers i (heads i)).getD) = helpers' i)
    (hheads : ∀ i, heads i + d = heads' i) (hS : ∀ i, heads i ∈ S i) (hS' : ∀ i, heads' i ∈ S i) :
    ∃ p : (markAndMove s d).RunPath input,
      p.head = ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ ∧
      p.last = ⟨none, ip, Fin.append tapes helpers', Fin.append heads' heads', out⟩ ∧
      p.length ≤ 1 ∧ ∀ c ∈ p, ∀ j, c.workTapePos j ∈ Fin.append S S j := by
  obtain rfl : helpers' = _ := funext fun i => (hhelpers i).symm
  obtain rfl : heads' = _ := funext fun i => (hheads i).symm
  refine ⟨(RelSeries.singleton _
      ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩).snoc _
    (show ((RelSeries.singleton _ _).last, _) ∈ _ from step_iff.mpr step_markAndMove),
    by simp, by simp, by simp, fun _ hc => ?_⟩
  rcases RelSeries.mem_snoc.mp hc with ⟨_, rfl⟩ | rfl
  exacts [forall_append_mem_append.mpr hS, forall_append_mem_append.mpr hS']

/-- The step of `walkOver`: every pair on a cell of the kind walked over moves by `d`, blanking
what `erase` says, and the machine halts if no pair is on such a cell. -/
lemma step_walkOver [DecidableEq Symbol] :
    (walkOver d marked erase).step
        ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ =
      ⟨if ∀ i, ¬(helpers i (heads i)).isSome = marked then none else some (), ip,
        Fin.append
          (fun i => if (helpers i (heads i)).isSome = marked ∧ erase.isSome then
            Function.update (tapes i) (heads i) none else tapes i)
          (fun i => if (helpers i (heads i)).isSome = marked ∧ helpers i (heads i) = erase then
            Function.update (helpers i) (heads i) none else helpers i),
        Fin.append (fun i => if (helpers i (heads i)).isSome = marked then heads i + d else heads i)
          fun i => if (helpers i (heads i)).isSome = marked then heads i + d else heads i,
        out⟩ := by
  rw [step_of_state rfl]
  simp only [walkOver, tr_ofTr]
  refine Cfg.ext (by simp [Action.apply, Cfg.workTapeSymbols]) (by simp [Action.apply])
    (funext fun j => ?_) (funext fun j => ?_) (by simp [Action.apply]) <;>
    cases j using Fin.addCases with
    | _ i =>
      by_cases h : (helpers i (heads i)).isSome = marked <;>
        by_cases h' : helpers i (heads i) = erase <;>
        cases erase <;> simp_all [Action.apply, Cfg.workTapeSymbols]

/-- **The run of `walkOver`.** Let `heads' i` be the first cell in direction `d` from `heads i`
whose helper cell is not of the kind walked over, at most `n` cells away. Then `walkOver` moves
every pair to `heads'` and halts, in at most `n + 1` steps. The tapes `tapes'` and `helpers'` are
what this leaves: with `erase = some s` the cells before `heads' i` are blanked, on the work tape
all of them and on the helper those that hold `s`. -/
theorem exists_runPath_walkOver [DecidableEq Symbol] (hd : d ≠ 0)
    (hdist : ∀ i, 0 ≤ d * (heads' i - heads i) ∧ d * (heads' i - heads i) ≤ n)
    (hcells : ∀ i, ∀ z ∈ Finset.uIcc (heads i) (heads' i),
      (helpers i z).isSome = marked ↔ z ≠ heads' i)
    (htapes : ∀ i z, tapes' i z =
      if erase.isSome ∧ z ∈ Finset.uIcc (heads i) (heads' i) ∧ z ≠ heads' i then none
      else tapes i z)
    (hhelpers : ∀ i z, helpers' i z =
      if helpers i z = erase ∧ z ∈ Finset.uIcc (heads i) (heads' i) ∧ z ≠ heads' i then none
      else helpers i z)
    (hS : ∀ i, Finset.uIcc (heads i) (heads' i) ⊆ S i) :
    ∃ p : (walkOver d marked erase).RunPath input,
      p.head = ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ ∧
      p.last = ⟨none, ip, Fin.append tapes' helpers', Fin.append heads' heads', out⟩ ∧
      p.length ≤ n + 1 ∧ ∀ c ∈ p, ∀ j, c.workTapePos j ∈ Fin.append S S j := by
  generalize hde : (d : ℤ) = e at hdist
  have he : e = 1 ∨ e = -1 := by rcases d <;> simp_all
  -- if every pair is on its stop cell, the machine halts in one step, changing nothing
  have halt {tapes helpers : Fin k → ℤ → Option Symbol} {heads : Fin k → ℤ}
      (hall : ∀ i, heads i = heads' i)
      (hcells : ∀ i, ∀ z ∈ Finset.uIcc (heads i) (heads' i),
        (helpers i z).isSome = marked ↔ z ≠ heads' i)
      (htapes : ∀ i z, tapes' i z =
        if erase.isSome ∧ z ∈ Finset.uIcc (heads i) (heads' i) ∧ z ≠ heads' i then none
        else tapes i z)
      (hhelpers : ∀ i z, helpers' i z =
        if helpers i z = erase ∧ z ∈ Finset.uIcc (heads i) (heads' i) ∧ z ≠ heads' i then none
        else helpers i z)
      (hS : ∀ i, Finset.uIcc (heads i) (heads' i) ⊆ S i) :
      ∃ p : (walkOver d marked erase).RunPath input,
        p.head = ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ ∧
        p.last = ⟨none, ip, Fin.append tapes' helpers', Fin.append heads' heads', out⟩ ∧
        p.length ≤ 1 ∧ ∀ c ∈ p, ∀ j, c.workTapePos j ∈ Fin.append S S j := by
    obtain rfl : heads = heads' := funext hall
    obtain rfl : tapes = tapes' := funext fun i => funext fun z => by simp [htapes]
    obtain rfl : helpers = helpers' := funext fun i => funext fun z => by simp [hhelpers]
    have hstop i : ¬(helpers i (heads i)).isSome = marked := by
      simpa using hcells i _ Finset.left_mem_uIcc
    have hmem : ∀ j, Fin.append heads heads j ∈ Fin.append S S j :=
      forall_append_mem_append.mpr fun i => hS i Finset.left_mem_uIcc
    refine ⟨(RelSeries.singleton _
        ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩).snoc _
      (show ((RelSeries.singleton _ _).last, _) ∈ _ from step_iff.mpr step_walkOver),
      by simp, by simp [hstop], by simp, fun _ hc => ?_⟩
    rcases RelSeries.mem_snoc.mp hc with ⟨_, rfl⟩ | rfl
    · exact hmem
    · simpa [hstop] using hmem
  induction n generalizing tapes helpers heads with
  | zero =>
    exact halt (fun i => by have := hdist i; rcases he with rfl | rfl <;> lia) hcells htapes
      hhelpers hS
  | succ n ih =>
    by_cases hall : ∀ i, heads i = heads' i
    · obtain ⟨p, hh, hl, hlen, hp⟩ := halt hall hcells htapes hhelpers hS
      exact ⟨p, hh, hl, by lia, hp⟩
    -- the pairs that have not reached their stop cell take a step, and the walk goes on
    obtain ⟨p, hh, hl, hlen, hp⟩ := ih
      (tapes := fun i => if heads i ≠ heads' i ∧ erase.isSome then
        Function.update (tapes i) (heads i) none else tapes i)
      (helpers := fun i => if heads i ≠ heads' i ∧ helpers i (heads i) = erase then
        Function.update (helpers i) (heads i) none else helpers i)
      (heads := fun i => if heads i ≠ heads' i then heads i + e else heads i)
      (fun i z hz => by
        have := hcells i z; have := hdist i
        rcases he with rfl | rfl <;> grind [Finset.mem_uIcc, Function.update_apply])
      (fun i z => by
        have := hdist i
        rw [htapes]
        rcases he with rfl | rfl <;> grind [Finset.mem_uIcc, Function.update_apply])
      (fun i z => by
        have := hdist i
        rw [hhelpers]
        rcases he with rfl | rfl <;> grind [Finset.mem_uIcc, Function.update_apply])
      (fun i z hz => hS i (by
        have := hdist i
        rcases he with rfl | rfl <;> grind [Finset.mem_uIcc]))
      (fun i => by have := hdist i; rcases he with rfl | rfl <;> grind)
    have hgo i : (helpers i (heads i)).isSome = marked ↔ heads i ≠ heads' i :=
      hcells i _ Finset.left_mem_uIcc
    have hstep : (walkOver d marked erase).Step
        ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ p.head := by
      rw [hh, step_iff, step_walkOver]
      simp [hgo, hall, hde]
    refine ⟨p.cons ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ hstep, rfl,
      by simpa using hl, by simpa using hlen, fun c hc => ?_⟩
    rw [← RelSeries.mem_toList, RelSeries.toList_cons, List.mem_cons, RelSeries.mem_toList] at hc
    rcases hc with rfl | hc
    exacts [forall_append_mem_append.mpr fun i => hS i Finset.left_mem_uIcc, hp c hc]

/-- **Walking without erasing** changes no tape: `walkOver d marked` only moves every pair to
`heads'`. -/
theorem exists_runPath_walkOver_none [DecidableEq Symbol] (hd : d ≠ 0)
    (hdist : ∀ i, 0 ≤ d * (heads' i - heads i) ∧ d * (heads' i - heads i) ≤ n)
    (hcells : ∀ i, ∀ z ∈ Finset.uIcc (heads i) (heads' i),
      (helpers i z).isSome = marked ↔ z ≠ heads' i)
    (hS : ∀ i, Finset.uIcc (heads i) (heads' i) ⊆ S i) :
    ∃ p : (walkOver d marked).RunPath input,
      p.head = ⟨some (), ip, Fin.append tapes helpers, Fin.append heads heads, out⟩ ∧
      p.last = ⟨none, ip, Fin.append tapes helpers, Fin.append heads' heads', out⟩ ∧
      p.length ≤ n + 1 ∧ ∀ c ∈ p, ∀ j, c.workTapePos j ∈ Fin.append S S j :=
  exists_runPath_walkOver hd hdist hcells (fun _ _ => by simp)
    (fun _ _ => (ite_eq_right_iff.mpr fun h => h.1.symm).symm) hS

end Turing.MultiTapeTM
