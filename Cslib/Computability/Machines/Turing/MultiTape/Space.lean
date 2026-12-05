/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic

/-!
# Space usage of multi-tape Turing machines

Defines the space used by a run path of a multi-tape Turing machine. Space usage counts the
positions visited by each work-tape head along the path and sums over the tapes.

`MultiTapeNTM.RunPath.InWindow` says that every head of a run path stays within the window
`[-s, s]`, which bounds the space of the path.

`MultiTapeNTM.RunPath.space_map_le` bounds the space of a run path mapped by `RunPath.map` through
the head positions of the original path.

## Design

The input tape is read-only with bounded head movement, and the output tape is write-only, so we
ignore both for space usage. A work-tape cell is visited when its head occupies that position in any
configuration of the path, including the initial and final configurations. Each cell counts once,
regardless of repeated visits. A head moves by at most one cell per step, so the cells it visits
form an interval: `visitedByTapeHead` is the hull of its positions, a `NonemptyInterval ℤ`, and
`RunPath.mem_visitedByTapeHead` shows that it holds exactly the cells the head is on.

Instead of considering the cells _visited_ by the work tape heads, some textbooks
(including [AroraBarak09]) only consider the number of cells that contain
a non-blank symbol at some point in the execution or the number of cells written to. This allows
work tape heads to freely move at no cost as long as they do not write. It is
important to note that this causes `DSPACE(1)` to include `DSPACE(log log n)`, a class that
contains e.g. the non-regular language `{0^n 1^n | n ∈ ℕ}` (it is accepted by a TM that writes a
single marker on the work tape and then counts the number of symbols by work tape head movement
without writing).
Defining space usage via "cells visited" thus yields the more fine-grained "complexity world" in
which `DSPACE(1)` is exactly the class of regular languages.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Turing

/-- The window `[-s, s]` of tape positions allotted to a tape that uses `s` cells. -/
@[scoped grind =]
def window (s : ℕ) : Finset ℤ := Finset.Icc (-(s : ℤ)) s

@[scoped grind =]
lemma mem_window {s : ℕ} {z : ℤ} : z ∈ window s ↔ z.natAbs ≤ s := by
  grind

@[simp]
lemma card_window (s : ℕ) : (window s).card = 2 * s + 1 := by
  grind [Int.card_Icc]

/-- The number of cells of an interval of tape positions. -/
def numCells (S : NonemptyInterval ℤ) : ℕ := S.length.toNat + 1

@[simp]
lemma numCells_mk (a b : ℤ) (h : (a, b).1 ≤ (a, b).2) :
    numCells ⟨(a, b), h⟩ = (b - a).toNat + 1 :=
  rfl

@[simp]
lemma numCells_pure (z : ℤ) : numCells (.pure z) = 1 := by
  simp [numCells]

lemma numCells_mono {S T : NonemptyInterval ℤ} (h : S ≤ T) : numCells S ≤ numCells T := by
  have := NonemptyInterval.le_def.mp h
  simp only [numCells, NonemptyInterval.length]
  omega

/-- Two intervals sharing a cell have no more cells together than apart. -/
lemma numCells_sup_le {S T : NonemptyInterval ℤ} {z : ℤ} (hS : z ∈ S) (hT : z ∈ T) :
    numCells (S ⊔ T) ≤ numCells S + numCells T := by
  rw [NonemptyInterval.mem_def] at hS hT
  simp only [numCells, NonemptyInterval.length, NonemptyInterval.fst_sup, NonemptyInterval.snd_sup]
  omega

end Turing

namespace Turing.MultiTapeNTM

variable {k k' : ℕ} {State State' Symbol : Type*} {input input' : List Symbol}
variable {ntm : MultiTapeNTM k Symbol State} {ntm' : MultiTapeNTM k' Symbol State'}

namespace RunPath

/-- The cells visited by the head of work tape `i` along a run path: the interval from its leftmost
to its rightmost position. The head moves by at most one cell per step, so it visits every cell of
the interval. -/
def visitedByTapeHead (p : ntm.RunPath input) (i : Fin k) : NonemptyInterval ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ .pure ((p n).workTapePos i)

/-- The number of cells visited by the head of work tape `i` along a run path. -/
def spaceUsedByTape (p : ntm.RunPath input) (i : Fin k) : ℕ :=
  numCells (p.visitedByTapeHead i)

/-- The number of work tape cells visited along a run path. -/
def space (p : ntm.RunPath input) : ℕ := ∑ i, p.spaceUsedByTape i

/-- A head visits its position in every configuration of the path. -/
lemma workTapePos_mem_visitedByTapeHead (p : ntm.RunPath input) {c : Cfg k Symbol State input}
    (hc : c ∈ p) (i : Fin k) : c.workTapePos i ∈ p.visitedByTapeHead i := by
  obtain ⟨n, rfl⟩ := hc
  exact NonemptyInterval.le_def.mp
    (Finset.le_sup' (fun n ↦ NonemptyInterval.pure ((p n).workTapePos i)) (Finset.mem_univ n))

/-- An interval containing every position of a head along a path contains the cells it visits. -/
lemma visitedByTapeHead_le (p : ntm.RunPath input) {i : Fin k} {S : NonemptyInterval ℤ}
    (h : ∀ c ∈ p, c.workTapePos i ∈ S) : p.visitedByTapeHead i ≤ S :=
  Finset.sup'_le _ _ fun n _ ↦ NonemptyInterval.le_def.mpr (h (p n) ⟨n, rfl⟩)

/-- Intervals containing every position of the heads along a path bound its space by their total
number of cells. -/
lemma space_le_sum (p : ntm.RunPath input) {S : Fin k → NonemptyInterval ℤ}
    (h : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ S i) : p.space ≤ ∑ i, numCells (S i) :=
  Finset.sum_le_sum fun i _ ↦ numCells_mono (p.visitedByTapeHead_le fun c hc ↦ h c hc i)

/-- A path whose configurations all lie on another path visits only cells that the other visits. -/
lemma visitedByTapeHead_le_of_subset {p q : ntm.RunPath input} (h : ∀ c ∈ q, c ∈ p) (i : Fin k) :
    q.visitedByTapeHead i ≤ p.visitedByTapeHead i :=
  q.visitedByTapeHead_le fun c hc ↦ p.workTapePos_mem_visitedByTapeHead (h c hc) i

/-- Joining two paths visits the hull of the cells they visit. -/
lemma visitedByTapeHead_smash_le {p q : ntm.RunPath input} (h : p.last = q.head) (i : Fin k) :
    visitedByTapeHead (p.smash q h) i ≤ p.visitedByTapeHead i ⊔ q.visitedByTapeHead i :=
  visitedByTapeHead_le _ fun _ hc => (RelSeries.mem_or_mem_of_mem_smash hc).elim
    (fun hc => NonemptyInterval.coe_subset_coe.mpr le_sup_left
      (p.workTapePos_mem_visitedByTapeHead hc i))
    fun hc => NonemptyInterval.coe_subset_coe.mpr le_sup_right
      (q.workTapePos_mem_visitedByTapeHead hc i)

/-- A prefix of a path visits only cells that the path visits. -/
lemma visitedByTapeHead_take_le (p : ntm.RunPath input) (j : Fin (p.length + 1)) (i : Fin k) :
    visitedByTapeHead (p.take j) i ≤ p.visitedByTapeHead i :=
  visitedByTapeHead_le_of_subset (fun _ ⟨n, hn⟩ => ⟨Fin.castLE j.isLt n, hn⟩) i

/-- A path whose configurations all lie on another path visits no more cells. -/
lemma space_le_of_subset {p q : ntm.RunPath input} (h : ∀ c ∈ q, c ∈ p) : q.space ≤ p.space :=
  Finset.sum_le_sum fun i _ ↦ numCells_mono (visitedByTapeHead_le_of_subset h i)

/-- Two cells visited by a head lie within the space of its tape of each other. -/
lemma natAbs_sub_le_spaceUsedByTape (p : ntm.RunPath input) {i : Fin k} {z z' : ℤ}
    (hz : z ∈ p.visitedByTapeHead i) (hz' : z' ∈ p.visitedByTapeHead i) :
    (z - z').natAbs ≤ p.spaceUsedByTape i := by
  rw [NonemptyInterval.mem_def] at hz hz'
  simp only [spaceUsedByTape, numCells, NonemptyInterval.length]
  omega

/-! ### Windows -/

/-- Every head stays within the window `[-s, s]` along the path. -/
def InWindow (p : ntm.RunPath input) (s : ℕ) : Prop :=
  ∀ c ∈ p, ∀ i, c.workTapePos i ∈ window s

/-- A path whose heads stay within `[-s, s]` visits at most `2 * s + 1` cells on each tape. -/
lemma InWindow.space_le {p : ntm.RunPath input} {s : ℕ} (h : p.InWindow s) :
    p.space ≤ k * (2 * s + 1) := by
  refine (p.space_le_sum (S := fun _ ↦ ⟨(-s, s), by lia⟩) fun c hc i ↦ ?_).trans_eq (by simp; lia)
  have := mem_window.mp (h c hc i)
  rw [NonemptyInterval.mem_mk]
  lia

/-- A path that starts with every head at cell `0` and visits at most `s` cells keeps its heads
within `[-s, s]`. -/
lemma inWindow_of_space_le {p : ntm.RunPath input} {s : ℕ} (h0 : ∀ i, p.head.workTapePos i = 0)
    (hs : p.space ≤ s) : p.InWindow s := fun c hc i => by
  have hz := p.natAbs_sub_le_spaceUsedByTape (p.workTapePos_mem_visitedByTapeHead hc i)
    (p.workTapePos_mem_visitedByTapeHead p.head_mem i)
  rw [h0, sub_zero] at hz
  exact mem_window.mpr <| hz.trans <|
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs

/-- Joining two paths whose heads stay within `[-s, s]` keeps them there. -/
lemma InWindow.smash {p q : ntm.RunPath input} {h : p.last = q.head} {s : ℕ}
    (hp : p.InWindow s) (hq : q.InWindow s) : InWindow (p.smash q h) s :=
  fun _ hc => (RelSeries.mem_or_mem_of_mem_smash hc).elim (hp _) (hq _)

/-! ### Mapped paths -/

/-- If the head of tape `i'` of a mapped path follows the head of tape `i` of the source path, the
two tapes visit the same cells. -/
lemma visitedByTapeHead_map (p : ntm.RunPath input)
    (f : (ntm.stepRel input).Hom (ntm'.stepRel input')) {i : Fin k} {i' : Fin k'}
    (h : ∀ c ∈ p, (f c).workTapePos i' = c.workTapePos i) :
    (p.map f).visitedByTapeHead i' = p.visitedByTapeHead i :=
  Finset.sup'_congr _ rfl fun n _ ↦ congrArg _ (h (p n) ⟨n, rfl⟩)

/-- **Space of a mapped path.** If tape `e j` of the mapped path follows tape `j` of `p`, and every
other tape `l` stays in `window l`, the mapped path uses the space of `p` plus the cells of
`window l` for every other tape `l`. -/
lemma space_map_le (p : ntm.RunPath input) (f : (ntm.stepRel input).Hom (ntm'.stepRel input'))
    (e : Fin k ↪ Fin k') (window : Fin k' → NonemptyInterval ℤ)
    (hfollow : ∀ c ∈ p, ∀ j, (f c).workTapePos (e j) = c.workTapePos j)
    (hwindow : ∀ c ∈ p, ∀ l ∉ Set.range e, (f c).workTapePos l ∈ window l) :
    (p.map f).space ≤ p.space + ∑ l ∈ (Finset.univ.map e)ᶜ, numCells (window l) := by
  rw [space, space, ← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦
    (congrArg numCells (p.visitedByTapeHead_map f fun c hc ↦ hfollow c hc j)).le)
    (Finset.sum_le_sum fun l hl ↦ numCells_mono (visitedByTapeHead_le _ ?_))
  rintro _ ⟨n, rfl⟩
  exact hwindow (p n) ⟨n, rfl⟩ l (by simpa using hl)

end RunPath

/-- The number of positions visited by the head of work tape `i` along a computation path. -/
def ComputationPath.spaceUsedByTape (p : ntm.ComputationPath input) (i : Fin k) : ℕ :=
  RunPath.spaceUsedByTape p.toRunPath i

/-- The number of work tape cells visited along a computation path. -/
def ComputationPath.space (p : ntm.ComputationPath input) : ℕ := RunPath.space p.toRunPath

/-- Every computation prefix on `input` visits at most `s` work-tape cells, regardless of its
outcome. -/
def RunsInSpace (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) (s : ℕ) : Prop :=
  ∀ p : ntm.ComputationPath input, p.space ≤ s

/-- A space bound can be increased. -/
lemma RunsInSpace.mono {s s' : ℕ} (h : ntm.RunsInSpace input s) (hs : s ≤ s') :
    ntm.RunsInSpace input s' :=
  fun p ↦ (h p).trans hs

/-- A machine running in space `s` has a computation path visiting the most cells. -/
lemma RunsInSpace.exists_space_max {s : ℕ} (hs : ntm.RunsInSpace input s) :
    ∃ p : ntm.ComputationPath input, ∀ q : ntm.ComputationPath input, q.space ≤ p.space := by
  have hne : (Set.range fun p : ntm.ComputationPath input => p.space).Nonempty :=
    ⟨_, ⟨.singleton _ (ntm.initCfg input), rfl⟩, rfl⟩
  have hbdd : BddAbove (Set.range fun p : ntm.ComputationPath input => p.space) :=
    ⟨s, by rintro _ ⟨p, rfl⟩; exact hs p⟩
  obtain ⟨p, hp⟩ := Nat.sSup_mem hne hbdd
  exact ⟨p, fun q => (le_csSup hbdd ⟨q, rfl⟩).trans_eq hp.symm⟩

/-- A space bound is at least the number of work tapes, since the initial configuration
visits one cell on each tape. -/
lemma RunsInSpace.numTapes_le {s : ℕ} (h : ntm.RunsInSpace input s) : k ≤ s := by
  simpa [ComputationPath.space, RunPath.space, RunPath.spaceUsedByTape, RunPath.visitedByTapeHead,
    RelSeries.singleton, numCells] using h ⟨.singleton _ (ntm.initCfg input), rfl⟩

/-- A machine without work tapes satisfies every space bound. -/
@[simp]
lemma runsInSpace_zero_tapes (ntm : MultiTapeNTM 0 Symbol State) (input : List Symbol) (s : ℕ) :
    ntm.RunsInSpace input s := by
  intro p
  simp [ComputationPath.space, RunPath.space]

end Turing.MultiTapeNTM
