/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Sum
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Pairs
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs

/-!
# Every computation can be made tidy

`tidy tm origin mark` runs `tm` and then clears its work tapes and returns every head to its start,
so it computes tidily whatever `tm` computes. Each work tape of `tm` gets a helper tape, and the two
form a pair in the sense of `Plumbing.Pairs`: their heads move together.

While `tm` runs, the helper records the cells its head visits (`track`): `origin` on the start cell
and `mark` on the others. A head moves at most one cell per step, so the marked cells form an
interval around the origin, and the work tape is blank outside of it. The work tape alone cannot
tell where its contents end, since `tm` may leave blanks inside them, and a single mark cannot tell
where the origin is, hence the two symbols.

Cleaning then walks the marked interval with the two machines on pairs,
`Turing.MultiTapeTM.markAndMove` and `Turing.MultiTapeTM.walkOver`. The steps are listed at
`Turing.MultiTapeTM.tidy`.

## Main definitions

* `Turing.MultiTapeTM.track`: `tm`, marking the cells its heads visit on helper tapes.
* `Turing.MultiTapeTM.tidy`: `tm`, followed by cleaning its tapes.

## Main results

* `Turing.MultiTapeTM.ComputesInTimeAndSpace.computesTidily_tidy`: a computation in time `t` and
  space `s` is a tidy computation of `tidy` in time `2 * t + 3 * s + 9` and space `8 * s`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.computableTidilyInTimeAndSpace`: a computable
  function is computable tidily within these bounds.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- `tm` on the work tapes `Fin.castAdd k i`, with a helper tape `Fin.natAdd k i` beside each. At
every step it writes `mark` on the helper cell under each head, unless that cell already holds a
symbol. The helper heads move with the work heads. -/
@[expose] public noncomputable def track (tm : MultiTapeTM k Symbol State) (mark : Symbol) :
    MultiTapeTM (k + k) Symbol State :=
  tm.adapt
    { read := fun heads => ⟨heads.inputSymbol, heads.workTapeSymbols ∘ Fin.castAdd k⟩
      action := fun heads a => { a with workTapes := Fin.append a.workTapes fun i =>
        (some (some ((heads.workTapeSymbols (Fin.natAdd k i)).getD mark)), (a.workTapes i).2) } }

/-- **Tidying a machine.** `tidy tm origin mark` runs `tm` with a helper tape beside every work
tape, and then cleans up. On every pair of tapes at once:

1. `markAndMove (some origin) 0` writes `origin` on the helper, on the start cell;
2. `track tm mark` runs `tm`, writing `mark` on the helper cell of every cell a head leaves;
3. `markAndMove (some mark) 0` marks the cell the head has stopped on;
4. `walkOver 1 true` moves right over the marked cells, to the first blank helper cell;
5. `markAndMove none (-1)` steps back onto the last marked cell;
6. `walkOver (-1) true (some mark)` moves left over the marked cells, erasing the work tape and
   the marks, so that only `origin` is left;
7. `walkOver 1 false` moves right over the blank cells, back to the origin;
8. `markAndMove none 0` erases the origin.

Last, `rewindInput` returns the input head to its start. -/
@[expose] public noncomputable def tidy [DecidableEq Symbol] (tm : MultiTapeTM k Symbol State)
    (origin mark : Symbol) :=
  ((((((((markAndMove (some origin) 0).seq (track tm mark)).seq
    (markAndMove (some mark) 0)).seq
    (walkOver 1 true)).seq
    (markAndMove none (-1))).seq
    (walkOver (-1) true (some mark))).seq
    (walkOver 1 false)).seq
    (markAndMove none 0)).seq
    ((rewindInput Symbol).extendTapes (noTapes (k + k)))

namespace Tidy

variable {origin mark : Symbol} {tape tape' : ℤ → Option Symbol} {S : Finset ℤ}
  {l r x x' z : ℤ}

/-- The helper tape that marks the cells `l, …, r`: `origin` on cell `0` and `mark` on the
others. -/
@[local grind =]
def helperTape (origin mark : Symbol) (l r z : ℤ) : Option Symbol :=
  if l ≤ z ∧ z ≤ r then some (if z = 0 then origin else mark) else none

attribute [local grind =] Function.update_apply

/-- A helper cell is marked exactly when it is one of the marked cells. -/
lemma isSome_helperTape : (helperTape origin mark l r z).isSome = true ↔ l ≤ z ∧ z ≤ r := by
  grind

/-- Writing `origin` on a blank helper marks the start cell. -/
lemma update_none_zero :
    Function.update (fun _ => none) 0 (some origin) = helperTape origin mark 0 0 := by
  funext z
  grind

/-- Erasing a blank cell of a helper changes nothing. -/
lemma update_helperTape_of_lt (h : r < x) :
    Function.update (helperTape origin mark l r) x none = helperTape origin mark l r := by
  funext z
  grind

/-- Erasing the origin of a helper that marks no other cell leaves it blank. -/
lemma update_helperTape_zero :
    Function.update (helperTape origin mark 0 0) 0 none = fun _ => none := by
  funext z
  grind

/-- The invariant of tracking, for one work tape `tape` with its head at `x`, whose helper marks
the cells `l, …, r`. -/
structure Marked (S : Finset ℤ) (tape : ℤ → Option Symbol) (x l r : ℤ) : Prop where
  /-- the marked cells start at or left of the origin -/
  le_zero : l ≤ 0
  /-- the marked cells end at or right of the origin -/
  zero_le : 0 ≤ r
  /-- the head is at most one cell left of the marked cells -/
  le_pos : l - 1 ≤ x
  /-- the head is at most one cell right of the marked cells -/
  pos_le : x ≤ r + 1
  /-- the marked cells are in `S` -/
  subset : Finset.Icc l r ⊆ S
  /-- the tape is blank outside the marked cells -/
  blank : ∀ z, tape z ≠ none → l ≤ z ∧ z ≤ r

/-- Marking the cell under the head extends the marked cells to it. -/
lemma Marked.update_helperTape (h : Marked S tape x l r) :
    Function.update (helperTape origin mark l r) x
        (some ((helperTape origin mark l r x).getD mark)) =
      helperTape origin mark (min l x) (max r x) := by
  obtain ⟨hl, hr, hlx, hxr, -, -⟩ := h
  funext z
  grind

/-- A step that marks the cell `x ∈ S` under the head, changes the tape only there and moves the
head by at most one cell keeps the invariant. -/
lemma Marked.step (h : Marked S tape x l r) (hx : x ∈ S) (htape : ∀ z, z ≠ x → tape' z = tape z)
    (hx' : |x' - x| ≤ 1) : Marked S tape' x' (min l x) (max r x) := by
  obtain ⟨hl, hr, hlx, hxr, hS, hblank⟩ := h
  have := abs_le.mp hx'
  refine ⟨by lia, by lia, by lia, by lia, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzx : z = x
    · exact hzx ▸ hx
    · exact hS (by grind)
  · by_cases hzx : z = x
    · lia
    · have := hblank z (htape z hzx ▸ hz)
      lia

variable {S : Fin k → Finset ℤ} {tm : MultiTapeTM k Symbol State}
  {c c' : Cfg k Symbol State input} {l r : Fin k → ℤ}

/-- **Tracking a step.** A step of `tm` from `c` to `c'` is a step of `track tm mark` between the
same configurations with helper tapes, which marks the cells the heads leave. -/
lemma step_track (hstep : tm.Step c c') (hc : ∀ i, c.workTapePos i ∈ S i)
    (hmarked : ∀ i, Marked (S i) (c.workTapes i) (c.workTapePos i) (l i) (r i)) :
    ∃ l' r' : Fin k → ℤ,
      (track tm mark).Step
        ⟨c.state, c.inputPos, Fin.append c.workTapes fun i => helperTape origin mark (l i) (r i),
          Fin.append c.workTapePos c.workTapePos, c.output⟩
        ⟨c'.state, c'.inputPos,
          Fin.append c'.workTapes fun i => helperTape origin mark (l' i) (r' i),
          Fin.append c'.workTapePos c'.workTapePos, c'.output⟩ ∧
      ∀ i, Marked (S i) (c'.workTapes i) (c'.workTapePos i) (l' i) (r' i) := by
  obtain hq | ⟨q, hq⟩ := c.state.eq_none_or_eq_some
  · obtain rfl := (MultiTapeNTM.step_of_halt hq).mp hstep
    exact ⟨l, r, by simp [MultiTapeNTM.Step, hq], hmarked⟩
  · have hs := hstep
    simp only [MultiTapeNTM.Step, hq] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    refine ⟨fun i => min (l i) (c.workTapePos i), fun i => max (r i) (c.workTapePos i), ?_,
      fun i => (hmarked i).step (hc i) (fun _ => MultiTapeNTM.Step.workTapes_eq_of_ne hstep)
        (MultiTapeNTM.Step.workTapePos_le hstep i)⟩
    -- `track tm mark` performs the adapted action of `a`, which marks the cells it leaves
    simp only [MultiTapeNTM.Step, hq, track]
    refine ⟨_, follows_adapt q (Cfg.headSymbols _) a ?_, ?_⟩
    · simp only [Cfg.headSymbols, Function.comp_def, Cfg.workTapeSymbols, Fin.append_left]
      exact ha
    · refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_) rfl <;>
        cases j using Fin.addCases <;>
        simp [Action.apply, Cfg.workTapeSymbols, (hmarked _).update_helperTape]

/-- **Tracking a run.** A run path of `tm` from its initial configuration, with its heads in `S`,
is a run path of `track tm mark` of the same length, from the initial configuration with `origin`
on every helper. Its last configuration is the last one of `p`, with helpers that mark cells
`l i, …, r i` of `S i`. -/
lemma exists_runPath_track (p : tm.RunPath input) (hp : p.head = tm.initCfg input)
    (hS : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ S i) :
    ∃ (q : (track tm mark).RunPath input) (l r : Fin k → ℤ),
      q.head = ⟨some tm.q₀, 1, Fin.append (fun _ _ => none) fun _ => helperTape origin mark 0 0,
        Fin.append (fun _ => 0) fun _ => 0, []⟩ ∧
      q.last = ⟨p.last.state, p.last.inputPos,
        Fin.append p.last.workTapes fun i => helperTape origin mark (l i) (r i),
        Fin.append p.last.workTapePos p.last.workTapePos, p.last.output⟩ ∧
      q.length = p.length ∧
      (∀ i, Marked (S i) (p.last.workTapes i) (p.last.workTapePos i) (l i) (r i)) ∧
      ∀ c ∈ q, ∀ j, c.workTapePos j ∈ Fin.append S S j := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    obtain rfl : c = tm.initCfg input := hp
    have h0 i : (0 : ℤ) ∈ S i := hS (tm.initCfg input) ⟨0, rfl⟩ i
    exact ⟨.singleton _ _, fun _ => 0, fun _ => 0, rfl, rfl, rfl,
      fun i => ⟨le_rfl, le_rfl, by simp, by simp, by simpa using h0 i, by simp⟩,
      fun _ ⟨_, hc⟩ => hc ▸ forall_append_mem_append.mpr h0⟩
  | snoc p c h ih =>
    have hS' d (hd : d ∈ p) := hS d (RelSeries.mem_snoc.mpr (.inl hd))
    obtain ⟨q, l, r, hqh, hql, hqlen, hmarked, hq⟩ := ih (by simpa using hp) hS'
    obtain ⟨l', r', hstep, hmarked'⟩ :=
      step_track (origin := origin) (mark := mark) h (hS' _ p.last_mem) hmarked
    rw [← hql] at hstep
    exact ⟨q.snoc _ hstep, l', r', by simpa using hqh, by simp, by simp [hqlen],
      by simpa using hmarked', fun _ hc => (RelSeries.mem_snoc.mp hc).elim (hq _)
        (· ▸ forall_append_mem_append.mpr (hS c (RelSeries.mem_snoc.mpr (.inr rfl))))⟩

/-- Blank word tapes, as pairs of tapes. -/
lemma wordsCfg_nil_append (q : Option State) (out : List Symbol) :
    wordsCfg input q (fun _ : Fin (k + k) => []) out =
      ⟨q, 1, Fin.append (fun _ _ => none) fun _ _ => none, Fin.append (fun _ => 0) fun _ => 0,
        out⟩ :=
  Cfg.ext rfl rfl (funext fun j => by cases j using Fin.addCases <;> simp [wordsCfg])
    (funext fun j => by cases j using Fin.addCases <;> simp [wordsCfg]) rfl

/-- `exists_runPath_seq` for run paths between given configurations whose heads stay in `S`. -/
lemma exists_runPath_seq_mem {k : ℕ} {State₀ State₁ : Type*} {tm₀ : MultiTapeTM k Symbol State₀}
    {tm₁ : MultiTapeTM k Symbol State₁} {c c' : Cfg k Symbol State₀ input}
    {c'' : Cfg k Symbol State₁ input} {t₀ t₁ : ℕ} {S : Fin k → Finset ℤ}
    (h₀ : ∃ p : tm₀.RunPath input, p.head = c ∧ p.last = c' ∧ p.length ≤ t₀ ∧
      ∀ d ∈ p, ∀ i, d.workTapePos i ∈ S i) (hc' : c'.Halted)
    (h₁ : ∃ p : tm₁.RunPath input, p.head = c'.withState (some tm₁.q₀) ∧ p.last = c'' ∧
      p.length ≤ t₁ ∧ ∀ d ∈ p, ∀ i, d.workTapePos i ∈ S i) :
    ∃ p : (tm₀.seq tm₁).RunPath input, p.head = c.mapState (handOver tm₁.q₀) ∧
      p.last = c''.mapState (Option.map .inr) ∧ p.length ≤ t₀ + t₁ ∧
      ∀ d ∈ p, ∀ i, d.workTapePos i ∈ S i := by
  obtain ⟨p₀, rfl, rfl, ht₀, hS₀⟩ := h₀
  obtain ⟨p₁, hh₁, rfl, ht₁, hS₁⟩ := h₁
  obtain ⟨p, hh, hl, ht, -, hv⟩ := exists_runPath_seq hc' hh₁
  refine ⟨p, hh, hl, ht.trans (add_le_add ht₀ ht₁), fun d hd i => ?_⟩
  rcases Finset.mem_union.mp (hv i (p.mem_visitedByTapeHead.mpr ⟨d, hd, rfl⟩)) with h | h <;>
    obtain ⟨d', hd', h⟩ := (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mp h <;> rw [← h]
  exacts [hS₀ d' hd' i, hS₁ d' hd' i]

end Tidy

attribute [local grind =] Tidy.helperTape Function.update_apply SignType.coe_one
  SignType.coe_neg_one Finset.mem_uIcc

open Tidy in
/-- **Every computation can be made tidy.** If `tm` computes `output` from `input` in time `t` and
space `s`, then `tidy tm origin mark` computes it tidily in time `2 * t + 3 * s + 9` and space
`8 * s`. The marked cells of each tape are cells `tm` visits, so the three walks take at most
`s + 1` steps each, and each pair of tapes visits at most two cells more than the tape of `tm`; the
input head is rewound in at most `t + 2` steps, on one more cell per tape. -/
public theorem ComputesInTimeAndSpace.computesTidily_tidy [DecidableEq Symbol]
    {tm : MultiTapeTM k Symbol State} {origin mark : Symbol} (hom : origin ≠ mark)
    {output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s) :
    (tidy tm origin mark).ComputesTidilyInTimeAndSpace input output (2 * t + 3 * s + 9)
      (8 * s) := by
  obtain ⟨p, hp0, hp, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  have hV c (hc : c ∈ p) i : c.workTapePos i ∈ p.visitedByTapeHead i :=
    p.mem_visitedByTapeHead.2 ⟨c, hc, rfl⟩
  -- the run of `tm`, tracked: the helpers mark the visited cells `l' i, …, r' i`
  obtain ⟨pt, l', r', hth, htl, htlen, hmarked, htS⟩ :=
    exists_runPath_track (origin := origin) (mark := mark) p hp0 hV
  rw [show p.last.state = none from hp] at htl
  set x := p.last.workTapePos
  -- marking the cells under the heads extends the marked cells to `l i, …, r i`
  set l : Fin k → ℤ := fun i => min (l' i) (x i)
  set r : Fin k → ℤ := fun i => max (r' i) (x i)
  have hmark i : Function.update (helperTape origin mark (l' i) (r' i)) (x i)
      (some ((helperTape origin mark (l' i) (r' i) (x i)).getD mark)) =
      helperTape origin mark (l i) (r i) := (hmarked i).update_helperTape
  have hlr i : Marked (p.visitedByTapeHead i) (p.last.workTapes i) (x i) (l i) (r i) :=
    (hmarked i).step (hV _ p.last_mem i) (fun _ _ => rfl) (by simp)
  have h0 i : l i ≤ 0 ∧ 0 ≤ r i := ⟨(hlr i).le_zero, (hlr i).zero_le⟩
  have hx i : l i ≤ x i ∧ x i ≤ r i := ⟨min_le_right _ _, le_max_right _ _⟩
  have hn i : r i - l i + 1 ≤ s := by
    have := (Finset.card_le_card (hlr i).subset).trans
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs)
    rw [Int.card_Icc] at this
    lia
  have hblank i := (hlr i).blank
  -- every head of every phase stays in `S i`, two cells more than `tm` visits
  set S : Fin k → Finset ℤ := fun i => insert (l i - 1) (insert (r i + 1) (p.visitedByTapeHead i))
  have hcard i : (S i).card ≤ p.spaceUsedByTape i + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hVS i : p.visitedByTapeHead i ⊆ S i :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hS i z (hz : l i - 1 ≤ z ∧ z ≤ r i + 1) : z ∈ S i := by
    have := (hlr i).subset
    grind
  have hS0 i : (0 : ℤ) ∈ S i := hS i 0 (by have := h0 i; lia)
  have hxS i : x i ∈ S i := hVS i (hV _ p.last_mem i)
  clear_value l r S
  clear hmarked hlr
  -- the phases before rewinding the input, joined
  -- 1. write the origin
  have hq := exists_runPath_markAndMove (input := input) (ip := 1) (out := [])
    (tapes := fun _ _ => none) (helpers := fun _ _ => none) (heads := fun _ => 0)
    (helpers' := fun _ => helperTape origin mark 0 0) (heads' := fun _ => 0) (some origin) 0
    (fun _ => update_none_zero) (fun _ => by simp) hS0 hS0
  -- 2. run `tm`, marking the cells the heads leave
  have hq := exists_runPath_seq_mem (tm₁ := track tm mark) hq rfl ⟨pt, hth, htl, htlen.le,
    fun c hc j => (show Fin.append _ _ j ⊆ Fin.append S S j by
      cases j using Fin.addCases <;> simpa using hVS _) (htS c hc j)⟩
  -- 3. mark the cells the heads have stopped on
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_markAndMove
    (ip := p.last.inputPos) (out := p.last.output) (tapes := p.last.workTapes)
    (helpers := fun i => helperTape origin mark (l' i) (r' i)) (heads := x)
    (helpers' := fun i => helperTape origin mark (l i) (r i)) (heads' := x) (some mark) 0
    hmark (fun _ => by simp) hxS hxS)
  -- 4. move right over the marked cells, to `r i + 1`
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_walkOver_none
    (ip := p.last.inputPos) (out := p.last.output) (tapes := p.last.workTapes)
    (helpers := fun i => helperTape origin mark (l i) (r i)) (heads := x)
    (heads' := fun i => r i + 1) (d := 1) (marked := true) (n := s) (by decide)
    (fun i => by have := hn i; have := hx i; simp only [SignType.coe_one]; lia)
    (fun i z hz => by have := hx i; rw [Finset.mem_uIcc] at hz; rw [isSome_helperTape]; lia)
    fun i z hz => hS i z (by have := hx i; rw [Finset.mem_uIcc] at hz; lia))
  -- 5. step back onto `r i`
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_markAndMove
    (ip := p.last.inputPos) (out := p.last.output) (tapes := p.last.workTapes)
    (helpers := fun i => helperTape origin mark (l i) (r i)) (heads := fun i => r i + 1)
    (helpers' := fun i => helperTape origin mark (l i) (r i)) (heads' := r) none (-1)
    (fun _ => update_helperTape_of_lt (by lia)) (fun _ => by simp)
    (fun i => hS i _ (by have := h0 i; lia)) fun i => hS i _ (by have := h0 i; lia))
  -- 6. move left over the marked cells, to `l i - 1`, erasing the work tape and the marks
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_walkOver
    (ip := p.last.inputPos) (out := p.last.output) (tapes := p.last.workTapes)
    (helpers := fun i => helperTape origin mark (l i) (r i)) (heads := r)
    (tapes' := fun _ _ => none) (helpers' := fun _ => helperTape origin mark 0 0)
    (heads' := fun i => l i - 1) (d := -1) (marked := true) (erase := some mark) (n := s)
    (by decide) (fun i => by have := hn i; have := h0 i; simp only [SignType.coe_neg_one]; lia)
    (fun i z hz => by have := h0 i; rw [Finset.mem_uIcc] at hz; rw [isSome_helperTape]; lia)
    (fun i z => by have := hblank i z; grind) (fun i z => by have := h0 i; grind)
    fun i z hz => hS i z (by have := h0 i; rw [Finset.mem_uIcc] at hz; lia))
  -- 7. move right over the blank cells, back to the origin
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_walkOver_none
    (ip := p.last.inputPos) (out := p.last.output) (tapes := fun _ _ => none)
    (helpers := fun _ => helperTape origin mark 0 0) (heads := fun i => l i - 1)
    (heads' := fun _ => 0) (d := 1) (marked := false) (n := s) (by decide)
    (fun i => by have := hn i; have := h0 i; simp only [SignType.coe_one]; lia)
    (fun i z hz => by
      have := h0 i
      rw [Finset.mem_uIcc] at hz
      rw [Bool.eq_false_iff, Ne, isSome_helperTape]
      lia)
    fun i z hz => hS i z (by have := h0 i; rw [Finset.mem_uIcc] at hz; lia))
  -- 8. erase the origin
  obtain ⟨q, hqh, hql, hqt, hqS⟩ := exists_runPath_seq_mem hq rfl
    (exists_runPath_markAndMove (ip := p.last.inputPos) (out := p.last.output)
      (tapes := fun _ _ => none) (helpers := fun _ => helperTape origin mark 0 0)
      (heads := fun _ => 0) (helpers' := fun _ _ => none) (heads' := fun _ => 0) none 0
      (fun _ => update_helperTape_zero) (fun _ => by simp) hS0 hS0)
  -- rewinding the input: its head moved at most `t` cells
  obtain ⟨pr, hrh, hrl, hrt, hrs⟩ := exists_runPath_rewindInput q.last
  obtain ⟨Q, hQh, hQl, hQt, hQs, -⟩ := exists_runPath_seq (p₀ := q) (p₁ := pr)
    (by rw [hql]; rfl) hrh
  rw [hql] at hrl hrt
  have hip := inputPos_last_runPath_le p
  simp only [hp0, MultiTapeNTM.initCfg, Cfg.init, Fin.val_one] at hip
  simp only [Cfg.mapState_inputPos] at hrt
  refine computesTidily_iff.mpr ⟨Q,
    by rw [wordsCfg_nil_append]; exact hQh.trans (by rw [hqh]; rfl),
    by rw [wordsCfg_nil_append]; exact hQl.trans (by rw [hrl]; rfl),
    by change Q.length ≤ _; lia, ?_⟩
  calc Q.space ≤ q.space + pr.space := hQs
    _ ≤ ∑ j, (Fin.append S S j).card + (k + k) := add_le_add (q.space_le_sum_card hqS) hrs
    _ = 2 * ∑ i, (S i).card + 2 * k := by rw [Fin.sum_univ_add]; simp [two_mul]
    _ ≤ 2 * ∑ i, (p.spaceUsedByTape i + 2) + 2 * k := by
      gcongr with i
      exact hcard i
    _ = 2 * (p.space + 2 * k) + 2 * k := by
      simp [Finset.sum_add_distrib, MultiTapeNTM.RunPath.space, mul_comm]
    _ ≤ 8 * s := by have := h.2.2.numTapes_le; lia

/-- **Every computable function is computable tidily**, in time `2 * t + 3 * s + 9` and space
`8 * s`. -/
public theorem ComputableInTimeAndSpace.computableTidilyInTimeAndSpace {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ComputableTidilyInTimeAndSpace f encIn encOut (fun a => 2 * t a + 3 * s a + 9)
      (fun a => 8 * s a) :=
  let ⟨k, _, _, tm, htm⟩ := h
  ⟨k + k, _, inferInstance, tidy tm false true,
    fun a => (htm a).computesTidily_tidy Bool.false_ne_true⟩

end Turing.MultiTapeTM
