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
form a pair in the sense of `Turing.MultiTapeTM.pairCfg`. The machine first writes `origin` on
every helper. It then runs `tm` on the work tapes while marking, on the helper of each tape, every
cell its head stands on (`track`). A head moves at most one cell per step, so the marked cells form
an interval around the origin, and the work tape is blank outside of it. The work tape alone cannot
tell where its contents end, since `tm` may leave blanks inside them, and a single mark cannot tell
where the origin is, hence the two symbols.

Cleaning alternates the two machines on pairs, `Turing.MultiTapeTM.once` and
`Turing.MultiTapeTM.walkOver`:

1. mark the cell under each head, which may stand just outside the interval;
2. pass the marks rightwards, to the cell right of them, and step back;
3. pass the marks leftwards, erasing the work tape and every mark but the origin;
4. pass the blanks rightwards to the origin, and erase it.

Last, `Turing.MultiTapeTM.rewindInput` returns the input head.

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

/-- `tm` on the work tapes `Fin.castAdd k i`, writing `mark` on the helper tape `Fin.natAdd k i`
under head `i` at every step, unless the helper cell already holds a symbol. The helper heads move
with the work heads. -/
@[expose] public noncomputable def track (tm : MultiTapeTM k Symbol State) (mark : Symbol) :
    MultiTapeTM (k + k) Symbol State :=
  tm.adapt
    { read := fun heads => ⟨heads.inputSymbol, heads.workTapeSymbols ∘ Fin.castAdd k⟩
      action := fun heads a => { a with workTapes := Fin.append a.workTapes fun i =>
        (some (some ((heads.workTapeSymbols (Fin.natAdd k i)).getD mark)), (a.workTapes i).2) } }

/-- **Tidying a machine.** Write `origin` on every helper, run `tm` marking the visited cells
(`track`), mark the cells under the heads, pass the marks rightwards and step back, pass them
leftwards erasing the work tapes and every mark but the origin, pass the blanks rightwards to the
origin and erase it, and rewind the input head. -/
@[expose] public noncomputable def tidy [DecidableEq Symbol] (tm : MultiTapeTM k Symbol State)
    (origin mark : Symbol) :=
  ((((((((once (fun _ => some origin) 0).seq (track tm mark)).seq
    (once (fun h => some (h.getD mark)) 0)).seq
    (walkOver 1 true)).seq
    (once id (-1))).seq
    (walkOver (-1) true (some origin))).seq
    (walkOver 1 false)).seq
    (once (fun _ => none) 0)).seq
    ((rewindInput Symbol).extendTapes (noTapes (k + k)))

namespace Tidy

variable {origin mark : Symbol} {T T' W : ℤ → Option Symbol} {V S : Finset ℤ} {l r x x' : ℤ}

/-- A helper tape marking `[l, r]`: `origin` at `0` and `mark` on the other cells. -/
@[local grind =]
def helperTape (origin mark : Symbol) (l r z : ℤ) : Option Symbol :=
  if l ≤ z ∧ z ≤ r then some (if z = 0 then origin else mark) else none

attribute [local grind =] walked Function.update_apply SignType.coe_zero SignType.coe_one
  SignType.coe_neg_one

lemma helperTape_zero :
    Function.update (fun _ => none) 0 (some origin) = helperTape origin mark 0 0 := by
  funext z
  grind

/-- Erasing the origin of a helper tape that marks nothing else leaves it blank. -/
lemma update_helperTape_zero :
    Function.update (helperTape origin mark 0 0) 0 none = fun _ => none := by
  funext z
  grind

/-- The marks `[l, r]` on the helper of a tape `T` with its head at `x`: they contain the origin,
lie in `V`, reach to the cells next to the head and contain the nonblank cells of `T`. -/
structure Marked (V : Finset ℤ) (T : ℤ → Option Symbol) (x l r : ℤ) : Prop where
  /-- the marks start left of the origin -/
  le_zero : l ≤ 0
  /-- the marks end right of the origin -/
  zero_le : 0 ≤ r
  /-- the head is at most one cell left of the marks -/
  le_pos : l - 1 ≤ x
  /-- the head is at most one cell right of the marks -/
  pos_le : x ≤ r + 1
  /-- the marked cells are in `V` -/
  subset : Finset.Icc l r ⊆ V
  /-- the tape is blank outside the marks -/
  blank : ∀ z, T z ≠ none → l ≤ z ∧ z ≤ r

/-- Marking the cell under the head extends the marks to it. -/
lemma Marked.update_helperTape (h : Marked V T x l r) :
    Function.update (helperTape origin mark l r) x
        (some ((helperTape origin mark l r x).getD mark)) =
      helperTape origin mark (min l x) (max r x) := by
  obtain ⟨hl, hr, hlx, hxr, -, -⟩ := h
  funext z
  grind

/-- A step that marks the cell `x ∈ V` under the head, changes the tape only there and moves the
head by at most one cell keeps the tape marked. -/
lemma Marked.step (h : Marked V T x l r) (hx : x ∈ V) (hT : ∀ z, z ≠ x → T' z = T z)
    (hx' : |x' - x| ≤ 1) : Marked V T' x' (min l x) (max r x) := by
  obtain ⟨hl, hr, hlx, hxr, hV, hT₀⟩ := h
  have := abs_le.mp hx'
  refine ⟨by lia, by lia, by lia, by lia, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzx : z = x
    · exact hzx ▸ hx
    · exact hV (by grind)
  · by_cases hzx : z = x
    · lia
    · have := hT₀ z (hT z hzx ▸ hz)
      lia

/-- Passing the marks rightwards from a head within them, to the cell right of them. -/
lemma walks_right (hx : l ≤ x ∧ x ≤ r) (hS : Finset.Icc (l - 1) (r + 1) ⊆ S) :
    Walks Option.isSome id id 1 W (helperTape origin mark l r) W
      (helperTape origin mark l r) x (r + 1) (r - x + 1).toNat S := by
  constructor <;> grind

/-- Passing the marks leftwards from their right end to the cell left of them, erasing the work
tape and every mark but the origin. -/
lemma walks_erase [DecidableEq Symbol] (hom : origin ≠ mark) (h0 : l ≤ 0 ∧ 0 ≤ r)
    (hW : ∀ z, W z ≠ none → l ≤ z ∧ z ≤ r) (hS : Finset.Icc (l - 1) (r + 1) ⊆ S) :
    Walks Option.isSome (fun _ => none) (fun h => if h = some origin then h else none) (-1) W
      (helperTape origin mark l r) (fun _ => none) (helperTape origin mark 0 0) r (l - 1)
      (r - l + 1).toNat S := by
  constructor <;> grind

/-- Passing the blanks rightwards from left of the marks to the origin. -/
lemma walks_home (h0 : l ≤ 0 ∧ 0 ≤ r) (hS : Finset.Icc (l - 1) (r + 1) ⊆ S) :
    Walks Option.isNone id id 1 (fun _ => none) (helperTape origin mark 0 0)
      (fun _ => none) (helperTape origin mark 0 0) (l - 1) 0 (1 - l).toNat S := by
  constructor <;> grind

variable (origin mark) in
/-- `C` is `c` with a helper for every work tape, whose marks `[l i, r i]` lie in `V i`. -/
def Tracks (V : Fin k → Finset ℤ) (c : Cfg k Symbol State input)
    (C : Cfg (k + k) Symbol State input) : Prop :=
  ∃ l r : Fin k → ℤ, C = pairCfg c.state c.inputPos c.workTapes
      (fun i => helperTape origin mark (l i) (r i)) c.workTapePos c.output ∧
    ∀ i, Marked (V i) (c.workTapes i) (c.workTapePos i) (l i) (r i)

variable {V S : Fin k → Finset ℤ} {tm : MultiTapeTM k Symbol State}
  {c c' : Cfg k Symbol State input} {C : Cfg (k + k) Symbol State input}

/-- Both heads of every pair of a tracking configuration are where the head of `c` is. -/
lemma Tracks.workTapePos_mem (hC : Tracks origin mark V c C) (hc : ∀ i, c.workTapePos i ∈ S i) :
    ∀ j, C.workTapePos j ∈ Fin.append S S j := by
  obtain ⟨l, r, rfl, -⟩ := hC
  exact forall_append_mem_append.mpr hc

/-- **Tracking a step.** A step of `tm` from a configuration with its heads in `V` is a step of
`track tm mark`, which marks the cells it leaves. -/
lemma Tracks.step (hC : Tracks origin mark V c C) (hstep : tm.Step c c')
    (hc : ∀ i, c.workTapePos i ∈ V i) :
    ∃ C', (track tm mark).Step C C' ∧ Tracks origin mark V c' C' := by
  obtain ⟨l, r, rfl, hinv⟩ := hC
  obtain hq | ⟨q, hq⟩ := c.state.eq_none_or_eq_some
  · obtain rfl := (MultiTapeNTM.step_of_halt hq).mp hstep
    exact ⟨_, (MultiTapeNTM.step_of_halt (show (pairCfg ..).Halted from hq)).mpr rfl, l, r, rfl,
      hinv⟩
  · have hs := hstep
    simp only [MultiTapeNTM.Step, hq] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    refine ⟨_, ?_, fun i => min (l i) (c.workTapePos i), fun i => max (r i) (c.workTapePos i), rfl,
      fun i => (hinv i).step (hc i) (fun _ => MultiTapeNTM.Step.workTapes_eq_of_ne hstep)
        (MultiTapeNTM.Step.workTapePos_le hstep i)⟩
    -- `track tm mark` performs the adapted action of `a`, which marks the cell it leaves
    simp only [MultiTapeNTM.Step, pairCfg_state, hq, track]
    refine ⟨_, follows_adapt q (Cfg.headSymbols _) a ?_, Eq.symm ?_⟩
    · simp only [Cfg.headSymbols, pairCfg, Function.comp_def, Cfg.workTapeSymbols,
        Fin.append_left]
      exact ha
    · refine eq_pairCfg rfl rfl ?_ ?_ ?_ ?_ rfl <;> intro i <;>
        simp [Action.apply, Cfg.workTapeSymbols, (hinv i).update_helperTape]

/-- **Tracking a run.** A run path of `tm` with its heads in `V` lifts to a run path of
`track tm mark` of the same length with its heads in `V`, ending in a configuration that tracks
its end. -/
lemma exists_runPath_track (p : tm.RunPath input) (hV : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ V i)
    (hC : Tracks origin mark V p.head C) :
    ∃ P : (track tm mark).RunPath input, P.head = C ∧ P.length = p.length ∧
      Tracks origin mark V p.last P.last ∧ ∀ D ∈ P, ∀ j, D.workTapePos j ∈ Fin.append V V j := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    exact ⟨.singleton _ C, rfl, rfl, hC, fun _ ⟨_, hD⟩ => hD ▸ hC.workTapePos_mem (hV c ⟨0, rfl⟩)⟩
  | snoc p c h ih =>
    have hV' d (hd : d ∈ p) := hV d (RelSeries.mem_snoc.mpr (.inl hd))
    obtain ⟨P, hPh, hPlen, hPl, hP⟩ := ih hV' (by simpa using hC)
    obtain ⟨C', hstep, hC'⟩ := hPl.step h (hV' _ p.last_mem)
    exact ⟨P.snoc C' hstep, by simpa using hPh, by simp [hPlen], by simpa using hC', fun _ hD =>
      (RelSeries.mem_snoc.mp hD).elim (hP _)
        (· ▸ hC'.workTapePos_mem (hV c (RelSeries.mem_snoc.mpr (.inr rfl))))⟩

/-- Blank word tapes, as pairs of tapes. -/
lemma wordsCfg_eq_pairCfg (q : Option State) (out : List Symbol) :
    wordsCfg input q (fun _ : Fin (k + k) => []) out =
      pairCfg q 1 (fun _ _ => none) (fun _ _ => none) (fun _ => 0) out :=
  eq_pairCfg rfl rfl (by simp [wordsCfg]) (by simp [wordsCfg]) (by simp) (by simp) rfl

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

open Tidy in
/-- **Every computation can be made tidy.** If `tm` computes `output` from `input` in time `t` and
space `s`, then `tidy tm origin mark` computes it tidily in time `2 * t + 3 * s + 9` and space
`8 * s`. The marked interval of each tape lies within the cells `tm` visits, so the three walks
take at most `s + 1` steps each, and each pair of tapes visits at most two cells more than the
tape of `tm`; the input head is rewound in at most `t + 2` steps, on one more cell per tape. -/
public theorem ComputesInTimeAndSpace.computesTidily_tidy [DecidableEq Symbol]
    {tm : MultiTapeTM k Symbol State} {origin mark : Symbol} (hom : origin ≠ mark)
    {output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s) :
    (tidy tm origin mark).ComputesTidilyInTimeAndSpace input output (2 * t + 3 * s + 9)
      (8 * s) := by
  obtain ⟨p, hp0, hp, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  have hV c (hc : c ∈ p) i : c.workTapePos i ∈ p.visitedByTapeHead i :=
    p.mem_visitedByTapeHead.2 ⟨c, hc, rfl⟩
  -- the run of `tm`, tracked: the helpers mark intervals `[l i, r i]` of visited cells
  obtain ⟨P, hPh, hPlen, ⟨l, r, hPl, hinv⟩, hP⟩ := exists_runPath_track (origin := origin)
    (mark := mark) p hV
    (C := pairCfg (some tm.q₀) 1 (fun _ _ => none) (fun _ => helperTape origin mark 0 0)
      (fun _ => 0) [])
    ⟨0, 0, by rw [hp0]; rfl, fun i => ⟨le_rfl, le_rfl, by simp [hp0], by simp [hp0],
      by simpa [hp0] using hV _ p.head_mem i, by simp [hp0]⟩⟩
  rw [show p.last.state = none from hp] at hPl
  set x := p.last.workTapePos
  -- marking the cells under the heads extends the intervals to `[L i, R i]`, still visited
  set L : Fin k → ℤ := fun i => min (l i) (x i)
  set R : Fin k → ℤ := fun i => max (r i) (x i)
  have hLR i : Marked (p.visitedByTapeHead i) (p.last.workTapes i) (x i) (L i) (R i) :=
    (hinv i).step (hV _ p.last_mem i) (fun _ _ => rfl) (by simp)
  have h0 i : L i ≤ 0 ∧ 0 ≤ R i := ⟨(hLR i).le_zero, (hLR i).zero_le⟩
  have hn i : R i - L i + 1 ≤ s := by
    have := (Finset.card_le_card (hLR i).subset).trans
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs)
    rw [Int.card_Icc] at this
    lia
  -- every head of every phase stays in `S i`, two cells more than `tm` visits
  set S : Fin k → Finset ℤ := fun i => insert (L i - 1) (insert (R i + 1) (p.visitedByTapeHead i))
  have hS i : Finset.Icc (L i - 1) (R i + 1) ⊆ S i := by have := (hLR i).subset; grind
  have hS0 i : (0 : ℤ) ∈ S i := hS i (Finset.mem_Icc.mpr (by have := h0 i; lia))
  have hVS i : p.visitedByTapeHead i ⊆ S i :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hmem i z (hz : L i - 1 ≤ z ∧ z ≤ R i + 1) : z ∈ S i := hS i (Finset.mem_Icc.mpr hz)
  have hLx i : L i ≤ x i := min_le_right _ _
  have hxR i : x i ≤ R i := le_max_right _ _
  -- the phases before rewinding the input, joined
  have hq := exists_runPath_once (input := input) (ip := 1) (W := fun _ _ => none) (out := [])
    (y := fun _ => 0) (fun _ => some origin) 0 (fun _ => helperTape_zero (mark := mark))
    (fun _ => by simp) hS0 hS0
  have hq := exists_runPath_seq_mem (tm₁ := track tm mark) hq rfl ⟨P, hPh, hPl, hPlen.le,
    fun D hD j => (show Fin.append _ _ j ⊆ Fin.append S S j by
      cases j using Fin.addCases <;> simpa using hVS _) (hP D hD j)⟩
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_once
    (ip := p.last.inputPos) (out := p.last.output) (y := x) (fun h => some (h.getD mark)) 0
    (fun i => (hinv i).update_helperTape) (fun _ => by simp)
    (fun i => hVS i (hV _ p.last_mem i)) fun i => hVS i (hV _ p.last_mem i))
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_walkPairs
    (ip := p.last.inputPos) (out := p.last.output) (by decide)
    (m := fun i => (R i - x i + 1).toNat) (n := s)
    (fun i => by have := hn i; have := hLx i; lia) fun i => walks_right ⟨hLx i, hxR i⟩ (hS i))
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_once
    (ip := p.last.inputPos) (out := p.last.output) (W := p.last.workTapes)
    (H := fun i => helperTape origin mark (L i) (R i)) (x := fun i => R i + 1) (y := R) id (-1)
    (fun _ => Function.update_eq_self _ _) (fun _ => by simp)
    (fun i => hmem i (R i + 1) (by have := h0 i; lia))
    fun i => hmem i (R i) (by have := h0 i; lia))
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_walkPairs
    (ip := p.last.inputPos) (out := p.last.output) (by decide)
    (m := fun i => (R i - L i + 1).toNat) (n := s) (fun i => by have := hn i; lia)
    fun i => walks_erase hom (h0 i) (hLR i).blank (hS i))
  have hq := exists_runPath_seq_mem hq rfl (exists_runPath_walkPairs
    (ip := p.last.inputPos) (out := p.last.output) (by decide)
    (m := fun i => (1 - L i).toNat) (n := s)
    (fun i => by have := hn i; have := h0 i; lia) fun i => walks_home (h0 i) (hS i))
  obtain ⟨q, hqh, hql, hqt, hqS⟩ := exists_runPath_seq_mem hq rfl
    (exists_runPath_once (ip := p.last.inputPos) (out := p.last.output)
      (W := fun _ _ => none) (y := fun _ => 0) (fun _ => none) 0
      (fun _ => update_helperTape_zero (origin := origin) (mark := mark)) (fun _ => by simp)
      hS0 hS0)
  -- rewinding the input: its head moved at most `t` cells
  obtain ⟨pr, hrh, hrl, hrt, hrs⟩ := exists_runPath_rewindInput q.last
  obtain ⟨Q, hQh, hQl, hQt, hQs, -⟩ := exists_runPath_seq (p₀ := q) (p₁ := pr)
    (by rw [hql]; rfl) hrh
  rw [hql] at hrl hrt
  have hip := inputPos_last_runPath_le p
  simp only [hp0, MultiTapeNTM.initCfg, Cfg.init, Fin.val_one] at hip
  simp only [Cfg.mapState_inputPos, pairCfg_inputPos] at hrt
  refine computesTidily_iff.mpr ⟨Q,
    by rw [wordsCfg_eq_pairCfg]; exact hQh.trans (by rw [hqh]; rfl),
    by rw [wordsCfg_eq_pairCfg]; exact hQl.trans (by rw [hrl]; rfl),
    by change Q.length ≤ _; lia, ?_⟩
  calc Q.space ≤ q.space + pr.space := hQs
    _ ≤ ∑ j, (Fin.append S S j).card + (k + k) := add_le_add (q.space_le_sum_card hqS) hrs
    _ = 2 * ∑ i, (S i).card + 2 * k := by rw [Fin.sum_univ_add]; simp [two_mul]
    _ ≤ 2 * ∑ i, (p.spaceUsedByTape i + 2) + 2 * k := by
      gcongr with i
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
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
