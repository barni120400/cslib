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
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sweep
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs

/-!
# Every computation can be made tidy

`tidy tm origin mark` runs `tm` and then clears its work tapes and returns every head to its start,
so it computes tidily whatever `tm` computes. Each work tape of `tm` gets a helper tape, and the two
form a pair in the sense of `Turing.MultiTapeTM.sweep`. The machine first writes `origin` on every
helper. It then runs `tm` on the work tapes while marking, on the helper of each tape, every cell
its head stands on (`track`). A head moves at most one cell per step, so the marked cells form an
interval around the origin, and the work tape is blank outside of it. The work tape alone cannot
tell where its contents end, since `tm` may leave blanks inside them, and a single mark cannot tell
where the origin is, hence the two symbols.

Cleaning then takes four sweeps: mark the cell under each head (the head may stand just outside
the interval), walk right to the end of the marks, walk left erasing the work tape and the marks,
and walk right to the origin, erasing it. Last, `Turing.MultiTapeTM.rewindInput` returns the input
head.

## Main definitions

* `Turing.MultiTapeTM.track`: `tm`, marking the cells its heads visit on helper tapes.
* `Turing.MultiTapeTM.tidy`: `tm`, followed by cleaning its tapes.

## Main results

* `Turing.MultiTapeTM.ComputesInTimeAndSpace.computesTidily_tidy`: a computation in time `t` and
  space `s` is a tidy computation of `tidy` in time `2 * t + 3 * s + 7` and space `6 * s`.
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
(`track`), mark the cells under the heads, walk right to the ends of the marks, walk left erasing
the work tapes and the marks, walk right to the origin and erase it, and rewind the input head. -/
@[expose] public noncomputable def tidy [DecidableEq Symbol] (tm : MultiTapeTM k Symbol State)
    (origin mark : Symbol) :=
  ((((((sweep (fun _ => false) id id 1 (fun _ => some origin) 0).seq (track tm mark)).seq
    (sweep (fun _ => false) id id 1 (fun h => some (h.getD mark)) 0)).seq
    (sweep Option.isSome id id 1 id (-1))).seq
    (sweep Option.isSome (fun _ => none) (fun h => if h = some origin then h else none) (-1) id
      0)).seq
    (sweep Option.isNone id id 1 (fun _ => none) 0)).seq
    ((rewindInput Symbol).extendTapes (noTapes (k + k)))

namespace Tidy

variable {origin mark : Symbol} {T T' W : ℤ → Option Symbol} {V S : Finset ℤ} {l r x x' : ℤ}

/-- A helper tape marking `[l, r]`: `origin` at `0` and `mark` on the other cells. -/
def helperTape (origin mark : Symbol) (l r z : ℤ) : Option Symbol :=
  if l ≤ z ∧ z ≤ r then some (if z = 0 then origin else mark) else none

lemma helperTape_zero :
    Function.update (fun _ => none) 0 (some origin) = helperTape origin mark 0 0 := by
  funext z
  grind [helperTape, Function.update_apply]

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
  grind [helperTape, Function.update_apply]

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

/-- Walking right from a head within the marks to their right end. -/
lemma walks_right (hx : l ≤ x ∧ x ≤ r) (hS : Finset.Icc (l - 1) (r + 1) ⊆ S) :
    Walks Option.isSome id id 1 id (-1) W (helperTape origin mark l r) W
      (helperTape origin mark l r) x r (r - x + 1).toNat S := by
  constructor <;> intros <;> (try funext z) <;> (try refine hS ?_) <;>
    grind [walked, helperTape, Function.update_apply, SignType.coe_zero, SignType.coe_one,
      SignType.coe_neg_one]

/-- Walking left from the right end of the marks past their left end, erasing the work tape and
every mark but the origin. -/
lemma walks_erase [DecidableEq Symbol] (hom : origin ≠ mark) (h0 : l ≤ 0 ∧ 0 ≤ r)
    (hW : ∀ z, W z ≠ none → l ≤ z ∧ z ≤ r) (hS : Finset.Icc (l - 1) (r + 1) ⊆ S) :
    Walks Option.isSome (fun _ => none) (fun h => if h = some origin then h else none) (-1) id 0 W
      (helperTape origin mark l r) (fun _ => none) (helperTape origin mark 0 0) r (l - 1)
      (r - l + 1).toNat S := by
  constructor <;> intros <;> (try funext z) <;> (try refine hS ?_) <;>
    grind [walked, helperTape, Function.update_apply, SignType.coe_zero, SignType.coe_one,
      SignType.coe_neg_one]

/-- Walking right from left of the marks to the origin, and erasing it. -/
lemma walks_home (h0 : l ≤ 0 ∧ 0 ≤ r) (hS : Finset.Icc (l - 1) (r + 1) ⊆ S) :
    Walks Option.isNone id id 1 (fun _ => none) 0 (fun _ => none) (helperTape origin mark 0 0)
      (fun _ => none) (fun _ => none) (l - 1) 0 (1 - l).toNat S := by
  constructor <;> intros <;> (try funext z) <;> (try refine hS ?_) <;>
    grind [walked, helperTape, Function.update_apply, SignType.coe_zero, SignType.coe_one,
      SignType.coe_neg_one]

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
  exact pairCfg_workTapePos_mem.mpr hc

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

/-- **Tracking a run.** A run of `tm` with its heads in `V` lifts to a run of `track tm mark` of
the same length within `V`, ending in a configuration that tracks its end. -/
lemma runsWithin_track (p : tm.RunPath input) (hV : ∀ c ∈ p, ∀ i, c.workTapePos i ∈ V i)
    (hC : Tracks origin mark V p.head C) :
    ∃ C', (track tm mark).RunsWithin C C' p.length (Fin.append V V) ∧
      Tracks origin mark V p.last C' := by
  induction p using RelSeries.inductionOn' with
  | singleton c => exact ⟨C, .refl (hC.workTapePos_mem (hV c ⟨0, rfl⟩)), hC⟩
  | snoc p c h ih =>
    have hV' d (hd : d ∈ p) := hV d (RelSeries.mem_snoc.mpr (.inl hd))
    obtain ⟨C', hrun, hC'⟩ := ih hV' (by simpa using hC)
    obtain ⟨C'', hstep, hC''⟩ := hC'.step h (hV' _ p.last_mem)
    exact ⟨C'', by simpa using hrun.trans (.single hstep (hC'.workTapePos_mem (hV' _ p.last_mem))
      (hC''.workTapePos_mem (hV c (RelSeries.mem_snoc.mpr (.inr rfl))))), by simpa using hC''⟩

/-- Blank word tapes, as pairs of tapes. -/
lemma wordsCfg_eq_pairCfg (q : Option State) (out : List Symbol) :
    wordsCfg input q (fun _ : Fin (k + k) => []) out =
      pairCfg q 1 (fun _ _ => none) (fun _ _ => none) (fun _ => 0) out :=
  eq_pairCfg rfl rfl (by simp [wordsCfg]) (by simp [wordsCfg]) (by simp) (by simp) rfl

variable {ip : Fin (input.length + 2)} {W H H' : Fin k → ℤ → Option Symbol} {x : Fin k → ℤ}
  {out : List Symbol}

/-- A sweep in which no pair walks rewrites the helper cell under each head by `g`, in one step. -/
lemma mark_runsWithin (g : Option Symbol → Option Symbol)
    (hH : ∀ i, Function.update (H i) (x i) (g (H i (x i))) = H' i) (hS : ∀ i, x i ∈ S i) :
    (sweep (fun _ => false) id id 1 g 0).RunsWithin (pairCfg (some ()) ip W H x out)
      (pairCfg none ip W H' x out) 1 (Fin.append S S) := by
  obtain rfl : H' = _ := funext fun i => (hH i).symm
  simpa using sweep_runsWithin_one (e := 0) (fun _ => rfl) hS (by simpa using hS)

end Tidy

open Tidy in
/-- **Every computation can be made tidy.** If `tm` computes `output` from `input` in time `t` and
space `s`, then `tidy tm origin mark` computes it tidily in time `2 * t + 3 * s + 7` and space
`6 * s`. The marked interval of each tape lies within the cells `tm` visits, so the three walks
take at most `s + 1` steps each, and each pair of tapes visits at most two cells more than the
tape of `tm`; the input head is rewound in at most `t + 2` steps. -/
public theorem ComputesInTimeAndSpace.computesTidily_tidy [DecidableEq Symbol]
    {tm : MultiTapeTM k Symbol State} {origin mark : Symbol} (hom : origin ≠ mark)
    {output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s) :
    (tidy tm origin mark).ComputesTidilyInTimeAndSpace input output (2 * t + 3 * s + 7)
      (6 * s) := by
  obtain ⟨p, hp0, hp, rfl, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  have hV c (hc : c ∈ p) i : c.workTapePos i ∈ p.visitedByTapeHead i :=
    p.mem_visitedByTapeHead.2 ⟨c, hc, rfl⟩
  -- the run of `tm`, tracked: the helpers mark intervals `[l i, r i]` of visited cells
  obtain ⟨_, h₁, l, r, rfl, hinv⟩ := runsWithin_track (origin := origin) (mark := mark) p hV
    (C := pairCfg (some tm.q₀) 1 (fun _ _ => none) (fun _ => helperTape origin mark 0 0)
      (fun _ => 0) [])
    ⟨0, 0, by rw [hp0]; rfl, fun i => ⟨le_rfl, le_rfl, by simp [hp0], by simp [hp0],
      by simpa [hp0] using hV _ p.head_mem i, by simp [hp0]⟩⟩
  rw [show p.last.state = none from hp] at h₁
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
  obtain ⟨Q, hQh, hQl, hQt, hQS⟩ :=
    ((((((mark_runsWithin (input := input) (ip := 1) (W := fun _ _ => none) (out := [])
      (fun _ => some origin) (fun _ => helperTape_zero) hS0).seq rfl
    (h₁.mono le_rfl fun j => by cases j using Fin.addCases <;> simpa using hVS _)).seq rfl
    (mark_runsWithin (fun h => some (h.getD mark)) (fun i => (hinv i).update_helperTape)
      fun i => hVS i (hV _ p.last_mem i))).seq rfl
    (sweep_runsWithin (by decide) (m := fun i => (R i - x i + 1).toNat) (n := s)
      (fun i => by have := hn i; have := (hLR i).le_pos; lia)
      fun i => walks_right ⟨min_le_right _ _, le_max_right _ _⟩ (hS i))).seq rfl
    (sweep_runsWithin (by decide) (m := fun i => (R i - L i + 1).toNat) (n := s)
      (fun i => by have := hn i; lia)
      fun i => walks_erase hom (h0 i) (hLR i).blank (hS i))).seq rfl
    (sweep_runsWithin (by decide) (m := fun i => (1 - L i).toNat) (n := s)
      (fun i => by have := hn i; have := h0 i; lia) fun i => walks_home (h0 i) (hS i))).seq rfl
    ((runsWithin_rewindInput (pairCfg none p.last.inputPos (fun _ _ => none) (fun _ _ => none)
      (fun _ => 0) p.last.output)).mono le_rfl
      fun j => Finset.singleton_subset_iff.mpr (pairCfg_workTapePos_mem.mpr hS0 j))
  -- the input head moved at most `t` cells
  have hip := inputPos_last_runPath_le p
  simp only [hp0, MultiTapeNTM.initCfg, Cfg.init, Fin.val_one] at hip
  simp only [pairCfg_inputPos] at hQt
  refine computesTidily_iff.mpr ⟨Q, by rw [wordsCfg_eq_pairCfg]; exact hQh,
    by rw [wordsCfg_eq_pairCfg]; exact hQl, by change Q.length ≤ _; lia, ?_⟩
  calc Q.space ≤ ∑ j, (Fin.append S S j).card := Q.space_le_sum_card hQS
    _ = 2 * ∑ i, (S i).card := by rw [Fin.sum_univ_add]; simp [two_mul]
    _ ≤ 2 * ∑ i, (p.spaceUsedByTape i + 2) := by
      gcongr with i
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    _ = 2 * (p.space + 2 * k) := by
      simp [Finset.sum_add_distrib, MultiTapeNTM.RunPath.space, mul_comm]
    _ ≤ 6 * s := by have := h.2.2.numTapes_le; lia

/-- **Every computable function is computable tidily**, in time `2 * t + 3 * s + 7` and space
`6 * s`. -/
public theorem ComputableInTimeAndSpace.computableTidilyInTimeAndSpace {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) :
    ComputableTidilyInTimeAndSpace f encIn encOut (fun a => 2 * t a + 3 * s a + 7)
      (fun a => 6 * s a) :=
  let ⟨k, _, _, tm, htm⟩ := h
  ⟨k + k, _, inferInstance, tidy tm false true,
    fun a => (htm a).computesTidily_tidy Bool.false_ne_true⟩

end Turing.MultiTapeTM
