/-
Copyright (c) 2026 Christian Reitwiessner and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Sum
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes

/-!
# Sequential composition of machines on shared tapes

`seq tm₀ tm₁` behaves like `tm₀` until `tm₀` would halt, at which point it continues as `tm₁`,
started in its initial state on the tapes as `tm₀` left them. The state space is
`State₀ ⊕ State₁`, and the *halting transition* of the first phase is mapped to the initial state
of the second, so the handoff costs no extra step.

At the specification level this is `transformsTapes_seq`: transformations compose, with the time
and space bounds adding. The postcondition of `TransformsTapes` is what makes the proof direct:
the first machine halts in a full `wordsCfg`, which is exactly a starting configuration for the
second.

## Main results

* `Turing.MultiTapeTM.seq`: the composed machine.
* `Turing.MultiTapeTM.exists_runPath_seq`: run paths compose, and the composed path visits only
  cells that the two paths visit.
* `Turing.MultiTapeTM.runsWithin_seq`: runs within given cells compose, their step bounds adding.
* `Turing.MultiTapeTM.transformsTapes_seq`: transformations compose, bounds adding.
* `Turing.MultiTapeTM.seqAll`: a family of machines run one after the other, and
  `Turing.MultiTapeTM.runsWithin_seqAll`: their runs compose.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State₀ State₁ : Type*} {input : List Symbol}

/-- The sequential composition of `tm₀` and `tm₁`: it behaves like `tm₀` until `tm₀` would halt,
at which point it switches to the initial state of `tm₁` and behaves like `tm₁`. The switch is
folded into the halting transition of `tm₀`, so it costs no step. -/
noncomputable abbrev seq (tm₀ : MultiTapeTM k Symbol State₀) (tm₁ : MultiTapeTM k Symbol State₁) :
    MultiTapeTM k Symbol (State₀ ⊕ State₁) :=
  combine tm₀ tm₁ (handOver tm₁.q₀) (Option.map .inr) (.inl tm₀.q₀)

variable {tm₀ : MultiTapeTM k Symbol State₀} {tm₁ : MultiTapeTM k Symbol State₁}

/-- **Sequential composition of runs.** A run path of `tm₀` to a halted configuration and a run path
of `tm₁` started where `tm₀` halted combine into a run path of `seq`: the first path up to its first
halted configuration, followed by the second. Time and space are bounded by the sums of the
component bounds, and the composed path visits only cells that they visit. -/
theorem exists_runPath_seq {p₀ : tm₀.RunPath input} (h₀ : p₀.last.Halted)
    {p₁ : tm₁.RunPath input} (h₁ : p₁.head = p₀.last.withState (some tm₁.q₀)) :
    ∃ p : (tm₀.seq tm₁).RunPath input, p.head = p₀.head.mapState (handOver tm₁.q₀) ∧
      p.last = p₁.last.mapState (Option.map .inr) ∧ p.length ≤ p₀.length + p₁.length ∧
      p.space ≤ p₀.space + p₁.space ∧
      ∀ i, p.visitedByTapeHead i ⊆ p₀.visitedByTapeHead i ∪ p₁.visitedByTapeHead i := by
  -- `seq` takes the running steps of `tm₀`, then the steps of `tm₁`
  obtain ⟨q₀, hh₀, hl₀, hlen₀, hmem₀⟩ := p₀.exists_running h₀
  let p : (tm₀.seq tm₁).RunPath input :=
    (q₀.map (combineLeftHom (handOver_some _))).smash (p₁.map combineRightHom)
    (by simp [hl₀, h₁, Cfg.mapState, Cfg.withState, show p₀.last.state = none from h₀])
  have hv : ∀ i, p.visitedByTapeHead i ⊆ p₀.visitedByTapeHead i ∪ p₁.visitedByTapeHead i := by
    intro i z hz
    obtain ⟨c, hc, rfl⟩ := p.mem_visitedByTapeHead.mp hz
    rcases RelSeries.mem_or_mem_of_mem_smash hc with hc | hc <;>
      obtain ⟨c', hc', rfl⟩ := RelSeries.exists_of_mem_map hc
    · exact Finset.mem_union_left _ (p₀.mem_visitedByTapeHead.mpr ⟨c', hmem₀ c' hc', rfl⟩)
    · exact Finset.mem_union_right _ (p₁.mem_visitedByTapeHead.mpr ⟨c', hc', rfl⟩)
  exact ⟨p, by simp [p, hh₀], by simp [p], by simp [p]; lia,
    (Finset.sum_le_sum fun i _ => (Finset.card_le_card (hv i)).trans
      (Finset.card_union_le _ _)).trans_eq Finset.sum_add_distrib, hv⟩

/-- **Sequential composition of runs.** A run of `tm₀` to a halted configuration and a run of `tm₁`
started where `tm₀` halted combine into a run of `seq`, and their step bounds add. -/
theorem runs_seq {c c' : Cfg k Symbol State₀ input} {c'' : Cfg k Symbol State₁ input} {t₀ t₁ : ℕ}
    (h₀ : tm₀.Runs c c' t₀) (hc' : c'.Halted) (h₁ : tm₁.Runs (c'.withState (some tm₁.q₀)) c'' t₁) :
    (tm₀.seq tm₁).Runs (c.mapState (handOver tm₁.q₀)) (c''.mapState (Option.map .inr))
      (t₀ + t₁) := by
  obtain ⟨p₀, rfl, rfl, ht₀⟩ := h₀
  obtain ⟨p₁, hh₁, rfl, ht₁⟩ := h₁
  obtain ⟨p, hh, hl, ht, -, -⟩ := exists_runPath_seq hc' hh₁
  exact ⟨p, hh, hl, by lia⟩

/-- **Sequential composition of runs within given cells.** A run of `tm₀` to a halted configuration
and a run of `tm₁` started where `tm₀` halted combine into a run of `seq` within the same cells,
and their step bounds add. -/
theorem runsWithin_seq {S : Fin k → Finset ℤ} {c c' : Cfg k Symbol State₀ input}
    {c'' : Cfg k Symbol State₁ input} {t₀ t₁ : ℕ} (h₀ : tm₀.RunsWithin S c c' t₀) (hc' : c'.Halted)
    (h₁ : tm₁.RunsWithin S (c'.withState (some tm₁.q₀)) c'' t₁) :
    (tm₀.seq tm₁).RunsWithin S (c.mapState (handOver tm₁.q₀)) (c''.mapState (Option.map .inr))
      (t₀ + t₁) := by
  obtain ⟨p₀, rfl, rfl, ht₀, hp₀⟩ := h₀
  obtain ⟨p₁, hh₁, rfl, ht₁, hp₁⟩ := h₁
  obtain ⟨p, hh, hl, ht, -, hv⟩ := exists_runPath_seq hc' hh₁
  refine ⟨p, hh, hl, by lia, fun d hd i => ?_⟩
  obtain h | h := Finset.mem_union.mp (hv i (p.mem_visitedByTapeHead.mpr ⟨d, hd, rfl⟩)) <;>
    obtain ⟨d', hd', hd⟩ := (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mp h
  exacts [hd ▸ hp₀ d' hd' i, hd ▸ hp₁ d' hd' i]

/-- **Sequential composition of transformations.** If the postcondition of the first
transformation implies the precondition of the second, the composed machine performs the two
transformations one after the other, with the time and space bounds adding and the emitted words
concatenating. -/
theorem transformsTapes_seq
    {P₀ P₁ : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q₀ Q₁ : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop}
    {t₀ s₀ t₁ s₁ : ℕ}
    (h₀ : TransformsTapes tm₀ P₀ Q₀ t₀ s₀) (h₁ : TransformsTapes tm₁ P₁ Q₁ t₁ s₁)
    (hmid : ∀ input ws ws' e, P₀ input ws → Q₀ input ws ws' e → P₁ input ws') :
    TransformsTapes (tm₀.seq tm₁) P₀
      (fun input ws ws'' e => ∃ ws' e₀ e₁, Q₀ input ws ws' e₀ ∧ Q₁ input ws' ws'' e₁ ∧
        e = e₀ ++ e₁)
      (t₀ + t₁) (s₀ + s₁) := by
  intro input ws out hP₀
  obtain ⟨ws', e₀, hQ₀, p₀, hh₀, hl₀, ht₀, hs₀⟩ := h₀ input ws out hP₀
  obtain ⟨ws'', e₁, hQ₁, p₁, hh₁, hl₁, ht₁, hs₁⟩ :=
    h₁ input ws' (out ++ e₀) (hmid input ws ws' e₀ hP₀ hQ₀)
  obtain ⟨p, hh, hl, ht, hs, _⟩ := exists_runPath_seq (p₀ := p₀) (p₁ := p₁)
    (by rw [hl₀]; rfl) (by simp [hh₁, hl₀])
  exact ⟨ws'', e₀ ++ e₁, ⟨ws', e₀, e₁, hQ₀, hQ₁, rfl⟩, p, by simp [hh, hh₀]; rfl,
    by simp [hl, hl₁], ht.trans (Nat.add_le_add ht₀ ht₁),
    hs.trans (Nat.add_le_add hs₀ hs₁)⟩

/-! ### Running a family of machines in turn -/

section SeqAll

universe u

variable {State : Type u}

/-- The states of `seqAll n m`: the states of each of its `n` machines, and one state for the
machine that does nothing when `n = 0`. -/
def SeqAllState (State : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => SeqAllState State n ⊕ State

instance SeqAllState.finite [Finite State] (n : ℕ) : Finite (SeqAllState State n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ n ih =>
    have := ih
    exact inferInstanceAs (Finite (SeqAllState State n ⊕ State))

/-- The machines `m 0, …, m (n - 1)` run one after the other on shared tapes, each started where
the previous one halted. With no machine at all it halts in one step and changes nothing. -/
noncomputable def seqAll : (n : ℕ) → (Fin n → MultiTapeTM k Symbol State) →
    MultiTapeTM k Symbol (SeqAllState State n)
  | 0, _ => ofTr PUnit.unit fun _ _ _ => ⟨0, fun _ => (none, 0), none, none⟩
  | n + 1, m => (seqAll n fun i => m i.castSucc).seq (m (Fin.last n))

/-- **Running a family of machines in turn.** If machine `m i` runs from the configuration `C i`
to the configuration `C (i + 1)` within `t i` steps, then `seqAll n m` runs from `C 0` to `C n`,
and the step bounds add. -/
theorem runsWithin_seqAll {σ : Type*} {n : ℕ} (m : Fin n → MultiTapeTM k Symbol State)
    (C : ℕ → Cfg k Symbol σ input) (t : Fin n → ℕ) {S : Fin k → Finset ℤ}
    (h : ∀ i : Fin n, (m i).RunsWithin S ((C i).withState (some (m i).q₀))
      ((C (i + 1)).withState none) (t i))
    (hS : ∀ i, (C 0).workTapePos i ∈ S i) :
    (seqAll n m).RunsWithin S ((C 0).withState (some (seqAll n m).q₀)) ((C n).withState none)
      (∑ i, t i + 1) := by
  induction n with
  | zero =>
    have h1 : (seqAll 0 m).RunsWithin S ((C 0).withState (some (seqAll 0 m).q₀))
        ((C 0).withState none) 1 := by
      refine MultiTapeNTM.RunsWithin.single ?_ hS hS
      simp only [MultiTapeNTM.Step, seqAll, ofTr, Cfg.withState_state, exists_eq_left']
      refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [Action.apply, Cfg.withState]
    exact h1.mono (fun _ => subset_rfl) (Nat.le_add_left 1 _)
  | succ n ih =>
    refine (runsWithin_seq (ih (fun i => m i.castSucc) (fun i => t i.castSucc)
      fun i => h i.castSucc) rfl (h (Fin.last n))).mono (fun _ => subset_rfl) ?_
    rw [Fin.sum_univ_castSucc]
    lia

end SeqAll

end Turing.MultiTapeTM
