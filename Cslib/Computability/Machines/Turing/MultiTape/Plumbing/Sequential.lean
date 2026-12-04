/-
Copyright (c) 2026 Christian Reitwiessner and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Finite.Sum
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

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
* `Turing.MultiTapeTM.Transforms.seq`: runs on tapes compose, their step bounds adding.
* `Turing.MultiTapeTM.transformsTapes_seq`: transformations compose, bounds adding.
* `Turing.MultiTapeTM.seqAll`: a family of machines run one after the other, and
  `Turing.MultiTapeTM.transforms_seqAll_extendTapes`: the run of one machine placed on each of
  several disjoint groups of tapes in turn.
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

/-- **Machines in sequence.** If `tm₀` transforms the tapes `d` into `d'` and `tm₁` transforms `d'`
into `d''`, then `tm₀.seq tm₁` transforms `d` into `d''`, and the step bounds add. -/
theorem Transforms.seq {S : Fin k → Finset ℤ} {d d' d'' : Tapes k Symbol input} {t₀ t₁ : ℕ}
    (h₀ : tm₀.Transforms S d d' t₀) (h₁ : tm₁.Transforms S d' d'' t₁) :
    (tm₀.seq tm₁).Transforms S d d'' (t₀ + t₁) := by
  obtain ⟨p₀, hh₀, hl₀, ht₀, hp₀⟩ := h₀
  obtain ⟨p₁, hh₁, hl₁, ht₁, hp₁⟩ := h₁
  obtain ⟨p, hh, hl, ht, -, hv⟩ := exists_runPath_seq (p₀ := p₀) (p₁ := p₁) (by rw [hl₀]; rfl)
    (by rw [hh₁, hl₀]; rfl)
  refine ⟨p, by rw [hh, hh₀]; rfl, by rw [hl, hl₁]; rfl, by lia, fun c hc i => ?_⟩
  obtain h | h := Finset.mem_union.mp (hv i (p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩)) <;>
    obtain ⟨c', hc', hc⟩ := (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mp h
  exacts [hc ▸ hp₀ c' hc' i, hc ▸ hp₁ c' hc' i]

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

open scoped Classical in
/-- **A machine on each of several disjoint groups of tapes in turn.** If `tm` transforms each
group of tapes of `D` into that group of `D'`, and `D'` is `D` on the remaining tapes, then the
machines `tm.extendTapes (e i)` run in turn transform `D` into `D'`, and the step bounds add. -/
theorem transforms_seqAll_extendTapes {n j : ℕ} {tm : MultiTapeTM j Symbol State}
    (e : Fin n → Fin j ↪ Fin k) (he : ∀ i i' a b, e i a = e i' b → i = i')
    {D D' : Tapes k Symbol input} {S : Fin n → Fin j → Finset ℤ} {T : Fin k → Finset ℤ}
    (t : Fin n → ℕ) (h : ∀ i, tm.Transforms (S i) (D.restrict (e i)) (D'.restrict (e i)) (t i))
    (hin : D'.inputPos = D.inputPos) (hout : D'.output = D.output)
    (hD : ∀ l, (∀ i, l ∉ Set.range (e i)) →
      D'.workTapes l = D.workTapes l ∧ D'.workTapePos l = D.workTapePos l)
    (hS : ∀ i a, S i a ⊆ T (e i a)) (hT : ∀ l, D.workTapePos l ∈ T l) :
    (seqAll n fun i => tm.extendTapes (e i)).Transforms T D D' (∑ i, t i + 1) := by
  induction n generalizing D' with
  | zero =>
    obtain rfl : D' = D :=
      Tapes.ext hin (funext fun l => (hD l nofun).1) (funext fun l => (hD l nofun).2) hout
    refine (MultiTapeNTM.RunsWithin.single ?_ hT hT).mono (fun _ => subset_rfl) (by lia)
    simp only [MultiTapeNTM.Step, seqAll, ofTr, Tapes.cfg_state, exists_eq_left']
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [Action.apply]
  | succ n ih =>
    -- the tapes when all groups but the last are done
    let M : Tapes k Symbol input := ⟨D.inputPos,
      fun l => if l ∈ Set.range (e (Fin.last n)) then D.workTapes l else D'.workTapes l,
      fun l => if l ∈ Set.range (e (Fin.last n)) then D.workTapePos l else D'.workTapePos l,
      D.output⟩
    have hne (i : Fin n) (a : Fin j) : e i.castSucc a ∉ Set.range (e (Fin.last n)) :=
      fun ⟨b, hb⟩ => (Fin.castSucc_lt_last i).ne' (he _ _ _ _ hb)
    have hM (i : Fin n) : M.restrict (e i.castSucc) = D'.restrict (e i.castSucc) :=
      Tapes.ext hin.symm (funext fun a => ite_eq_right (hne i a))
        (funext fun a => ite_eq_right (hne i a)) hout.symm
    have h₀ := ih (fun i => e i.castSucc)
      (fun _ _ _ _ hab => Fin.castSucc_injective _ (he _ _ _ _ hab)) (D' := M)
      (S := fun i => S i.castSucc) (fun i => t i.castSucc) (fun i => hM i ▸ h i.castSucc) rfl rfl
      (fun l hl => by
        by_cases hl' : l ∈ Set.range (e (Fin.last n))
        · simp [M, hl']
        · simpa [M, hl'] using hD l (Fin.lastCases hl' hl))
      fun i => hS i.castSucc
    have h₁ := Transforms.extendTapes (e (Fin.last n)) (D := M) (D' := D') (T := T)
      (by
        rw [show M.restrict (e (Fin.last n)) = D.restrict (e (Fin.last n)) from Tapes.ext rfl
          (funext fun a => ite_eq_left ⟨a, rfl⟩) (funext fun a => ite_eq_left ⟨a, rfl⟩) rfl]
        exact h (Fin.last n))
      (fun l hl => ⟨(ite_eq_right hl).symm, (ite_eq_right hl).symm⟩) (hS _)
      fun l _ => h₀.workTapePos_mem_right l
    exact (h₀.seq h₁).mono (fun _ => subset_rfl) (by rw [Fin.sum_univ_castSucc]; lia)

end SeqAll

end Turing.MultiTapeTM
