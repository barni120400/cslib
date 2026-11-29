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

* `once g d` takes a single step: it rewrites the helper cell under each head by `g`, moves every
  pair by `d` and halts.
* `walkOver d marked` moves every pair in direction `d` as long as the helper cell under its head
  is marked, or as long as it is blank, and halts once every pair has reached a cell of the other
  kind. It may erase the cells it passes. It is `walkPairs`, the walk for any condition on the
  helper symbol and any rewriting of the cells passed, with these choices.

## Main definitions

* `Turing.MultiTapeTM.pairCfg`: a configuration of `k` pairs of tapes.
* `Turing.MultiTapeTM.once`: the machine of a single step.
* `Turing.MultiTapeTM.walkPairs`, `Turing.MultiTapeTM.walkOver`: the walking machine.
* `Turing.MultiTapeTM.walked`: a tape after a walk that rewrites the cells it leaves.
* `Turing.MultiTapeTM.Walks`: what the walking machine does to one pair.

## Main results

* `Turing.MultiTapeTM.exists_runPath_once`: the run of `once`, of one step.
* `Turing.MultiTapeTM.exists_runPath_walkPairs`: if every pair walks at most `n` cells, the walk
  has a run path to the walked tapes of at most `n + 1` steps.
-/

@[expose] public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The configuration of `k` pairs of tapes: work tape `i` holds `W i`, its helper holds `H i`, and
both heads of pair `i` stand at `x i`. -/
@[simps -fullyApplied]
def pairCfg (q : Option State) (ip : Fin (input.length + 2)) (W H : Fin k → ℤ → Option Symbol)
    (x : Fin k → ℤ) (out : List Symbol) : Cfg (k + k) Symbol State input :=
  ⟨q, ip, Fin.append W H, Fin.append x x, out⟩

variable {q : Option State} {ip : Fin (input.length + 2)} {W H W' H' : Fin k → ℤ → Option Symbol}
  {x y : Fin k → ℤ} {out : List Symbol} {S : Fin k → Finset ℤ}

/-- A configuration is a configuration of pairs if it agrees with it on every tape of every
pair. -/
lemma eq_pairCfg {c : Cfg (k + k) Symbol State input} (hq : c.state = q) (hip : c.inputPos = ip)
    (hW : ∀ i, c.workTapes (Fin.castAdd k i) = W i) (hH : ∀ i, c.workTapes (Fin.natAdd k i) = H i)
    (hx : ∀ i, c.workTapePos (Fin.castAdd k i) = x i)
    (hx' : ∀ i, c.workTapePos (Fin.natAdd k i) = x i) (hout : c.output = out) :
    c = pairCfg q ip W H x out :=
  Cfg.ext hq hip (funext <| Fin.addCases (by simpa using hW) (by simpa using hH))
    (funext <| Fin.addCases (by simpa using hx) (by simpa using hx')) hout

/-- Both heads of every pair, which stand at `x`, are in `S` exactly when the position of every
pair is. -/
lemma forall_append_mem_append :
    (∀ l, Fin.append x x l ∈ Fin.append S S l) ↔ ∀ i, x i ∈ S i :=
  ⟨fun h i => by simpa using h (Fin.castAdd k i),
    fun h => Fin.addCases (by simpa using h) (by simpa using h)⟩

/-- The machine of a single step: it rewrites the helper cell under each head by `g`, moves every
pair by `d` and halts. -/
def once (g : Option Symbol → Option Symbol) (d : SignType) : MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ w =>
    ⟨0, Fin.append (fun _ => (none, d)) fun i => (some (g (w (Fin.natAdd k i))), d), none, none⟩

/-- The walking machine. Every pair that reads a helper symbol `h` with `go h` writes `fW` of its
work symbol and `fH h`, and moves by `d`; the other pairs wait. Once no pair goes, the machine
halts. -/
def walkPairs (go : Option Symbol → Bool) (fW fH : Option Symbol → Option Symbol) (d : SignType) :
    MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ w =>
    let h i := w (Fin.natAdd k i)
    ⟨0, Fin.append (fun i => if go (h i) then (some (fW (w (Fin.castAdd k i))), d) else (none, 0))
      fun i => if go (h i) then (some (fH (h i)), d) else (none, 0), none,
      if ∀ i, go (h i) = false then none else some ()⟩

/-- The walk over the cells of one kind. Every pair moves in direction `d` as long as the helper
cell under its head is marked (`marked = true`) or as long as it is blank (`marked = false`), and
the machine halts once every pair has reached a cell of the other kind. With `erase = some s`, a
pair also blanks the cells it passes on both tapes, except helper cells that hold `s`. -/
abbrev walkOver [DecidableEq Symbol] (d : SignType) (marked : Bool)
    (erase : Option Symbol := none) : MultiTapeTM (k + k) Symbol Unit :=
  walkPairs (bif marked then Option.isSome else Option.isNone)
    (match erase with | none => id | some _ => fun _ => none)
    (match erase with | none => id | some s => fun h => if h = some s then h else none) d

variable {go : Option Symbol → Bool} {g fW fH : Option Symbol → Option Symbol} {d e : SignType}

/-- A step of `once` rewrites the helper cell under each head, moves every pair and halts. -/
lemma step_once : (once g e).step (pairCfg (some ()) ip W H x out) =
    pairCfg none ip W (fun i => Function.update (H i) (x i) (g (H i (x i))))
      (fun i => x i + e) out := by
  rw [step_of_state rfl]
  simp only [once, tr_ofTr, Cfg.workTapeSymbols, pairCfg_workTapes, pairCfg_workTapePos,
    Fin.append_right]
  refine eq_pairCfg rfl (by simp [Action.apply]) ?_ ?_ ?_ ?_ (by simp [Action.apply]) <;>
    intro i <;> simp [Action.apply]

/-- **The run of `once`.** In one step the helper cell under each head is rewritten by `g` and
every pair moves by `e`. -/
theorem exists_runPath_once (g : Option Symbol → Option Symbol) (e : SignType)
    (hH : ∀ i, Function.update (H i) (x i) (g (H i (x i))) = H' i) (hy : ∀ i, x i + e = y i)
    (hS : ∀ i, x i ∈ S i) (hS' : ∀ i, y i ∈ S i) :
    ∃ p : (once g e).RunPath input, p.head = pairCfg (some ()) ip W H x out ∧
      p.last = pairCfg none ip W H' y out ∧ p.length ≤ 1 ∧
      ∀ c ∈ p, ∀ l, c.workTapePos l ∈ Fin.append S S l := by
  obtain rfl : H' = _ := funext fun i => (hH i).symm
  obtain rfl : y = _ := funext fun i => (hy i).symm
  refine ⟨(RelSeries.singleton _ (pairCfg (some ()) ip W H x out)).snoc _
    (show ((RelSeries.singleton _ _).last, _) ∈ _ from step_iff.mpr step_once),
    by simp, by simp, by simp, fun _ hc => ?_⟩
  rcases RelSeries.mem_snoc.mp hc with ⟨_, rfl⟩ | rfl
  exacts [forall_append_mem_append.mpr hS, forall_append_mem_append.mpr hS']

/-- **A step of the walk.** Every pair that goes rewrites its cells by `fW` and `fH` and moves by
`d`, and the machine halts if no pair goes. -/
lemma step_walkPairs : (walkPairs go fW fH d).step (pairCfg (some ()) ip W H x out) =
    pairCfg (if ∀ i, go (H i (x i)) = false then none else some ()) ip
      (fun i => if go (H i (x i)) then Function.update (W i) (x i) (fW (W i (x i))) else W i)
      (fun i => if go (H i (x i)) then Function.update (H i) (x i) (fH (H i (x i))) else H i)
      (fun i => if go (H i (x i)) then x i + d else x i) out := by
  rw [step_of_state rfl]
  simp only [walkPairs, tr_ofTr, Cfg.workTapeSymbols, pairCfg_workTapes, pairCfg_workTapePos,
    Fin.append_right, Fin.append_left]
  refine eq_pairCfg rfl (by simp [Action.apply]) ?_ ?_ ?_ ?_ (by simp [Action.apply]) <;>
    intro i <;> by_cases h : go (H i (x i)) <;> simp [Action.apply, h]

variable {f : Option Symbol → Option Symbol} {T : ℤ → Option Symbol} {z : ℤ} {n : ℕ}

/-- The tape `T` after walking `n` cells from `z` in direction `d`, rewriting each cell left by
`f`. -/
def walked (d : SignType) (f : Option Symbol → Option Symbol) (z : ℤ) (n : ℕ)
    (T : ℤ → Option Symbol) (u : ℤ) : Option Symbol :=
  if 0 ≤ d * (u - z) ∧ d * (u - z) < n then f (T u) else T u

@[simp] lemma walked_zero : walked d f z 0 T = T := by
  funext u
  simp [walked]

@[simp] lemma walked_id : walked d id z n T = T := by
  funext u
  simp [walked]

private lemma walked_self (hd : d ≠ 0) : walked d f z n T (z + d * n) = T (z + d * n) := by
  rcases d <;> simp_all [walked]

private lemma walked_succ (hd : d ≠ 0) :
    walked d f z (n + 1) T =
      Function.update (walked d f z n T) (z + d * n) (f (walked d f z n T (z + d * n))) := by
  funext u
  rw [walked_self hd]
  rcases d <;> simp_all [walked, Function.update_apply] <;> split_ifs <;> grind

/-- **What the walk does to one pair.** A pair with work tape `W`, helper `H` and heads at `z` reads
helper symbols satisfying `go` on its first `m` cells in direction `d` and fails `go` on the next,
where it stops. This leaves it with the tapes `W'` and `H'` and its heads at `z'`. The cells it
walks over and the cell it stops on are in `S`. -/
structure Walks (go : Option Symbol → Bool) (fW fH : Option Symbol → Option Symbol) (d : SignType)
    (W H W' H' : ℤ → Option Symbol) (z z' : ℤ) (m : ℕ) (S : Finset ℤ) : Prop where
  /-- the helper satisfies `go` on the first `m` cells -/
  walk : ∀ j < m, go (H (z + d * j))
  /-- the helper fails `go` on the next cell -/
  stop : go (H (z + d * m)) = false
  /-- the work tape, rewritten by `fW` on the cells walked over -/
  work : walked d fW z m W = W'
  /-- the helper, rewritten by `fH` on the cells walked over -/
  helper : walked d fH z m H = H'
  /-- the heads stop after `m` cells -/
  pos : z + d * m = z'
  /-- the cells walked over, and the next, are in `S` -/
  mem : ∀ j ≤ m, z + d * j ∈ S

/-- **The run of the walk.** If pair `i` walks `m i ≤ n` cells, `walkPairs` has a run path of at
most `n + 1` steps to the tapes and heads its pairs are left with, along which the heads stay in
`S`. -/
theorem exists_runPath_walkPairs (hd : d ≠ 0) {m : Fin k → ℕ} {n : ℕ} (hn : ∀ i, m i ≤ n)
    (h : ∀ i, Walks go fW fH d (W i) (H i) (W' i) (H' i) (x i) (y i) (m i) (S i)) :
    ∃ p : (walkPairs go fW fH d).RunPath input, p.head = pairCfg (some ()) ip W H x out ∧
      p.last = pairCfg none ip W' H' y out ∧ p.length ≤ n + 1 ∧
      ∀ c ∈ p, ∀ l, c.workTapePos l ∈ Fin.append S S l := by
  obtain rfl : W' = _ := funext fun i => (h i).work.symm
  obtain rfl : H' = _ := funext fun i => (h i).helper.symm
  obtain rfl : y = _ := funext fun i => (h i).pos.symm
  -- the tapes and heads after `j` steps: pair `i` has walked `min j (m i)` cells
  let c (q : Option Unit) (j : ℕ) : Cfg (k + k) Symbol Unit input := pairCfg q ip
    (fun i => walked d fW (x i) (min j (m i)) (W i))
    (fun i => walked d fH (x i) (min j (m i)) (H i)) (fun i => x i + d * (min j (m i) : ℕ)) out
  have hgo j i : go (walked d fH (x i) (min j (m i)) (H i) (x i + d * (min j (m i) : ℕ))) =
      decide (j < m i) := by
    rw [walked_self hd]
    by_cases hj : j < m i
    · simpa [hj, min_eq_left hj.le] using (h i).walk j hj
    · simpa [hj, min_eq_right (not_lt.mp hj)] using (h i).stop
  have hc q j : ∀ l, (c q j).workTapePos l ∈ Fin.append S S l :=
    forall_append_mem_append.mpr fun i => (h i).mem _ (min_le_right _ _)
  -- while some pair walks, a step leads from `j` to `j + 1`
  have hrun j (hj : j ≤ Finset.univ.sup m) : ∃ p : (walkPairs go fW fH d).RunPath input,
      p.head = c (some ()) 0 ∧ p.last = c (some ()) j ∧ p.length = j ∧
      ∀ c ∈ p, ∀ l, c.workTapePos l ∈ Fin.append S S l := by
    induction j with
    | zero => exact ⟨.singleton _ (c _ 0), rfl, rfl, rfl, fun _ ⟨_, hc'⟩ => hc' ▸ hc _ 0⟩
    | succ j ih =>
      obtain ⟨i₀, -, hi₀⟩ := Finset.lt_sup_iff.mp (Nat.lt_of_succ_le hj)
      obtain ⟨p, hh, hl, hlen, hp⟩ := ih (by lia)
      have hstep : (walkPairs go fW fH d).Step p.last (c (some ()) (j + 1)) := by
        rw [hl, step_iff, step_walkPairs, ite_eq_right fun h => by simpa [hgo, hi₀] using h i₀]
        -- a pair that goes has walked one more cell, the others as many as before
        have hmin i : min (j + 1) (m i) = if j < m i then min j (m i) + 1 else min j (m i) := by
          split_ifs <;> lia
        simp only [c, hgo, hmin, decide_eq_true_eq]
        congr 1 <;> funext i <;> by_cases hjm : j < m i <;>
          simp [hjm, walked_succ hd, mul_add, add_assoc]
      exact ⟨p.snoc _ hstep, by simpa using hh, by simp, by simp [hlen], fun _ hc' =>
        (RelSeries.mem_snoc.mp hc').elim (hp _) (· ▸ hc _ (j + 1))⟩
  -- once every pair has stopped, the machine halts in one more step, changing nothing
  obtain ⟨p, hh, hl, hlen, hp⟩ := hrun _ le_rfl
  have hm i : min (Finset.univ.sup m) (m i) = m i :=
    min_eq_right (Finset.le_sup (f := m) (Finset.mem_univ i))
  have hstep : (walkPairs go fW fH d).Step p.last (c none (Finset.univ.sup m)) := by
    have hstop i : go (walked d fH (x i) (m i) (H i) (x i + d * m i)) = false := by
      simpa [walked_self hd] using (h i).stop
    rw [hl, step_iff, step_walkPairs]
    simp [c, hm, hstop]
  exact ⟨p.snoc _ hstep, by simpa [c] using hh, by simp [c, hm], by simpa [hlen] using hn,
    fun _ hc' => (RelSeries.mem_snoc.mp hc').elim (hp _) (· ▸ hc _ _)⟩

end Turing.MultiTapeTM
