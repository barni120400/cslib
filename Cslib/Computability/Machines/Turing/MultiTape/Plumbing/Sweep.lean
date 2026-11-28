/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
public import Cslib.Foundations.Data.Fin.Tuple

/-!
# Sweeping pairs of work tapes

A machine with `k + k` work tapes groups them into `k` pairs: the work tape `Fin.castAdd k i` and
its helper tape `Fin.natAdd k i`, whose heads move together. `sweep go fW fH d gH e` walks every
pair in direction `d` while the helper symbol under it satisfies `go`, rewriting the work cell by
`fW` and the helper cell by `fH` on the way. A pair whose helper fails `go` waits, so the pairs may
stop at different times. Once all of them have stopped, every pair rewrites its helper cell by `gH`
and moves by `e`, and the machine halts.

## Main definitions

* `Turing.MultiTapeTM.pairCfg`: a configuration of `k` pairs of tapes.
* `Turing.MultiTapeTM.sweep`: the sweeping machine.
* `Turing.MultiTapeTM.walked`: a tape after a walk that rewrites the cells it leaves.
* `Turing.MultiTapeTM.Walks`: what the sweep does to one pair.

## Main results

* `Turing.MultiTapeTM.step_sweep`: a step of the sweep.
* `Turing.MultiTapeTM.exists_runPath_sweep`: if every pair walks at most `n` cells, the machine has
  a run path to the walked tapes of at most `n + 1` steps.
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

/-- The sweeping machine. While some pair reads a helper symbol `h` with `go h`, every such pair
writes `fW` of its work symbol and `fH h`, and moves by `d`; the other pairs wait. Once no pair
goes, every pair writes `gH h` on its helper and moves by `e`, and the machine halts. -/
def sweep (go : Option Symbol → Bool) (fW fH : Option Symbol → Option Symbol) (d : SignType)
    (gH : Option Symbol → Option Symbol) (e : SignType) : MultiTapeTM (k + k) Symbol Unit :=
  ofTr () fun _ _ w =>
    let h i := w (Fin.natAdd k i)
    if ∀ i, go (h i) = false then
      ⟨0, Fin.append (fun _ => (none, e)) fun i => (some (gH (h i)), e), none, none⟩
    else
      ⟨0, Fin.append (fun i => if go (h i) then (some (fW (w (Fin.castAdd k i))), d) else (none, 0))
        fun i => if go (h i) then (some (fH (h i)), d) else (none, 0), none, some ()⟩

variable {go : Option Symbol → Bool} {fW fH gH : Option Symbol → Option Symbol} {d e : SignType}

/-- **A step of the sweep.** If no pair goes, every pair rewrites its helper cell by `gH` and moves
by `e`, and the machine halts. Otherwise every pair that goes rewrites its cells by `fW` and `fH`
and moves by `d`. -/
lemma step_sweep : (sweep go fW fH d gH e).step (pairCfg (some ()) ip W H x out) =
    if ∀ i, go (H i (x i)) = false then
      pairCfg none ip W (fun i => Function.update (H i) (x i) (gH (H i (x i))))
        (fun i => x i + e) out
    else pairCfg (some ()) ip
      (fun i => if go (H i (x i)) then Function.update (W i) (x i) (fW (W i (x i))) else W i)
      (fun i => if go (H i (x i)) then Function.update (H i) (x i) (fH (H i (x i))) else H i)
      (fun i => if go (H i (x i)) then x i + d else x i) out := by
  rw [step_of_state rfl]
  simp only [sweep, tr_ofTr, Cfg.workTapeSymbols, pairCfg_workTapes, pairCfg_workTapePos,
    Fin.append_right, Fin.append_left]
  split_ifs <;>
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

/-- **What a sweep does to one pair.** A pair with work tape `W`, helper `H` and heads at `z` reads
helper symbols satisfying `go` on its first `m` cells in direction `d` and fails `go` on the next,
so the sweep leaves it with the tapes `W'` and `H'` and its heads at `z'`. The cells it walks over
and the cell it ends on are in `S`. -/
structure Walks (go : Option Symbol → Bool) (fW fH : Option Symbol → Option Symbol) (d : SignType)
    (gH : Option Symbol → Option Symbol) (e : SignType) (W H W' H' : ℤ → Option Symbol)
    (z z' : ℤ) (m : ℕ) (S : Finset ℤ) : Prop where
  /-- the helper satisfies `go` on the first `m` cells -/
  walk : ∀ j < m, go (H (z + d * j))
  /-- the helper fails `go` on the next cell -/
  stop : go (H (z + d * m)) = false
  /-- the work tape, rewritten by `fW` on the cells walked over -/
  work : walked d fW z m W = W'
  /-- the helper, rewritten by `fH` on the cells walked over and by `gH` on the next -/
  helper : Function.update (walked d fH z m H) (z + d * m) (gH (H (z + d * m))) = H'
  /-- the heads move by `e` from the cell they stop on -/
  pos : z + d * m + e = z'
  /-- the cells walked over, and the next, are in `S` -/
  mem : ∀ j ≤ m, z + d * j ∈ S
  /-- the cell the heads end on is in `S` -/
  mem_pos : z' ∈ S

/-- **The run of a sweep.** If pair `i` walks `m i ≤ n` cells, the sweep has a run path of at most
`n + 1` steps to the tapes and heads its pairs are left with, along which the heads stay in `S`. -/
theorem exists_runPath_sweep (hd : d ≠ 0) {m : Fin k → ℕ} {n : ℕ} (hn : ∀ i, m i ≤ n)
    (h : ∀ i, Walks go fW fH d gH e (W i) (H i) (W' i) (H' i) (x i) (y i) (m i) (S i)) :
    ∃ p : (sweep go fW fH d gH e).RunPath input, p.head = pairCfg (some ()) ip W H x out ∧
      p.last = pairCfg none ip W' H' y out ∧ p.length ≤ n + 1 ∧
      ∀ c ∈ p, ∀ l, c.workTapePos l ∈ Fin.append S S l := by
  obtain rfl : W' = _ := funext fun i => (h i).work.symm
  obtain rfl : H' = _ := funext fun i => (h i).helper.symm
  obtain rfl : y = _ := funext fun i => (h i).pos.symm
  -- the configuration after `j` steps, while some pair walks: pair `i` has walked `min j (m i)`
  let c (j : ℕ) : Cfg (k + k) Symbol Unit input := pairCfg (some ()) ip
    (fun i => walked d fW (x i) (min j (m i)) (W i))
    (fun i => walked d fH (x i) (min j (m i)) (H i)) (fun i => x i + d * (min j (m i) : ℕ)) out
  have hgo j i : go (walked d fH (x i) (min j (m i)) (H i) (x i + d * (min j (m i) : ℕ))) =
      decide (j < m i) := by
    rw [walked_self hd]
    by_cases hj : j < m i
    · simpa [hj, min_eq_left hj.le] using (h i).walk j hj
    · simpa [hj, min_eq_right (not_lt.mp hj)] using (h i).stop
  have hc j : ∀ l, (c j).workTapePos l ∈ Fin.append S S l :=
    forall_append_mem_append.mpr fun i => (h i).mem _ (min_le_right _ _)
  have hrun j (hj : j ≤ Finset.univ.sup m) : ∃ p : (sweep go fW fH d gH e).RunPath input,
      p.head = c 0 ∧ p.last = c j ∧ p.length = j ∧
      ∀ c ∈ p, ∀ l, c.workTapePos l ∈ Fin.append S S l := by
    induction j with
    | zero => exact ⟨.singleton _ (c 0), rfl, rfl, rfl, fun _ ⟨_, hc'⟩ => hc' ▸ hc 0⟩
    | succ j ih =>
      obtain ⟨i₀, -, hi₀⟩ := Finset.lt_sup_iff.mp (Nat.lt_of_succ_le hj)
      obtain ⟨p, hh, hl, hlen, hp⟩ := ih (by lia)
      have hstep : (sweep go fW fH d gH e).Step p.last (c (j + 1)) := by
        rw [hl, step_iff, step_sweep, ite_eq_right fun h => by simpa [hgo, hi₀] using h i₀]
        -- a pair that goes has walked one more cell, the others as many as before
        have hmin i : min (j + 1) (m i) = if j < m i then min j (m i) + 1 else min j (m i) := by
          split_ifs <;> lia
        simp only [c, hgo, hmin, decide_eq_true_eq]
        congr 1 <;> funext i <;> by_cases hjm : j < m i <;>
          simp [hjm, walked_succ hd, mul_add, add_assoc]
      exact ⟨p.snoc _ hstep, by simpa using hh, by simp, by simp [hlen], fun _ hc' =>
        (RelSeries.mem_snoc.mp hc').elim (hp _) (· ▸ hc (j + 1))⟩
  -- once every pair has stopped, the last step rewrites the helper cells and moves the heads
  obtain ⟨p, hh, hl, hlen, hp⟩ := hrun _ le_rfl
  have hm i : min (Finset.univ.sup m) (m i) = m i :=
    min_eq_right (Finset.le_sup (f := m) (Finset.mem_univ i))
  have hstep : (sweep go fW fH d gH e).Step p.last (pairCfg none ip
      (fun i => walked d fW (x i) (m i) (W i))
      (fun i => Function.update (walked d fH (x i) (m i) (H i)) (x i + d * m i)
        (gH (H i (x i + d * m i)))) (fun i => x i + d * m i + e) out) := by
    rw [hl, step_iff]
    simp only [c, hm]
    rw [step_sweep, ite_eq_left fun i => by simpa [walked_self hd] using (h i).stop]
    simp only [walked_self hd]
  exact ⟨p.snoc _ hstep, by simpa [c] using hh, by simp,
    by simpa [hlen] using Finset.sup_le fun i _ => hn i, fun _ hc' =>
      (RelSeries.mem_snoc.mp hc').elim (hp _)
        (· ▸ forall_append_mem_append.mpr fun i => (h i).mem_pos)⟩

end Turing.MultiTapeTM
