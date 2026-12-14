/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

/-!
# Reachability in a bounded number of steps

`SetRel.ReachesWithin r a b n` says that `a` reaches `b` in at most `n` steps of `r`: there is a
relation series of `r` from `a` to `b` of length at most `n`. It composes by `refl`, `single`,
`head`, `trans` and `mono`, and is carried by `mapRefl` along maps into the reflexive closure
`SetRel.id ∪ r'`, whose repeated members `exists_of_id_union` drops.

Reachability without leaving a set `s` is reachability in the restriction `r ∩ s ×ˢ s`. Maps that
send `s` into `u` carry it to the restriction to `u` (`map_inter`, `mapRefl_inter`). A run in the
restriction that takes a step starts and ends in `s` (`mem_of_ne`), and it is a relation series of
`r` through `s` (`inter_prod_iff`).

## Main definitions

* `SetRel.ReachesWithin`: reachability in at most `n` steps.
-/

@[expose] public section

variable {α β : Type*} {r : SetRel α α} {r' : SetRel β β}

namespace RelSeries

/-- A member of a mapped series is the image of a member. -/
lemma exists_of_mem_map {p : RelSeries r} {f : r.Hom r'} {b : β} (hb : b ∈ p.map f) :
    ∃ a ∈ p, f a = b :=
  let ⟨i, hi⟩ := hb
  ⟨p i, ⟨i, rfl⟩, hi⟩

/-- A member of two joined series lies on one of them. -/
lemma mem_or_mem_of_mem_smash {p q : RelSeries r} {h : p.last = q.head} {a : α}
    (ha : a ∈ p.smash q h) : a ∈ p ∨ a ∈ q := by
  obtain ⟨j, rfl⟩ := ha
  refine Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, ?_⟩)
    (fun j => .inr ⟨j, ?_⟩) j <;> simp [smash]

/-- **Dropping stutters.** A series of the reflexive closure of `r` contains a series of `r` with
the same ends that is at most as long: the repeated members are dropped. -/
lemma exists_of_id_union (p : RelSeries (SetRel.id ∪ r)) :
    ∃ q : RelSeries r, q.head = p.head ∧ q.last = p.last ∧ q.length ≤ p.length ∧
      ∀ a ∈ q, a ∈ p := by
  induction p using inductionOn' with
  | singleton x => exact ⟨.singleton r x, rfl, rfl, le_rfl, fun _ h => h⟩
  | snoc p x hx ih =>
    obtain ⟨q, hh, hl, hlen, hq⟩ := ih
    rcases (id hx : p.last = x ∨ (p.last, x) ∈ r) with rfl | hx
    · exact ⟨q, by simp [hh], by simp [hl], by simp; lia, fun a ha => mem_snoc.mpr (.inl (hq a ha))⟩
    · exact ⟨q.snoc x (hl ▸ hx), by simp [hh], by simp, by simp; lia, fun a ha =>
        (mem_snoc.mp ha).imp (hq a) id |> mem_snoc.mpr⟩

end RelSeries

namespace SetRel

variable {r₁ : SetRel α α} {s : Set α} {u : Set β}

/-- `a` reaches `b` in at most `n` steps of `r`: there is a relation series of `r` from `a` to `b`
of length at most `n`. -/
def ReachesWithin (r : SetRel α α) (a b : α) (n : ℕ) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n

namespace ReachesWithin

variable {a b c : α} {m n : ℕ}

/-- Every element reaches itself in no steps. -/
lemma refl (a : α) : r.ReachesWithin a a 0 :=
  ⟨.singleton r a, rfl, rfl, le_rfl⟩

/-- A step reaches in one step. -/
lemma single (h : a ~[r] b) : r.ReachesWithin a b 1 :=
  ⟨(RelSeries.singleton r a).snoc b (show ((RelSeries.singleton r a).last, b) ∈ r from h),
    by simp, by simp, by simp⟩

/-- Reachability is transitive, the step bounds adding. -/
lemma trans (h : r.ReachesWithin a b m) (h' : r.ReachesWithin b c n) :
    r.ReachesWithin a c (m + n) :=
  let ⟨p, hh, hl, hm⟩ := h
  let ⟨q, hh', hl', hn⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia⟩

/-- A step, followed by reachability. -/
lemma head (h : a ~[r] b) (h' : r.ReachesWithin b c n) : r.ReachesWithin a c (n + 1) :=
  Nat.add_comm 1 n ▸ (single h).trans h'

/-- The step bound and the relation can be enlarged. -/
lemma mono (h : r.ReachesWithin a b m) (hn : m ≤ n) (hr : r ⊆ r₁) : r₁.ReachesWithin a b n :=
  let ⟨p, hh, hl, hm⟩ := h
  ⟨p.map ⟨id, fun h => hr h⟩, hh, hl, hm.trans hn⟩

/-- **A map that may contract steps.** A map that sends every step of `r` to a step of `r'` or to a
single point preserves reachability, in at most as many steps. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.ReachesWithin a b n) :
    r'.ReachesWithin (f a) (f b) n :=
  let ⟨p, hh, hl, hn⟩ := h
  let ⟨q, hqh, hql, hqn, _⟩ := (p.map f).exists_of_id_union
  ⟨q, by simp [hqh, hh], by simp [hql, hl], hqn.trans hn⟩

/-- A map that sends every step of `r` to a step of `r'` or to a point, and `s` into `u`, carries
reachability within `s` to reachability within `u`. -/
lemma mapRefl_inter (f : r.Hom (SetRel.id ∪ r')) (hf : Set.MapsTo f s u)
    (h : (r ∩ s ×ˢ s).ReachesWithin a b n) : (r' ∩ u ×ˢ u).ReachesWithin (f a) (f b) n :=
  h.mapRefl (r := r ∩ s ×ˢ s) (r' := r' ∩ u ×ˢ u)
    ⟨f, fun ⟨h, ha, hb⟩ => (f.map_rel h).imp id fun h => ⟨h, hf ha, hf hb⟩⟩

/-- A homomorphism that maps `s` into `u` carries reachability within `s` to reachability within
`u`. -/
lemma map_inter (f : r.Hom r') (hf : Set.MapsTo f s u) (h : (r ∩ s ×ˢ s).ReachesWithin a b n) :
    (r' ∩ u ×ˢ u).ReachesWithin (f a) (f b) n :=
  h.mapRefl_inter ⟨f, fun h => .inr (f.map_rel h)⟩ hf

/-- A run in the restriction of `r` to `s` that takes a step starts and ends in `s`. -/
lemma mem_of_ne (h : (r ∩ s ×ˢ s).ReachesWithin a b n) (hab : a ≠ b) : a ∈ s ∧ b ∈ s := by
  obtain ⟨p, rfl, rfl, -⟩ := h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero fun h0 =>
    hab (p.subsingleton_of_length_eq_zero h0 p.head_mem p.last_mem)
  exact ⟨(p.step ⟨0, by lia⟩).2.1,
    by simpa [RelSeries.last, Fin.last, hm] using (p.step ⟨m, by lia⟩).2.2⟩

/-- Reachability within `s` from a member of `s` is a relation series of `r` through `s`. -/
lemma inter_prod_iff : a ∈ s ∧ (r ∩ s ×ˢ s).ReachesWithin a b n ↔
    ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ ∀ x ∈ p, x ∈ s := by
  refine ⟨fun ⟨ha, q, hh, hl, hn⟩ => ⟨q.map ⟨id, fun h => h.1⟩, hh, hl, hn, ?_⟩,
    fun ⟨p, hh, hl, hn, hp⟩ => ⟨hh ▸ hp _ p.head_mem,
      ⟨p.length, p, fun i => ⟨p.step i, hp _ ⟨_, rfl⟩, hp _ ⟨_, rfl⟩⟩⟩, hh, hl, hn⟩⟩
  rintro _ ⟨i, rfl⟩
  exact Fin.cases (show q.head ∈ s from hh ▸ ha) (fun i => (q.step i).2.2) i

end ReachesWithin

end SetRel
