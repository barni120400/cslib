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
`trans` and `mono`, and is carried by `mapRefl` along maps into the reflexive closure
`SetRel.id ∪ r'`, whose repeated members `exists_of_id_union` drops.

A set enters by restricting the relation to it. `SetRel.induce r s` is the restriction of `r` to
`s`, a relation on the subtype `s`, so every member of a series of it lies in `s`, also when the
series takes no step. `SetRel.ReachesWithinOn r a b n s` says that `a` reaches `b` in at most `n`
steps of `r` without leaving `s`: both lie in `s`, and reach each other in `SetRel.induce r s`.
`SetRel.reachesWithinOn_iff` reads it as a relation series of `r` through `s`.

## Main definitions

* `SetRel.ReachesWithin`: reachability in at most `n` steps.
* `SetRel.induce`: the restriction of a relation to a set, as a relation on the set.
* `SetRel.ReachesWithinOn`: reachability in at most `n` steps within a set.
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

/-- `a` reaches `b` in at most `n` steps of `r`: there is a relation series of `r` from `a` to `b`
of length at most `n`. -/
def ReachesWithin (r : SetRel α α) (a b : α) (n : ℕ) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n

/-- The restriction of `r` to `s`, as a relation on `s`. -/
def induce (r : SetRel α α) (s : Set α) : SetRel s s :=
  {p | (p.1.val, p.2.val) ∈ r}

/-- `a` reaches `b` in at most `n` steps of `r` without leaving `s`: both lie in `s`, and they
reach each other in the restriction of `r` to `s`. -/
def ReachesWithinOn (r : SetRel α α) (a b : α) (n : ℕ) (s : Set α) : Prop :=
  ∃ (ha : a ∈ s) (hb : b ∈ s), (r.induce s).ReachesWithin ⟨a, ha⟩ ⟨b, hb⟩ n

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

/-- The step bound can be enlarged. -/
lemma mono (h : r.ReachesWithin a b m) (hn : m ≤ n) : r.ReachesWithin a b n :=
  let ⟨p, hh, hl, hm⟩ := h
  ⟨p, hh, hl, hm.trans hn⟩

/-- **A map that may contract steps.** A map that sends every step of `r` to a step of `r'` or
to a single point maps reachability to reachability in at most as many steps. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.ReachesWithin a b n) :
    r'.ReachesWithin (f a) (f b) n :=
  let ⟨p, hh, hl, hn⟩ := h
  let ⟨q, hqh, hql, hqn, _⟩ := (p.map f).exists_of_id_union
  ⟨q, by simp [hqh, hh], by simp [hql, hl], hqn.trans hn⟩

end ReachesWithin

namespace ReachesWithinOn

variable {s t : Set α} {u : Set β} {a b c : α} {m n : ℕ}

/-- The start lies in the set. -/
lemma head_mem (h : r.ReachesWithinOn a b n s) : a ∈ s := h.1

/-- The end lies in the set. -/
lemma last_mem (h : r.ReachesWithinOn a b n s) : b ∈ s := h.2.1

/-- A member of `s` reaches itself in no steps. -/
lemma refl (ha : a ∈ s) : r.ReachesWithinOn a a 0 s := ⟨ha, ha, .refl _⟩

/-- A step between members of `s` reaches within `s` in one step. -/
lemma single (h : a ~[r] b) (ha : a ∈ s) (hb : b ∈ s) : r.ReachesWithinOn a b 1 s :=
  ⟨ha, hb, .single h⟩

/-- Reachability within `s` is transitive, the step bounds adding. -/
lemma trans (h : r.ReachesWithinOn a b m s) (h' : r.ReachesWithinOn b c n s) :
    r.ReachesWithinOn a c (m + n) s :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- A step from a member of `s`, followed by reachability within `s`. -/
lemma head (h : a ~[r] b) (ha : a ∈ s) (h' : r.ReachesWithinOn b c n s) :
    r.ReachesWithinOn a c (n + 1) s :=
  Nat.add_comm 1 n ▸ (single h ha h'.1).trans h'

/-- **A map that may contract steps.** A map that sends every step of `r` to a step of `r'` or
to a single point, and `s` into `u`, maps reachability within `s` to reachability within `u`, in
at most as many steps. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.ReachesWithinOn a b n s)
    (hf : Set.MapsTo f s u) : r'.ReachesWithinOn (f a) (f b) n u :=
  ⟨hf h.1, hf h.2.1, h.2.2.mapRefl (r' := r'.induce u)
    ⟨hf.restrict f s u, fun h => (f.map_rel h).imp Subtype.ext id⟩⟩

/-- A homomorphism of relations that maps `s` into `u` preserves reachability within them. -/
lemma map (f : r.Hom r') (h : r.ReachesWithinOn a b n s) (hf : Set.MapsTo f s u) :
    r'.ReachesWithinOn (f a) (f b) n u :=
  h.mapRefl ⟨f, fun h => .inr (f.map_rel h)⟩ hf

/-- The step bound and the set can be enlarged. -/
lemma mono (h : r.ReachesWithinOn a b m s) (hn : m ≤ n) (hs : s ⊆ t) :
    r.ReachesWithinOn a b n t :=
  let ⟨ha, hb, h⟩ := h.map (r' := r) ⟨id, fun h => h⟩ fun _ h => hs h
  ⟨ha, hb, h.mono hn⟩

end ReachesWithinOn

/-- Reachability within `s` is a relation series of `r` through `s`. -/
lemma reachesWithinOn_iff {s : Set α} {a b : α} {n : ℕ} : r.ReachesWithinOn a b n s ↔
    ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ ∀ x ∈ p, x ∈ s :=
  ⟨fun ⟨_, _, q, hh, hl, hn⟩ => ⟨q.map ⟨Subtype.val, id⟩, congrArg Subtype.val hh,
    congrArg Subtype.val hl, hn,
    fun _ hx => let ⟨y, _, e⟩ := RelSeries.exists_of_mem_map hx; e ▸ y.prop⟩,
  fun ⟨p, hh, hl, hn, hp⟩ => ⟨hh ▸ hp _ p.head_mem, hl ▸ hp _ p.last_mem,
    ⟨p.length, fun i => ⟨p i, hp _ ⟨i, rfl⟩⟩, p.step⟩, Subtype.ext hh, Subtype.ext hl, hn⟩⟩

end SetRel
