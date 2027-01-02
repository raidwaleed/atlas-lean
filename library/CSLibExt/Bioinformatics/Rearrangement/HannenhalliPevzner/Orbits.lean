/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Tauto
public import MathlibExt.Dynamics.Preperiodic

/-!
# Orbits of a permutation of `0..N-1`

Each alternating cycle of a signed permutation gives two `cycleStep` orbits of the positions.
This module develops the orbit counting that is needed for them, for a function `σ : ℕ → ℕ`
that permutes `0..N-1` (`PermOn`): the orbit `orb σ N x` of `x`, the set `cls σ N` of orbits, and
the effect on the number of orbits of composing `σ` with a transposition (`nc_swp_of_reach`,
`nc_swp_of_not_reach`): a transposition of two points of one orbit splits it in two, and one of two
points of different orbits merges them. This is the standard fact on the cycles of the product of a
permutation and a transposition.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)

/-- `σ` permutes the numbers below `N`. -/
structure PermOn (N : ℕ) (σ : ℕ → ℕ) : Prop where
  /-- `σ` maps the numbers below `N` to numbers below `N`. -/
  lt : ∀ x, x < N → σ x < N
  /-- `σ` is injective on the numbers below `N`. -/
  inj : ∀ x y, x < N → y < N → σ x = σ y → x = y

variable {N : ℕ} {σ : ℕ → ℕ}

theorem PermOn.iter_lt (h : PermOn N σ) (k : ℕ) {x : ℕ} (hx : x < N) : σ^[k] x < N := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (h.lt x hx)

theorem PermOn.iter_inj (h : PermOn N σ) (k : ℕ) {x y : ℕ} (hx : x < N) (hy : y < N)
    (e : σ^[k] x = σ^[k] y) : x = y := by
  induction k generalizing x y with
  | zero => exact e
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at e
    exact h.inj x y hx hy (ih (h.lt x hx) (h.lt y hy) e)

/-- Every point returns to itself. -/
theorem PermOn.exists_period (h : PermOn N σ) {x : ℕ} (hx : x < N) :
    ∃ p, 0 < p ∧ σ^[p] x = x := by
  obtain ⟨i, j, hij, e⟩ := Function.isPreperiodicPt_iff_exists_eq_iterate.mp
    ((Set.finite_lt_nat N).subset (Set.range_subset_iff.mpr fun i => h.iter_lt i hx))
  refine ⟨j - i, by omega, h.iter_inj i (h.iter_lt _ hx) hx ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le, e]

theorem reach_trans {x y z : ℕ} (h1 : y ∈ forwardOrbit σ x) (h2 : z ∈ forwardOrbit σ y) :
    z ∈ forwardOrbit σ x := by
  obtain ⟨a, rfl⟩ := Function.mem_forwardOrbit.mp h1
  obtain ⟨b, rfl⟩ := Function.mem_forwardOrbit.mp h2
  exact Function.mem_forwardOrbit.mpr ⟨b + a, by rw [Function.iterate_add_apply]⟩

theorem PermOn.reach_symm (h : PermOn N σ) {x y : ℕ} (hx : x < N) (hxy : y ∈ forwardOrbit σ x) :
    x ∈ forwardOrbit σ y := by
  obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp hxy
  obtain ⟨p, hp, hpx⟩ := h.exists_period hx
  refine Function.mem_forwardOrbit.mpr ⟨p * k - k, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp)]
  exact Function.IsPeriodicPt.mul_const hpx k

theorem PermOn.reach_lt (h : PermOn N σ) {x y : ℕ} (hx : x < N) (hxy : y ∈ forwardOrbit σ x) :
    y < N := by
  obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp hxy
  exact h.iter_lt k hx

open Classical in
/-- The orbit of `x` under `σ`, as a set of numbers below `N`. -/
noncomputable def orb (σ : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun y => ∃ k, σ^[k] x = y

theorem mem_orb {y : ℕ} {x : ℕ} : y ∈ orb σ N x ↔ y < N ∧ y ∈ forwardOrbit σ x := by
  unfold orb
  simp

theorem PermOn.mem_orb_self (_h : PermOn N σ) {x : ℕ} (hx : x < N) : x ∈ orb σ N x :=
  mem_orb.mpr ⟨hx, Function.mem_forwardOrbit_self σ x⟩

/-- Points reached from each other have the same orbit. -/
theorem PermOn.orb_eq_of_reach (h : PermOn N σ) {x y : ℕ} (hx : x < N)
    (hxy : y ∈ forwardOrbit σ x) : orb σ N y = orb σ N x := by
  ext z
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨hz, hyz⟩
    exact ⟨hz, reach_trans hxy hyz⟩
  · rintro ⟨hz, hxz⟩
    exact ⟨hz, reach_trans (h.reach_symm hx hxy) hxz⟩

theorem PermOn.orb_eq_iff (h : PermOn N σ) {x y : ℕ} (hx : x < N) (hy : y < N) :
    orb σ N x = orb σ N y ↔ y ∈ forwardOrbit σ x := by
  constructor
  · intro e
    have : y ∈ orb σ N x := by rw [e]; exact h.mem_orb_self hy
    exact (mem_orb.mp this).2
  · intro hxy
    exact (h.orb_eq_of_reach hx hxy).symm

/-- The set of orbits of `σ` on the numbers below `N`. -/
noncomputable def cls (σ : ℕ → ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.range N).image (orb σ N)

/-- The number of orbits of `σ` on the numbers below `N`. -/
noncomputable def nc (σ : ℕ → ℕ) (N : ℕ) : ℕ := (cls σ N).card

/-- The composition of `σ` with the transposition of `u` and `v`. -/
def swp (σ : ℕ → ℕ) (u v : ℕ) : ℕ → ℕ := fun x => σ (Equiv.swap u v x)

theorem swp_swp (σ : ℕ → ℕ) (u v : ℕ) : swp (swp σ u v) u v = σ := by
  funext x
  simp [swp]

theorem swp_of_ne {u v x : ℕ} (hu : x ≠ u) (hv : x ≠ v) : swp σ u v x = σ x := by
  simp [swp, Equiv.swap_apply_of_ne_of_ne hu hv]

theorem swp_left (σ : ℕ → ℕ) (u v : ℕ) : swp σ u v u = σ v := by
  simp [swp]

theorem swp_right (σ : ℕ → ℕ) (u v : ℕ) : swp σ u v v = σ u := by
  simp [swp]

theorem PermOn.swp (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    PermOn N (swp σ u v) := by
  have hs : ∀ x, x < N → Equiv.swap u v x < N := by
    intro x hx
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨fun x hx => h.lt _ (hs x hx), fun x y hx hy e => ?_⟩
  exact (Equiv.swap u v).injective (h.inj _ _ (hs x hx) (hs y hy) e)

/-- If the first `k` points `x, σ x, ..., σ^[k - 1] x` avoid `u` and `v`, then the `k`-th iterates
of `swp σ u v` and of `σ` from `x` agree. -/
private theorem iter_swp_of_avoid {u v x k : ℕ}
    (hx : ∀ i < k, ¬ (σ^[i] x = u ∨ σ^[i] x = v)) : (swp σ u v)^[k] x = σ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := not_or.mp (hx k k.lt_succ_self)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih fun i hi => hx i (hi.trans k.lt_succ_self), swp_of_ne hk.1 hk.2]

/-- The iterates of `σ` from `x` meet `u` or `v`. -/
def Hit (σ : ℕ → ℕ) (u v x : ℕ) : Prop := ∃ k, σ^[k] x = u ∨ σ^[k] x = v

theorem hit_swp_of_hit {u v x : ℕ} (hx : Hit σ u v x) : Hit (swp σ u v) u v x := by
  refine ⟨Nat.find hx, ?_⟩
  rw [iter_swp_of_avoid fun i hi => Nat.find_min hx hi]
  exact Nat.find_spec hx

theorem hit_swp_iff {u v x : ℕ} : Hit (swp σ u v) u v x ↔ Hit σ u v x := by
  constructor
  · intro hx
    have := hit_swp_of_hit hx
    rwa [swp_swp] at this
  · exact hit_swp_of_hit

theorem iter_swp_of_not_hit {u v x : ℕ} (hx : ¬ Hit σ u v x) (k : ℕ) :
    (swp σ u v)^[k] x = σ^[k] x :=
  iter_swp_of_avoid fun i _ hi => hx ⟨i, hi⟩

theorem orb_swp_of_not_hit {u v x : ℕ} (hx : ¬ Hit σ u v x) :
    orb (swp σ u v) N x = orb σ N x := by
  ext y
  rw [mem_orb, mem_orb]
  simp only [Function.mem_forwardOrbit, iter_swp_of_not_hit hx]

/-- Two points of different orbits are joined by a transposition: they are then in one orbit. -/
theorem reach_swp_of_not_reach (h : PermOn N σ) {u v : ℕ} (hv : v < N)
    (hn : v ∉ forwardOrbit σ u) : v ∈ forwardOrbit (swp σ u v) u := by
  have hex : ∃ k, σ^[k] (σ v) = v := by
    obtain ⟨p, hp, hpx⟩ := h.exists_period hv
    refine ⟨p - 1, ?_⟩
    rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  refine Function.mem_forwardOrbit.mpr ⟨Nat.find hex + 1, ?_⟩
  rw [Function.iterate_succ_apply, swp_left, iter_swp_of_avoid, Nat.find_spec hex]
  rintro i hi (hu | hv')
  · exact hn (h.reach_symm hv ⟨i + 1, hu⟩)
  · exact Nat.find_min hex hi hv'

/-- Two points of one orbit are separated by a transposition: they are then in different
orbits. -/
theorem not_reach_swp_of_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) (huv : u ≠ v)
    (hr : v ∈ forwardOrbit σ u) : v ∉ forwardOrbit (swp σ u v) u := by
  obtain ⟨p, hp, hpu⟩ := h.exists_period hu
  have hpos := Function.IsPeriodicPt.minimalPeriod_pos hp hpu
  have hinj {a b : ℕ} := Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := σ) (x := u)
    (m := a) (n := b)
  -- `v = σ^[j] u` with `j` positive and below the least period of `u`
  obtain ⟨j, hj, hjv⟩ : ∃ j < Function.minimalPeriod σ u, σ^[j] u = v := by
    obtain ⟨k, hk⟩ := Function.mem_forwardOrbit.mp hr
    exact ⟨_, Nat.mod_lt k hpos, Function.iterate_mod_minimalPeriod_eq.trans hk⟩
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => huv (by rw [← hjv, h0]; rfl)
  -- the iterates of `swp σ u v` from `v` run through the arc `σ u, ..., σ^[j] u = v`
  have harc : ∀ i, 0 < i → i ≤ j → (swp σ u v)^[i] v = σ^[i] u := by
    rintro (_ | i) h0 hi
    · exact absurd h0 (lt_irrefl 0)
    rw [Function.iterate_succ_apply, swp_right, iter_swp_of_avoid, Function.iterate_succ_apply]
    rintro a ha (e | e)
    · exact a.succ_ne_zero ((hinj (by omega) hpos).mp e)
    · exact absurd ((hinj (by omega) hj).mp (e.trans hjv.symm)) (by omega : a + 1 ≠ j)
  have hper : Function.IsPeriodicPt (swp σ u v) j v := (harc j hj0 le_rfl).trans hjv
  -- that arc omits `u`
  intro hreach
  obtain ⟨m, hm⟩ := Function.mem_forwardOrbit.mp ((h.swp hu hv).reach_symm hu hreach)
  rw [← hper.iterate_mod_apply] at hm
  have hlt := Nat.mod_lt m hj0
  rcases Nat.eq_zero_or_pos (m % j) with h0 | h0
  · rw [h0] at hm
    exact huv hm.symm
  · rw [harc _ h0 hlt.le] at hm
    exact h0.ne' ((hinj (hlt.trans hj) hpos).mp hm)

open Classical in
/-- The orbits of the points that never meet `u` or `v`. -/
noncomputable def farCls (σ : ℕ → ℕ) (N u v : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range N).filter fun x => ¬ Hit σ u v x).image (orb σ N)

theorem PermOn.cls_eq (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    cls σ N = farCls σ N u v ∪ {orb σ N u, orb σ N v} := by
  classical
  ext z
  simp only [cls, farCls, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxh : Hit σ u v x
    · right
      obtain ⟨k, hk | hk⟩ := hxh
      · left; exact (h.orb_eq_of_reach hx ⟨k, hk⟩).symm
      · right; exact (h.orb_eq_of_reach hx ⟨k, hk⟩).symm
    · left; exact ⟨x, ⟨hx, hxh⟩, rfl⟩
  · rintro (⟨x, ⟨hx, -⟩, rfl⟩ | rfl | rfl)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩

theorem PermOn.far_disjoint (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    Disjoint (farCls σ N u v) {orb σ N u, orb σ N v} := by
  classical
  rw [Finset.disjoint_left]
  intro z hz hz2
  simp only [farCls, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hz
  obtain ⟨x, ⟨hx, hxh⟩, rfl⟩ := hz
  simp only [Finset.mem_insert, Finset.mem_singleton, h.orb_eq_iff hx hu, h.orb_eq_iff hx hv,
    Function.mem_forwardOrbit, ← exists_or] at hz2
  exact hxh hz2

theorem PermOn.card_cls_of_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N)
    (hr : v ∈ forwardOrbit σ u) : nc σ N = (farCls σ N u v).card + 1 := by
  classical
  unfold nc
  rw [h.cls_eq hu hv, Finset.card_union_of_disjoint (h.far_disjoint hu hv),
    (h.orb_eq_iff hu hv).mpr hr, Finset.pair_eq_singleton, Finset.card_singleton]

theorem PermOn.card_cls_of_not_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N)
    (hr : v ∉ forwardOrbit σ u) : nc σ N = (farCls σ N u v).card + 2 := by
  classical
  unfold nc
  rw [h.cls_eq hu hv, Finset.card_union_of_disjoint (h.far_disjoint hu hv), Finset.card_pair]
  intro e
  exact hr ((h.orb_eq_iff hu hv).mp e)

theorem farCls_swp (σ : ℕ → ℕ) (N u v : ℕ) : farCls (swp σ u v) N u v = farCls σ N u v := by
  classical
  simp only [farCls, hit_swp_iff]
  exact Finset.image_congr fun x hx => orb_swp_of_not_hit (Finset.mem_filter.mp hx).2

/-- **Composing with a transposition of two points of one orbit splits it**: the number of orbits
grows by one. -/
theorem nc_swp_of_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N) (huv : u ≠ v)
    (hr : v ∈ forwardOrbit σ u) : nc (swp σ u v) N = nc σ N + 1 := by
  have e1 := h.card_cls_of_reach hu hv hr
  have e2 := (h.swp hu hv).card_cls_of_not_reach hu hv (not_reach_swp_of_reach h hu hv huv hr)
  rw [farCls_swp] at e2
  omega

/-- If the two points are in different orbits, composing with their transposition merges the two
orbits. -/
theorem nc_swp_of_not_reach (h : PermOn N σ) {u v : ℕ} (hu : u < N) (hv : v < N)
    (hr : v ∉ forwardOrbit σ u) : nc σ N = nc (swp σ u v) N + 1 := by
  have e1 := h.card_cls_of_not_reach hu hv hr
  have e2 := (h.swp hu hv).card_cls_of_reach hu hv (reach_swp_of_not_reach h hv hr)
  rw [farCls_swp] at e2
  omega

open Classical in
/-- The fixed points of `σ` among the numbers below `N`. -/
noncomputable def fixPts (σ : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => σ x = x

theorem mem_fixPts {x : ℕ} : x ∈ fixPts σ N ↔ x < N ∧ σ x = x := by
  unfold fixPts
  rw [Finset.mem_filter, Finset.mem_range]

open Classical in
/-- The numbers below `N` that are the least element of their orbit. -/
noncomputable def reps (σ : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => ∀ y ∈ orb σ N x, x ≤ y

theorem mem_reps {x : ℕ} : x ∈ reps σ N ↔ x < N ∧ ∀ y ∈ orb σ N x, x ≤ y := by
  unfold reps
  rw [Finset.mem_filter, Finset.mem_range]

/-- The number of orbits is the number of orbit representatives. -/
theorem PermOn.nc_eq_card_reps (h : PermOn N σ) : nc σ N = (reps σ N).card := by
  classical
  unfold nc cls
  have himg : (reps σ N).image (orb σ N) = (Finset.range N).image (orb σ N) := by
    ext O
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_range.mpr (mem_reps.mp hx).1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := Finset.mem_range.mp hx
      have hne : (orb σ N x).Nonempty := ⟨x, h.mem_orb_self hx'⟩
      set m := (orb σ N x).min' hne with hm
      have hmmem : m ∈ orb σ N x := Finset.min'_mem _ _
      have hmN := (mem_orb.mp hmmem).1
      have hxm := (mem_orb.mp hmmem).2
      have heq : orb σ N m = orb σ N x := h.orb_eq_of_reach hx' hxm
      refine ⟨m, mem_reps.mpr ⟨hmN, ?_⟩, heq⟩
      intro y hy
      rw [heq] at hy
      exact Finset.min'_le _ _ hy
  rw [← himg]
  apply Finset.card_image_of_injOn
  intro x hx y hy e
  have hx' := mem_reps.mp hx
  have hy' := mem_reps.mp hy
  have e : orb σ N x = orb σ N y := e
  have h1 : y ∈ orb σ N x := by rw [e]; exact h.mem_orb_self hy'.1
  have h2 : x ∈ orb σ N y := by rw [← e]; exact h.mem_orb_self hx'.1
  exact le_antisymm (hx'.2 y h1) (hy'.2 x h2)

/-- A point is moved exactly when its orbit has at least two points. -/
theorem PermOn.two_le_card_orb_iff (h : PermOn N σ) {x : ℕ} (hx : x < N) :
    2 ≤ (orb σ N x).card ↔ σ x ≠ x := by
  constructor
  · intro h2 hfix
    have : orb σ N x ⊆ {x} := by
      intro y hy
      obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp (mem_orb.mp hy).2
      rw [Function.iterate_fixed hfix]
      exact Finset.mem_singleton_self _
    have := Finset.card_le_card this
    simp at this
    omega
  · intro hne
    have h1 : x ∈ orb σ N x := h.mem_orb_self hx
    have h2 : σ x ∈ orb σ N x := mem_orb.mpr ⟨h.lt x hx, 1, rfl⟩
    exact Finset.one_lt_card.mpr ⟨σ x, h2, x, h1, hne⟩

/-- The orbits with at least two points, and the fixed points, make up all orbits. -/
theorem PermOn.card_reps_two_add_fix (h : PermOn N σ) :
    ((reps σ N).filter fun x => 2 ≤ (orb σ N x).card).card + (fixPts σ N).card = nc σ N := by
  classical
  rw [h.nc_eq_card_reps]
  have e1 : ((reps σ N).filter fun x => 2 ≤ (orb σ N x).card) =
      (reps σ N).filter fun x => σ x ≠ x := by
    apply Finset.filter_congr
    intro x hx
    exact h.two_le_card_orb_iff (mem_reps.mp hx).1
  have e2 : fixPts σ N = (reps σ N).filter fun x => σ x = x := by
    ext x
    simp only [Finset.mem_filter, mem_fixPts, mem_reps]
    constructor
    · rintro ⟨hx, hfix⟩
      refine ⟨⟨hx, fun y hy => ?_⟩, hfix⟩
      obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp (mem_orb.mp hy).2
      rw [Function.iterate_fixed hfix]
    · rintro ⟨⟨hx, -⟩, hfix⟩
      exact ⟨hx, hfix⟩
  rw [e1, e2, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- `ρ` is an involution of the numbers below `N`. -/
structure InvolOn (N : ℕ) (ρ : ℕ → ℕ) : Prop where
  /-- `ρ` maps the numbers below `N` to numbers below `N`. -/
  lt : ∀ x, x < N → ρ x < N
  /-- `ρ` is its own inverse. -/
  inv : ∀ x, x < N → ρ (ρ x) = x

/-- The composite `ρ ∘ σ ∘ ρ`. On a range where `ρ` is an involution it is the conjugate of `σ` by
`ρ`. -/
def conj (σ ρ : ℕ → ℕ) : ℕ → ℕ := fun x => ρ (σ (ρ x))

theorem PermOn.conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) : PermOn N (conj σ ρ) := by
  refine ⟨fun x hx => hρ.lt _ (h.lt _ (hρ.lt _ hx)), fun x y hx hy e => ?_⟩
  have e : ρ (σ (ρ x)) = ρ (σ (ρ y)) := e
  have e1 := congrArg ρ e
  rw [hρ.inv _ (h.lt _ (hρ.lt _ hx)), hρ.inv _ (h.lt _ (hρ.lt _ hy))] at e1
  have e2 := h.inj _ _ (hρ.lt _ hx) (hρ.lt _ hy) e1
  have e3 := congrArg ρ e2
  rwa [hρ.inv _ hx, hρ.inv _ hy] at e3

theorem iter_conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) (k : ℕ) {x : ℕ} (hx : x < N) :
    (conj σ ρ)^[k] (ρ x) = ρ (σ^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [conj]
    rw [hρ.inv _ (h.iter_lt k hx)]

theorem orb_conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) {x : ℕ} (hx : x < N) :
    orb (conj σ ρ) N (ρ x) = (orb σ N x).image ρ := by
  classical
  ext y
  simp only [mem_orb, Function.mem_forwardOrbit, Finset.mem_image]
  constructor
  · rintro ⟨hy, k, rfl⟩
    refine ⟨σ^[k] x, ⟨h.iter_lt k hx, k, rfl⟩, ?_⟩
    rw [iter_conj h hρ k hx]
  · rintro ⟨z, ⟨hz, k, rfl⟩, rfl⟩
    exact ⟨hρ.lt _ hz, k, iter_conj h hρ k hx⟩

/-- Conjugation by an involution does not change the number of orbits. -/
theorem nc_conj (h : PermOn N σ) {ρ : ℕ → ℕ} (hρ : InvolOn N ρ) :
    nc (conj σ ρ) N = nc σ N := by
  classical
  have hinv (τ : ℕ → ℕ) (x : ℕ) : ((orb τ N x).image ρ).image ρ = orb τ N x := by
    rw [Finset.image_image]
    exact (Finset.image_congr fun w hw => hρ.inv w (mem_orb.mp hw).1).trans Finset.image_id
  refine Finset.card_nbij' (Finset.image ρ) (Finset.image ρ) ?_ ?_ ?_ ?_ <;>
    simp only [cls, Finset.coe_image, Set.MapsTo, Set.LeftInvOn, Set.RightInvOn,
      Set.forall_mem_image, hinv, implies_true, Finset.coe_range, Set.mem_Iio]
  · intro x hx
    refine ⟨ρ x, hρ.lt x hx, ?_⟩
    rw [← hinv σ, ← orb_conj h hρ (hρ.lt x hx), hρ.inv x hx]
  · exact fun x hx => ⟨ρ x, hρ.lt x hx, orb_conj h hρ hx⟩

/-- Two permutations that agree below `N` have the same orbits. -/
theorem iter_congr (h : PermOn N σ) {σ' : ℕ → ℕ} (hs : ∀ x, x < N → σ x = σ' x) (k : ℕ) {x : ℕ}
    (hx : x < N) : σ'^[k] x = σ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hs _ (h.iter_lt k hx)]

theorem nc_congr (h : PermOn N σ) {σ' : ℕ → ℕ} (hs : ∀ x, x < N → σ x = σ' x) :
    nc σ' N = nc σ N := by
  classical
  unfold nc cls
  congr 1
  apply Finset.image_congr
  intro x hx
  have hx' := Finset.mem_coe.mp hx |> Finset.mem_range.mp
  ext y
  simp only [mem_orb, Function.mem_forwardOrbit, iter_congr h hs _ hx']

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
