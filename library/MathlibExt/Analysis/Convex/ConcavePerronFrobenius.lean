/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Pi
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Perron–Frobenius theory for homogeneous concave maps

Let `F` map the nonnegative cone `{x | 0 ≤ x}` of `ι → ℝ`, for a finite type `ι`, into itself,
and suppose that it is positively homogeneous of degree one and concave there. It satisfies
*condition C2* if for every nonempty proper subset `J` of `ι` some `i ∉ J` has `F (e_J) i > 0`,
where `e_J` is the indicator vector of `J`.

## Main definitions

* `ConcavePerronFrobenius.IsConcaveHomogeneous`: homogeneous concave self-maps of the cone.
* `ConcavePerronFrobenius.SatisfiesC2`: condition C2.
* `ConcavePerronFrobenius.shiftedPowerIter`: the shifted normalized power iteration.
* `ConcavePerronFrobenius.IsMConnected`: M-connectivity of a two-layer network.

## Main result

* `ConcavePerronFrobenius.IsConcaveHomogeneous.nonlinear_perron_frobenius`: for `F` continuous on
  the cone and satisfying condition C2, on at least two coordinates, `F` has an eigenvector with
  positive entries, unique up to scaling among the nonzero vectors of the cone, its eigenvalue is
  positive, and for every positive shift the shifted normalized power iteration converges to the
  positive eigenvector of unit Euclidean norm from every start with positive entries.

## Implementation notes

Existence follows Wielandt's proof of the Perron–Frobenius theorem: it maximizes `t` over the
compact set of pairs `(t, x)`, with `t ≥ 0`, `x` a probability vector and `t • x ≤ x + F x`, and
uses that some iterate of `x ↦ x + F x` maps a given nonzero vector of the cone to a vector with
positive entries. Convergence follows from the monotonicity of the least ratio to the eigenvector
along the iterates of `x ↦ c • x + F x`, with the shift `c > 0`, scaled to fix the eigenvector, and
from the same strict positivity at a cluster point.

## References

* F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, *Contact adaption during epidemics: a
  multilayer network formulation approach*, IEEE Transactions on Network Science and
  Engineering 6 (2019), Section 3: Definitions 1, 3 and 5, Lemmas 1 and 3, Theorems 3, 4 and 5.
* U. Krause, *Concave Perron–Frobenius theory and applications*, Nonlinear Analysis 47 (2001),
  1457–1466.
-/

@[expose] public section

open Finset Filter Topology

namespace ConcavePerronFrobenius

variable {ι : Type*}

-- The indicator vector `e_J` of a finite set `J`: `1` on `J` and `0` elsewhere.
def indicatorVec [DecidableEq ι] (J : Finset ι) : ι → ℝ := fun j => if j ∈ J then 1 else 0

/-- **Homogeneous concave self-map of the nonnegative cone.** A map `F` of `ι → ℝ` is a
*homogeneous concave self-map of the nonnegative cone* if it maps the cone `{x | 0 ≤ x}` into
itself, satisfies `F (c • x) = c • F x` for all `x ≥ 0` and `c ≥ 0`, and is concave on the cone
for the pointwise order: `F (a • x + b • y) ≥ a • F x + b • F y` for `x, y ≥ 0`, `a, b ≥ 0` and
`a + b = 1`. -/
structure IsConcaveHomogeneous (F : (ι → ℝ) → ι → ℝ) : Prop where
  /-- `F` maps the nonnegative cone into itself. -/
  nonneg : ∀ x, 0 ≤ x → 0 ≤ F x
  /-- `F` is positively homogeneous of degree one on the cone. -/
  homogeneous : ∀ x, 0 ≤ x → ∀ c : ℝ, 0 ≤ c → F (c • x) = c • F x
  /-- `F` is concave on the cone. -/
  concave : ConcaveOn ℝ (Set.Ici 0) F

/-- **Condition C2.** A map `F` of `ι → ℝ`, with `ι` finite, satisfies *condition C2* if for every
nonempty proper subset `J` of `ι` there is an `i ∉ J` with `F (e_J) i > 0`, where `e_J` is `1` on
`J` and `0` elsewhere. -/
def SatisfiesC2 [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ J : Finset ι, J.Nonempty → J ≠ Finset.univ → ∃ i ∉ J, 0 < F (indicatorVec J) i

namespace IsConcaveHomogeneous

variable {F : (ι → ℝ) → ι → ℝ}

-- `F 0 = 0`.
theorem map_zero (hF : IsConcaveHomogeneous F) : F 0 = 0 := by
  have h := hF.homogeneous 0 le_rfl 0 le_rfl
  simpa using h

-- Superadditivity on the cone (the source's Lemma 1).
theorem add_le (hF : IsConcaveHomogeneous F) {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F x + F y ≤ F (x + y) := by
  have h := hF.concave.2 hx hy one_half_pos.le one_half_pos.le (add_halves 1)
  rw [← smul_add, ← smul_add, hF.homogeneous _ (add_nonneg hx hy) _ one_half_pos.le] at h
  exact le_of_smul_le_smul_of_pos_left h one_half_pos

-- Monotonicity on the cone (the source's Lemma 1).
theorem mono (hF : IsConcaveHomogeneous F) {x y : ι → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    F x ≤ F y := by
  have hyx : 0 ≤ y - x := sub_nonneg.2 hxy
  have h := hF.add_le hx hyx
  rw [add_sub_cancel] at h
  exact le_trans (le_add_of_nonneg_right (hF.nonneg _ hyx)) h

theorem smul_le (hF : IsConcaveHomogeneous F) {x y : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hxy : c • x ≤ y) : c • F x ≤ F y := by
  rw [← hF.homogeneous x hx c hc]
  exact hF.mono (smul_nonneg hc hx) hxy

-- A nonnegative vector that is positive on a nonempty finite set `J` dominates a positive
-- multiple of `e_J`.
theorem exists_smul_indicatorVec_le [DecidableEq ι] {x : ι → ℝ} (hx : 0 ≤ x) {J : Finset ι}
    (hJ : J.Nonempty) (hpos : ∀ j ∈ J, 0 < x j) :
    ∃ ε : ℝ, 0 < ε ∧ ε • indicatorVec J ≤ x := by
  obtain ⟨j₀, hj₀, hmin⟩ := J.exists_min_image x hJ
  refine ⟨x j₀, hpos j₀ hj₀, fun j => ?_⟩
  by_cases hj : j ∈ J
  · simp [indicatorVec, hj, hmin j hj]
  · simp only [Pi.smul_apply, indicatorVec, hj, ite_false, smul_zero]
    exact hx j

-- Indicator vectors of finite sets lie in the nonnegative cone.
private theorem indicatorVec_nonneg [DecidableEq ι] (J : Finset ι) : 0 ≤ indicatorVec J :=
  fun j => by unfold indicatorVec; split_ifs <;> norm_num

-- Under condition C2, a nonzero vector of the cone with a zero entry has an entry `i` with
-- `x i = 0` and `F x i > 0` (the support grows).
theorem exists_zero_pos_of_C2 [Fintype ι] [DecidableEq ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) (hz : ∃ i, x i = 0) :
    ∃ i, x i = 0 ∧ 0 < F x i := by
  obtain ⟨i₀, hi₀⟩ := hz
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  have hJ : (Finset.univ.filter fun j => 0 < x j).Nonempty :=
    ⟨j, by simpa using (hx j).lt_of_ne' hj⟩
  obtain ⟨i, hiJ, hi⟩ := hC2 _ hJ fun h => by simpa [hi₀] using Finset.eq_univ_iff_forall.1 h i₀
  obtain ⟨ε, hε, hle⟩ := exists_smul_indicatorVec_le hx hJ fun j hj => by simpa using hj
  exact ⟨i, le_antisymm (by simpa using hiJ) (hx i),
    (mul_pos hε hi).trans_le (hF.smul_le hε.le (indicatorVec_nonneg _) hle i)⟩

-- Under condition C2, a nonzero eigenvector in the cone has positive entries.
theorem pos_of_eigenvector [Fintype ι] [DecidableEq ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {z : ι → ℝ} {μ : ℝ} (hz : 0 ≤ z) (hz0 : z ≠ 0)
    (hFz : F z = μ • z) : ∀ i, 0 < z i := by
  by_contra! ⟨i₀, hi₀⟩
  obtain ⟨i, hi, hpos⟩ := hF.exists_zero_pos_of_C2 hC2 hz hz0 ⟨i₀, le_antisymm hi₀ (hz i₀)⟩
  simp [hFz, hi] at hpos

-- Eigenvalues of positive eigenvectors are nonnegative.
theorem eigenvalue_nonneg [Nonempty ι] (hF : IsConcaveHomogeneous F) {z : ι → ℝ} {μ : ℝ}
    (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) : 0 ≤ μ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : 0 ≤ μ * z i := by simpa [hFz] using hF.nonneg z (fun j => (hz j).le) i
  exact nonneg_of_mul_nonneg_left h (hz i)

-- Under condition C2, on at least two coordinates, the eigenvalue of a positive eigenvector is
-- positive.
theorem eigenvalue_pos [Fintype ι] [DecidableEq ι] [Nontrivial ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) :
    0 < μ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨i, -, hi⟩ := hC2 {a} (Finset.singleton_nonempty a) fun h =>
    hab (Finset.mem_singleton.1 (h ▸ Finset.mem_univ b : b ∈ ({a} : Finset ι))).symm
  obtain ⟨ε, hε, hle⟩ := exists_smul_indicatorVec_le (fun j => (hz j).le) (J := {a})
    (Finset.singleton_nonempty a) fun j _ => hz j
  have h := (mul_pos hε hi).trans_le (hF.smul_le hε.le (indicatorVec_nonneg _) hle i)
  rw [hFz] at h
  exact pos_of_mul_pos_left h (hz i).le

-- Let `F` be a homogeneous concave self-map of the cone, for a finite nonempty `ι`, and let
-- `F y ≤ t • y` for some `y` with positive entries. Then every `x` in the cone has a coordinate `k`
-- with `F x k ≤ t * x k`, and with `x k > 0` if `x ≠ 0`.
private theorem exists_apply_le [Finite ι] [Nonempty ι] (hF : IsConcaveHomogeneous F)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) {t : ℝ} (ht : F y ≤ t • y) {x : ι → ℝ} (hx : 0 ≤ x) :
    ∃ k, F x k ≤ t * x k ∧ (x ≠ 0 → 0 < x k) := by
  -- take the coordinate with the largest ratio `x k / y k`
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => x i / y i
  have hxy : x ≤ (x k / y k) • y := fun i => (div_le_iff₀ (hy i)).1 (hk i)
  have hs : 0 ≤ x k / y k := div_nonneg (hx k) (hy k).le
  refine ⟨k, ?_, fun h0 => (hx k).lt_of_ne' fun h => h0 (le_antisymm (by simpa [h] using hxy) hx)⟩
  have h := hF.mono hx hxy k
  rw [hF.homogeneous y (fun i => (hy i).le) _ hs] at h
  refine (h.trans (mul_le_mul_of_nonneg_left (ht k) hs)).trans_eq ?_
  simp [mul_left_comm _ t, (hy k).ne']

-- Collatz–Wielandt bound: if `t * x i < F x i` wherever `x i > 0`, for some nonzero `x` in the
-- cone, then `t < μ`.
theorem lt_eigenvalue [Finite ι] (hF : IsConcaveHomogeneous F) {z : ι → ℝ} {μ : ℝ}
    (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) {t : ℝ}
    (ht : ∀ i, 0 < x i → t * x i < F x i) : t < μ := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hx0
  have : Nonempty ι := ⟨j⟩
  obtain ⟨k, hk, hk0⟩ := hF.exists_apply_le hz hFz.le hx
  exact lt_of_mul_lt_mul_right ((ht k (hk0 hx0)).trans_le hk) (hx k)

-- Two-sided Collatz–Wielandt bounds: if `t • x ≤ F x` (resp. `F x ≤ t • x`) for some `x` with
-- positive entries, then `t ≤ μ` (resp. `μ ≤ t`).
theorem le_eigenvalue_of_smul_le [Finite ι] [Nonempty ι] (hF : IsConcaveHomogeneous F)
    {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {t : ℝ} (ht : t • x ≤ F x) : t ≤ μ := by
  obtain ⟨k, hk, -⟩ := hF.exists_apply_le hz hFz.le fun i => (hx i).le
  exact le_of_mul_le_mul_right ((ht k).trans hk) (hx k)

theorem eigenvalue_le_of_le_smul [Finite ι] [Nonempty ι] (hF : IsConcaveHomogeneous F)
    {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {t : ℝ} (ht : F x ≤ t • x) : μ ≤ t := by
  obtain ⟨k, hk, -⟩ := hF.exists_apply_le hx ht fun i => (hz i).le
  rw [hFz] at hk
  exact le_of_mul_le_mul_right hk (hz k)

-- If `z` and `w` are eigenvectors with positive entries, for `μ` and `ν`, then `ν ≤ μ`.
theorem eigenvalue_le_of_eigenvector [Finite ι] [Nonempty ι] (hF : IsConcaveHomogeneous F)
    {z w : ι → ℝ} {μ ν : ℝ} (hz : ∀ i, 0 < z i) (hw : ∀ i, 0 < w i) (hFz : F z = μ • z)
    (hFw : F w = ν • w) : ν ≤ μ :=
  hF.le_eigenvalue_of_smul_le hz hFz hw (le_of_eq hFw.symm)

-- Under condition C2, two eigenvectors with positive entries have the same eigenvalue and are
-- proportional.
theorem eq_smul_of_eigenvector [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) {z w : ι → ℝ} {μ ν : ℝ}
    (hz : ∀ i, 0 < z i) (hw : ∀ i, 0 < w i) (hFz : F z = μ • z) (hFw : F w = ν • w) :
    μ = ν ∧ ∃ t : ℝ, 0 < t ∧ z = t • w := by
  have hμν : μ = ν := le_antisymm (hF.eigenvalue_le_of_eigenvector hw hz hFw hFz)
    (hF.eigenvalue_le_of_eigenvector hz hw hFz hFw)
  refine ⟨hμν, ?_⟩
  subst hμν
  obtain ⟨k, hk⟩ := Finite.exists_min fun i => z i / w i
  set t := z k / w k with ht
  have ht0 : 0 < t := div_pos (hz k) (hw k)
  refine ⟨t, ht0, ?_⟩
  have hd0 : 0 ≤ z - t • w := sub_nonneg.2 fun i => (le_div_iff₀ (hw i)).1 (hk i)
  by_contra hne
  obtain ⟨i, hi0, hipos⟩ := hF.exists_zero_pos_of_C2 hC2 hd0 (sub_ne_zero.2 hne)
    ⟨k, by simp [ht, div_mul_cancel₀ _ (hw k).ne']⟩
  have hsum := hF.add_le (smul_nonneg ht0.le fun j => (hw j).le) hd0 i
  rw [add_sub_cancel, hFz, hF.homogeneous w (fun j => (hw j).le) t ht0.le, hFw] at hsum
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsum hi0
  rw [sub_eq_zero.1 hi0] at hsum
  linarith

-- The shifted map `x ↦ c • x + F x` is again a homogeneous concave self-map of the cone.
theorem shift (hF : IsConcaveHomogeneous F) {c : ℝ} (hc : 0 ≤ c) :
    IsConcaveHomogeneous (fun x => c • x + F x) where
  nonneg x hx := add_nonneg (smul_nonneg hc hx) (hF.nonneg x hx)
  homogeneous x hx a ha := by
    rw [hF.homogeneous x hx a ha, smul_add, smul_comm c a x]
  concave := ((concaveOn_id (convex_Ici 0)).smul hc).add hF.concave

-- If `F` is a homogeneous concave self-map of the cone and `c ≥ 0`, then so is `x ↦ c • F x`.
private theorem smul (hF : IsConcaveHomogeneous F) {c : ℝ} (hc : 0 ≤ c) :
    IsConcaveHomogeneous (fun x => c • F x) where
  nonneg x hx := smul_nonneg hc (hF.nonneg x hx)
  homogeneous x hx a ha := by rw [hF.homogeneous x hx a ha, smul_comm]
  concave := hF.concave.smul hc

-- Iterates of a homogeneous concave self-map of the cone are homogeneous concave self-maps.
theorem iterate (hF : IsConcaveHomogeneous F) (m : ℕ) : IsConcaveHomogeneous F^[m] := by
  induction m with
  | zero =>
    exact ⟨fun x hx => hx, fun x _ c _ => rfl, concaveOn_id (convex_Ici 0)⟩
  | succ m ih =>
    rw [Function.iterate_succ']
    refine ⟨fun x hx => hF.nonneg _ (ih.nonneg x hx), fun x hx c hc => ?_, ?_⟩
    · rw [Function.comp_apply, ih.homogeneous x hx c hc, hF.homogeneous _ (ih.nonneg x hx) c hc,
        Function.comp_apply]
    · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' := ih.nonneg x hx
      have hy' := ih.nonneg y hy
      exact (hF.concave.2 hx' hy' ha hb hab).trans
        (hF.mono (add_nonneg (smul_nonneg ha hx') (smul_nonneg hb hy'))
          (ih.concave.2 hx hy ha hb hab))

-- Under condition C2, some iterate of `x ↦ c • x + F x`, with `c > 0`, maps a given nonzero
-- vector of the cone to a vector with positive entries (the source's Theorem 3).
theorem exists_iterate_shift_pos [Fintype ι] [DecidableEq ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {c : ℝ} (hc : 0 < c) {b : ι → ℝ} (hb : 0 ≤ b) (hb0 : b ≠ 0) :
    ∃ m : ℕ, ∀ i, 0 < (fun x => c • x + F x)^[m] b i := by
  induction hs : Finset.univ.filter (fun i => b i = 0) using Finset.strongInduction
    generalizing b with
  | H s ih =>
    by_cases hz : ∃ i, b i = 0
    · obtain ⟨i, hi0, hipos⟩ := hF.exists_zero_pos_of_C2 hC2 hb hb0 hz
      have hFb := hF.nonneg b hb
      have hb'i : 0 < (c • b + F b) i := by simpa [hi0] using hipos
      have hss : Finset.univ.filter (fun j => (c • b + F b) j = 0) ⊂ s := by
        refine hs ▸ (Finset.ssubset_iff_of_subset fun j hj => ?_).2
          ⟨i, by simp [hi0], fun h => hb'i.ne' (Finset.mem_filter.1 h).2⟩
        rw [Finset.mem_filter_univ] at hj ⊢
        by_contra hne
        exact (add_pos_of_pos_of_nonneg (mul_pos hc ((hb j).lt_of_ne' hne)) (hFb j)).ne' hj
      obtain ⟨m, hm⟩ := ih _ hss (add_nonneg (smul_nonneg hc.le hb) hFb)
        (fun h => hb'i.ne' (congrFun h i)) rfl
      exact ⟨m + 1, hm⟩
    · exact ⟨0, fun i => (hb i).lt_of_ne' fun h => hz ⟨i, h⟩⟩

-- Let `F` be a homogeneous concave self-map of the cone satisfying condition C2, for a finite `ι`,
-- and let `r • w ≤ u` and `u ≠ r • w`, with `r ≥ 0` and `w` in the cone. Then, for every `c > 0`,
-- some iterate `G` of `x ↦ c • x + F x` and some `t > r` have `t * G w i < G u i` for every `i`.
private theorem exists_iterate_shift_mul_lt [Fintype ι] [DecidableEq ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) {c : ℝ} (hc : 0 < c) {w u : ι → ℝ}
    (hw : 0 ≤ w) {r : ℝ} (hr : 0 ≤ r) (hle : r • w ≤ u) (hne : u ≠ r • w) :
    ∃ m : ℕ, ∃ t > r, ∀ i,
      t * (fun x => c • x + F x)^[m] w i < (fun x => c • x + F x)^[m] u i := by
  obtain ⟨m, hm⟩ := hF.exists_iterate_shift_pos hC2 hc (sub_nonneg.2 hle) (sub_ne_zero.2 hne)
  have hG := (hF.shift hc.le).iterate m
  refine ⟨m, (eventually_all.2 fun i => ?_).exists_gt⟩
  have h := hG.add_le (smul_nonneg hr hw) (sub_nonneg.2 hle) i
  rw [add_sub_cancel, hG.homogeneous w hw r hr] at h
  exact (continuous_mul_const _).continuousAt.eventually_lt_const
    ((lt_add_of_pos_right _ (hm i)).trans_le h)

-- The compact set of probability vectors.
private theorem isCompact_probVec [Fintype ι] :
    IsCompact {x : ι → ℝ | 0 ≤ x ∧ ∑ i, x i = 1} := by
  refine isCompact_Icc.of_isClosed_subset ((isClosed_le continuous_const continuous_id).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
    fun x hx => (⟨hx.1, fun i => ?_⟩ : x ∈ Set.Icc (0 : ι → ℝ) 1)
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2

-- Under condition C2 and continuity on the cone, `F` has an eigenvector with positive entries.
theorem exists_pos_eigenvector [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) (hcont : ContinuousOn F (Set.Ici 0)) :
    ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧ ∃ μ : ℝ, F z = μ • z := by
  set H : (ι → ℝ) → ι → ℝ := fun x => (1 : ℝ) • x + F x with hHdef
  have hH : IsConcaveHomogeneous H := hF.shift zero_le_one
  have hHcont : ContinuousOn H (Set.Ici 0) := (continuousOn_id.const_smul (1 : ℝ)).add hcont
  set Δ : Set (ι → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i = 1}
  have hΔ : IsCompact Δ := isCompact_probVec
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hΔne : (Pi.single i₀ 1 : ι → ℝ) ∈ Δ := ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩
  -- summing over the coordinates, every `t` with `t • x ≤ H x` for some `x ∈ Δ` is at most `B`
  obtain ⟨B, hB⟩ := hΔ.bddAbove_image (f := fun x => ∑ i, H x i)
    ((continuousOn_finsetSum _ fun i _ => (continuous_apply i).comp_continuousOn hHcont).mono
      fun x hx => hx.1)
  set K : Set (ℝ × (ι → ℝ)) := {p ∈ Set.Icc 0 B ×ˢ Δ | p.1 • p.2 ≤ H p.2}
  have hK : IsCompact K := (isCompact_Icc.prod hΔ).of_isClosed_subset
    ((isClosed_Icc.prod hΔ.isClosed).isClosed_le (continuous_fst.smul continuous_snd).continuousOn
      (hHcont.comp continuous_snd.continuousOn fun p hp => hp.2.1)) (Set.sep_subset _ _)
  have hmem : ∀ {t : ℝ} {x : ι → ℝ}, 0 ≤ t → x ∈ Δ → t • x ≤ H x → (t, x) ∈ K := by
    intro t x ht hx htx
    have h := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htx i).trans (hB ⟨x, hx, rfl⟩)
    exact ⟨⟨⟨ht, by simpa [← Finset.mul_sum, hx.2] using h⟩, hx⟩, htx⟩
  obtain ⟨⟨r, z⟩, ⟨⟨⟨hr0, -⟩, hz0, hz1⟩, hrz⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, Pi.single i₀ 1), hmem le_rfl hΔne (by simpa using hH.nonneg _ hΔne.1)⟩
    continuous_fst.continuousOn
  have hzne : z ≠ 0 := fun h => by simp [h] at hz1
  -- `r` is maximal also among the vectors of the cone that are not normalized
  have hmax' : ∀ {t : ℝ} {w : ι → ℝ}, 0 ≤ t → 0 ≤ w → w ≠ 0 → t • w ≤ H w → t ≤ r := by
    intro t w ht hw hw0 htw
    have hS : 0 < ∑ i, w i := Fintype.sum_pos (hw.lt_of_ne' hw0)
    refine hmax (hmem (x := (∑ i, w i)⁻¹ • w) ht ⟨smul_nonneg (inv_pos.2 hS).le hw, ?_⟩ ?_)
    · simp [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
    · rw [hH.homogeneous w hw _ (inv_pos.2 hS).le, smul_comm]
      exact smul_le_smul_of_nonneg_left htw (inv_pos.2 hS).le
  -- `z` is an eigenvector of `H` for `r`
  have hHz : H z = r • z := by
    by_contra hne
    obtain ⟨m, t, hrt, ht⟩ := hF.exists_iterate_shift_mul_lt hC2 one_pos hz0 hr0 hrz hne
    have ht' : ∀ i, t * H^[m] z i < H (H^[m] z) i := fun i =>
      (ht i).trans_eq (congrFun (Function.iterate_succ_apply' H m z) i)
    exact (hmax' (hr0.trans hrt.le) ((hH.iterate m).nonneg z hz0) (fun h => by
      simpa [h, hH.map_zero] using ht' i₀) fun i => (ht' i).le).not_gt hrt
  have hFz : F z = (r - 1) • z := by
    rw [sub_smul, ← hHz]
    simp [hHdef]
  exact ⟨z, hF.pos_of_eigenvector hC2 hz0 hzne hFz, r - 1, hFz⟩

end IsConcaveHomogeneous

section MConnectivity

/-! ### Two-layer networks and M-connectivity

A two-layer network on the node set `ι` is a pair of matrices `A`, `B`, where `A i j > 0`
(resp. `B i j > 0`) means that `j` acts on `i` in the first (resp. second) layer. -/

-- The link relation of the aggregated graph on the hypernodes of a partition, given by a relation
-- `R` (`R a b` when `a` and `b` lie in the same hypernode): the hypernode of `a` links to the
-- hypernode of `b` when some node `i` in the hypernode of `b` has `A i j₁ > 0` and `B i j₂ > 0`
-- for some nodes `j₁`, `j₂` in the hypernode of `a`.
def hyperLink (A B : ι → ι → ℝ) (R : ι → ι → Prop) (a b : ι) : Prop :=
  ∃ i, R i b ∧ ∃ j₁ j₂, R j₁ a ∧ R j₂ a ∧ 0 < A i j₁ ∧ 0 < B i j₂

-- Reachability in the aggregated graph, moving freely within a hypernode.
def hyperReach (A B : ι → ι → ℝ) (R : ι → ι → Prop) : ι → ι → Prop :=
  Relation.ReflTransGen fun a b => R a b ∨ hyperLink A B R a b

-- The hypernodes of the aggregated graphs `𝐆¹, 𝐆², …`: `hyperRel A B 0` is equality (the single
-- nodes of `𝐆¹`), and the hypernodes of `𝐆ᵏ⁺²` are the strongly connected components of `𝐆ᵏ⁺¹`.
def hyperRel (A B : ι → ι → ℝ) : ℕ → ι → ι → Prop
  | 0 => Eq
  | k + 1 => fun a b => hyperReach A B (hyperRel A B k) a b ∧ hyperReach A B (hyperRel A B k) b a

/-- **M-connectivity of a two-layer network.** A two-layer network `(A, B)` on the nodes `ι` is
*M-connected* if some graph of the following sequence is strongly connected. The graph `𝐆¹` has
the single nodes as hypernodes; given `𝐆ᵏ`, the graph `𝐆ᵏ⁺¹` has the strongly connected
components of `𝐆ᵏ` as hypernodes. In each graph a hypernode `J` links to a hypernode `I` when some
node `i ∈ I` has `A i j₁ > 0` and `B i j₂ > 0` for some `j₁, j₂ ∈ J`. Strong connectivity of the
intersection graph, with a link `j → i` when `A i j > 0` and `B i j > 0`, implies M-connectivity
(`isMConnected_of_intersection`), and M-connectivity implies the strong connectivity of both
layers (`IsMConnected.reflTransGen_left`, `IsMConnected.reflTransGen_right`). -/
def IsMConnected (A B : ι → ι → ℝ) : Prop :=
  ∃ k, ∀ a b, hyperReach A B (hyperRel A B k) a b

-- Reachability from `J` stays in `J` when no node outside `J` is acted on from `J` through both
-- layers.
private theorem hyperReach_mem {A B : ι → ι → ℝ} {J : Set ι}
    (hJ : ∀ i ∉ J, ∀ j₁ ∈ J, ∀ j₂ ∈ J, ¬(0 < A i j₁ ∧ 0 < B i j₂)) {R : ι → ι → Prop}
    (hR : ∀ a b, R a b → (a ∈ J ↔ b ∈ J)) {a b : ι} (hab : hyperReach A B R a b)
    (ha : a ∈ J) : b ∈ J := by
  induction hab with
  | refl => exact ha
  | tail _ hstep ih =>
    rcases hstep with h | ⟨i, hib, j₁, j₂, hj₁, hj₂, hA, hB⟩
    · exact (hR _ _ h).1 ih
    · have h1 : j₁ ∈ J := (hR _ _ hj₁).2 ih
      have h2 : j₂ ∈ J := (hR _ _ hj₂).2 ih
      by_cases hi : i ∈ J
      · exact (hR _ _ hib).1 hi
      · exact absurd ⟨hA, hB⟩ (hJ i hi j₁ h1 j₂ h2)

private theorem hyperRel_mem {A B : ι → ι → ℝ} {J : Set ι}
    (hJ : ∀ i ∉ J, ∀ j₁ ∈ J, ∀ j₂ ∈ J, ¬(0 < A i j₁ ∧ 0 < B i j₂)) :
    ∀ k a b, hyperRel A B k a b → (a ∈ J ↔ b ∈ J) := by
  intro k
  induction k with
  | zero => intro a b h; rw [show b = a from (h : a = b).symm]
  | succ k ih =>
    intro a b h
    exact ⟨hyperReach_mem hJ ih h.1, hyperReach_mem hJ ih h.2⟩

-- M-connectivity splits every cut through both layers: for every nonempty proper set `J` of
-- nodes, some `i ∉ J` has `A i j₁ > 0` and `B i j₂ > 0` for some `j₁, j₂ ∈ J`.
theorem IsMConnected.exists_both {A B : ι → ι → ℝ} (h : IsMConnected A B) (J : Set ι)
    (hJ : J.Nonempty) (hJ' : J ≠ Set.univ) :
    ∃ i ∉ J, ∃ j₁ ∈ J, ∃ j₂ ∈ J, 0 < A i j₁ ∧ 0 < B i j₂ := by
  by_contra hno
  have hJ2 : ∀ i ∉ J, ∀ j₁ ∈ J, ∀ j₂ ∈ J, ¬(0 < A i j₁ ∧ 0 < B i j₂) :=
    fun i hi j₁ h₁ j₂ h₂ hAB => hno ⟨i, hi, j₁, h₁, j₂, h₂, hAB⟩
  obtain ⟨k, hk⟩ := h
  obtain ⟨a, ha⟩ := hJ
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 hJ'
  exact hb (hyperReach_mem hJ2 (hyperRel_mem hJ2 k) (hk a b) ha)

-- M-connectivity does not depend on the order of the two layers.
private theorem IsMConnected.symm {A B : ι → ι → ℝ} (h : IsMConnected A B) :
    IsMConnected B A := by
  have hreach : ∀ {R S : ι → ι → Prop}, R ≤ S → hyperReach A B R ≤ hyperReach B A S := fun hRS =>
    Relation.ReflTransGen.mono fun a b => Or.imp (hRS a b) fun ⟨i, hi, j, k, hj, hk, hA, hB⟩ =>
      ⟨i, hRS _ _ hi, k, j, hRS _ _ hk, hRS _ _ hj, hB, hA⟩
  have hrel : ∀ k, hyperRel A B k ≤ hyperRel B A k := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact fun a b h => ⟨hreach ih a b h.1, hreach ih b a h.2⟩
  exact h.imp fun k hk a b => hreach (hrel k) a b (hk a b)

/-- **A strongly connected intersection graph gives M-connectivity.** Let `(A, B)` be a two-layer
network on the nodes `ι`, and give its intersection graph a link `j → i` when `A i j > 0` and
`B i j > 0`. If the intersection graph is strongly connected, that is, for all nodes `a` and `b`
there is a path from `a` to `b` along its links (`Relation.ReflTransGen`), then `(A, B)` is
M-connected (`IsMConnected`).

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during
epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and
Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states this
sufficient condition for a finite set of nodes. -/
theorem isMConnected_of_intersection {A B : ι → ι → ℝ}
    (h : ∀ a b, Relation.ReflTransGen (fun j i => 0 < A i j ∧ 0 < B i j) a b) :
    IsMConnected A B :=
  ⟨0, fun a b => Relation.ReflTransGen.mono
    (fun _ _ hji => Or.inr ⟨_, rfl, _, _, rfl, rfl, hji.1, hji.2⟩) a b (h a b)⟩

/-- **The first layer of an M-connected network is strongly connected.** If a two-layer network
`(A, B)` on the nodes `ι` is M-connected (`IsMConnected`), then its first layer, with a link
`j → i` when `A i j > 0`, is strongly connected: for all nodes `a` and `b` there is a path from `a`
to `b` along its links (`Relation.ReflTransGen`).

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during
epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and
Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states, for a
finite set of nodes, that both layers being strongly connected is necessary for M-connectivity. -/
theorem IsMConnected.reflTransGen_left {A B : ι → ι → ℝ} (h : IsMConnected A B) (a b : ι) :
    Relation.ReflTransGen (fun j i => 0 < A i j) a b := by
  by_contra hab
  obtain ⟨i, hi, j₁, hj₁, -, -, hA, -⟩ := h.exists_both
    {c | Relation.ReflTransGen (fun j i => 0 < A i j) a c} ⟨a, .refl⟩
    ((Set.ne_univ_iff_exists_notMem _).2 ⟨b, hab⟩)
  exact hi (hj₁.tail hA)

/-- **The second layer of an M-connected network is strongly connected.** If a two-layer network
`(A, B)` on the nodes `ι` is M-connected (`IsMConnected`), then its second layer, with a link
`j → i` when `B i j > 0`, is strongly connected: for all nodes `a` and `b` there is a path from `a`
to `b` along its links (`Relation.ReflTransGen`).

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during
epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and
Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states, for a
finite set of nodes, that both layers being strongly connected is necessary for M-connectivity. -/
theorem IsMConnected.reflTransGen_right {A B : ι → ι → ℝ} (h : IsMConnected A B) (a b : ι) :
    Relation.ReflTransGen (fun j i => 0 < B i j) a b :=
  h.symm.reflTransGen_left a b

-- Chains of positive entries give positive entries of powers.
private theorem pow_apply_pos_of_transGen [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {a b : ι} (h : Relation.TransGen (fun j i => 0 < A i j) a b) :
    ∃ k > 0, 0 < (A ^ k) b a := by
  induction h with
  | single hab => exact ⟨1, one_pos, by simpa using hab⟩
  | @tail c d _ hcd ih =>
    obtain ⟨k, -, hpos⟩ := ih
    refine ⟨k + 1, k.succ_pos, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hcd hpos)
      (Finset.single_le_sum (f := fun x => A d x * (A ^ k) x a)
        (fun x _ => mul_nonneg (hA d x) (Matrix.pow_apply_nonneg hA k x a)) (Finset.mem_univ c))

-- On at least two nodes, the layers of an M-connected network with nonnegative entries are
-- irreducible matrices.
theorem IsMConnected.isIrreducible_left [Finite ι] [Nontrivial ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : IsMConnected A B) : A.IsIrreducible := by
  classical
  have := Fintype.ofFinite ι
  rw [Matrix.isIrreducible_iff_exists_pow_pos hA]
  intro i j
  obtain ⟨k, hk⟩ := exists_ne j
  exact pow_apply_pos_of_transGen hA (((Relation.reflTransGen_iff_eq_or_transGen.1
    (h.reflTransGen_left j k)).resolve_left hk).trans_left (h.reflTransGen_left k i))

theorem IsMConnected.isIrreducible_right [Finite ι] [Nontrivial ι] {A B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (h : IsMConnected A B) : B.IsIrreducible :=
  h.symm.isIrreducible_left hB

end MConnectivity

section Convergence

-- The Euclidean normalization `(√(∑ i, y i ^ 2))⁻¹ • y` of a vector `y` of `ι → ℝ`.
noncomputable def l2Normalize [Fintype ι] (y : ι → ℝ) : ι → ℝ := (√(∑ i, y i ^ 2))⁻¹ • y

/-- **Shifted normalized power iteration.** For a map `F` of `ι → ℝ`, with `ι` finite, a shift `c`
and a start `z₀`: `z 0 = z₀` and `z (k + 1) = (F (z k) + c • z k) / ‖F (z k) + c • z k‖₂`, where
`‖y‖₂ = √(∑ i, y i ^ 2)` is the Euclidean norm (and `y / 0 = 0`). -/
noncomputable def shiftedPowerIter [Fintype ι] (F : (ι → ℝ) → ι → ℝ) (c : ℝ) (z₀ : ι → ℝ) :
    ℕ → ι → ℝ
  | 0 => z₀
  | k + 1 => l2Normalize (F (shiftedPowerIter F c z₀ k) + c • shiftedPowerIter F c z₀ k)

-- Normalization ignores positive factors.
theorem l2Normalize_smul [Fintype ι] (y : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    l2Normalize (a • y) = l2Normalize y := by
  have hsum : ∑ i, (a • y) i ^ 2 = a ^ 2 * ∑ i, y i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [l2Normalize, hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul, l2Normalize]

-- A nonzero vector of `ι → ℝ`, for a finite `ι`, has a positive sum of squares.
private theorem sum_sq_pos [Fintype ι] {y : ι → ℝ} (hy : y ≠ 0) : 0 < ∑ i, y i ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩

-- `l2Normalize` is continuous at every nonzero vector.
theorem continuousAt_l2Normalize [Fintype ι] {y : ι → ℝ} (hy : y ≠ 0) :
    ContinuousAt l2Normalize y := by
  have hc : Continuous fun y : ι → ℝ => √(∑ i, y i ^ 2) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  exact (hc.continuousAt.inv₀ (Real.sqrt_pos.2 (sum_sq_pos hy)).ne').smul continuousAt_id

variable {F : (ι → ℝ) → ι → ℝ}

-- Let `F` be a homogeneous concave self-map of the cone that is continuous there and satisfies
-- condition C2, for a finite nonempty `ι`, and let `G x = c • x + F x`, with `c > 0`, fix a vector
-- `z` with positive entries. Then the iterates of `G` from every start with positive entries have
-- positive entries and converge to a positive multiple of `z`.
private theorem exists_tendsto_iterate [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) (hcont : ContinuousOn F (Set.Ici 0))
    {z : ι → ℝ} (hz : ∀ i, 0 < z i) {c : ℝ} (hc : 0 < c) (hGz : c • z + F z = z)
    {z₀ : ι → ℝ} (hz₀ : ∀ i, 0 < z₀ i) :
    (∀ k i, 0 < (fun x => c • x + F x)^[k] z₀ i) ∧
      ∃ α : ℝ, 0 < α ∧ Tendsto (fun k => (fun x => c • x + F x)^[k] z₀) atTop (𝓝 (α • z)) := by
  set G : (ι → ℝ) → ι → ℝ := fun x => c • x + F x
  have hG : IsConcaveHomogeneous G := hF.shift hc.le
  have hz0 : 0 ≤ z := fun i => (hz i).le
  have hfix : ∀ m, G^[m] z = z := Function.iterate_fixed hGz
  -- a lower bound by a multiple of `z` persists along the iteration
  have hlow : ∀ {t : ℝ} {j k : ℕ}, 0 ≤ t → j ≤ k → t • z ≤ G^[j] z₀ → t • z ≤ G^[k] z₀ := by
    intro t j k ht hjk h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hjk
    have h := (hG.iterate m).smul_le ht hz0 h
    rwa [hfix, ← Function.iterate_add_apply] at h
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => z₀ i / z i
  obtain ⟨a, ha, haz⟩ : ∃ a : ℝ, 0 < a ∧ a • z ≤ z₀ :=
    ⟨_, div_pos (hz₀ i) (hz i), fun j => (le_div_iff₀ (hz j)).1 (hi j)⟩
  have hpos : ∀ k i, 0 < G^[k] z₀ i := fun k i =>
    (mul_pos ha (hz i)).trans_le (hlow (j := 0) ha.le k.zero_le haz i)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => z₀ i / z i
  obtain ⟨b, hb, hbz⟩ : ∃ b : ℝ, 0 < b ∧ z₀ ≤ b • z :=
    ⟨_, div_pos (hz₀ i) (hz i), fun j => (div_le_iff₀ (hz j)).1 (hi j)⟩
  have hup : ∀ k, G^[k] z₀ ≤ b • z := fun k => by
    have h := (hG.iterate k).mono (fun i => (hz₀ i).le) hbz
    rwa [(hG.iterate k).homogeneous z hz0 b hb.le, hfix] at h
  -- the limit is `sSup S • z`, for the set `S` of the `t ≥ 0` with `t • z` below some iterate
  set S : Set ℝ := {t | 0 ≤ t ∧ ∃ k, t • z ≤ G^[k] z₀}
  have haS : a ∈ S := ⟨ha.le, 0, haz⟩
  have hS : BddAbove S :=
    ⟨b, fun t ⟨_, k, ht⟩ => le_of_mul_le_mul_right ((ht i).trans (hup k i)) (hz i)⟩
  have hα : 0 < sSup S := ha.trans_le (le_csSup hS haS)
  refine ⟨hpos, sSup S, hα, isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Set.Icc 0 _)
    (Eventually.of_forall fun k => ⟨fun i => (hpos k i).le, hup k⟩) fun y hy hcl => ?_⟩
  have hSy : S ⊆ {t | t • z ≤ y} := fun t ⟨ht0, k, hk⟩ => isClosed_Ici.mem_of_mapClusterPt hcl
    ((eventually_ge_atTop k).mono fun j hj => hlow ht0 hj hk)
  have hle : sSup S • z ≤ y := closure_minimal hSy (isClosed_le
    (continuous_id.smul continuous_const) continuous_const) (csSup_mem_closure ⟨_, haS⟩ hS)
  -- if the cluster point `y` were not `sSup S • z`, some iterate would exceed a larger multiple
  by_contra hne
  obtain ⟨m, t, hαt, ht⟩ := hF.exists_iterate_shift_mul_lt hC2 hc hz0 hα.le hle hne
  rw [hfix] at ht
  have hGm : ContinuousOn G^[m] (Set.Ici 0) :=
    ((continuousOn_id.const_smul c).add hcont).iterate hG.nonneg m
  obtain ⟨k, hk⟩ := (hcl.frequently (eventually_nhdsWithin_iff.1 (eventually_all.2 fun i =>
    (tendsto_pi_nhds.1 (hGm y hy.1) i).eventually_const_lt (ht i)))).exists
  refine (le_csSup hS ⟨hα.le.trans hαt.le, m + k, fun i => ?_⟩).not_gt hαt
  rw [Function.iterate_add_apply]
  exact (hk (fun i => (hpos k i).le) i).le

-- Convergence of the shifted normalized power iteration to the normalized Perron eigenvector.
theorem tendsto_shiftedPowerIter [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) (hcont : ContinuousOn F (Set.Ici 0))
    {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {c : ℝ} (hc : 0 < c)
    {z₀ : ι → ℝ} (hz₀ : ∀ i, 0 < z₀ i) :
    Tendsto (shiftedPowerIter F c z₀) atTop (𝓝 (l2Normalize z)) := by
  have hμ : 0 < c + μ := add_pos_of_pos_of_nonneg hc (hF.eigenvalue_nonneg hz hFz)
  -- a positive multiple `G` of `x ↦ c • x + F x` fixes `z`
  obtain ⟨ρ, hρ, hfix⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (ρ * c) • z + ρ • F z = z :=
    ⟨(c + μ)⁻¹, inv_pos.2 hμ, by rw [hFz, mul_smul, ← smul_add, ← add_smul, inv_smul_smul₀ hμ.ne']⟩
  have hC2' : SatisfiesC2 fun x => ρ • F x := fun J hJ hJ' =>
    (hC2 J hJ hJ').imp fun i ⟨hi, h⟩ => ⟨hi, mul_pos hρ h⟩
  obtain ⟨hpos, α, hα, hlim⟩ := exists_tendsto_iterate (hF.smul hρ.le) hC2' (hcont.const_smul ρ) hz
    (mul_pos hρ hc) hfix hz₀
  set G : (ι → ℝ) → ι → ℝ := fun x => (ρ * c) • x + ρ • F x
  -- the iteration is the normalization of the iterates of `G`
  have hstep : ∀ {a : ℝ} {y : ι → ℝ}, 0 < a → 0 ≤ y →
      l2Normalize (F (a • y) + c • a • y) = l2Normalize (G y) := fun {a y} ha hy => by
    rw [hF.homogeneous y hy a ha.le, smul_comm c, ← smul_add, l2Normalize_smul _ ha,
      ← l2Normalize_smul _ hρ, smul_add, smul_smul, add_comm]
  have hiter : ∀ k, shiftedPowerIter F c z₀ (k + 1) = l2Normalize (G^[k + 1] z₀) := fun k => by
    induction k with
    | zero => simpa [shiftedPowerIter] using hstep one_pos fun i => (hz₀ i).le
    | succ k ih =>
      rw [shiftedPowerIter, ih, Function.iterate_succ_apply' G (k + 1)]
      exact hstep (inv_pos.2 (Real.sqrt_pos.2 (sum_sq_pos (lt_of_strongLT (hpos _)).ne')))
        fun i => (hpos _ i).le
  rw [← tendsto_add_atTop_iff_nat 1, ← l2Normalize_smul z hα]
  simp only [hiter]
  exact ((continuousAt_l2Normalize (smul_ne_zero hα.ne' (lt_of_strongLT hz).ne')).tendsto.comp
    hlim).comp (tendsto_add_atTop_nat 1)

/-- **Nonlinear Perron–Frobenius theorem for homogeneous concave maps.** Let `ι` be a finite set
with at least two elements, and `F` a map of `ι → ℝ` that maps the nonnegative cone into itself,
is positively homogeneous of degree one, concave and continuous on the cone, and satisfies
condition C2. Then `F z = μ • z` for some `z` with positive entries and `∑ i, z i ^ 2 = 1` and
some `μ > 0`; every eigenvector `w ≠ 0` of `F` in the cone, `F w = ν • w`, has `ν = μ` and
`w = t • z` for some `t > 0`; and for every `c > 0` and every `z₀` with positive entries, the
shifted normalized power iteration `z (k + 1) = (F (z k) + c • z k) / ‖F (z k) + c • z k‖₂`,
`z 0 = z₀`, converges to `z`.

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, IEEE Transactions on Network
Science and Engineering 6 (2019), Theorem 4, which states it without the continuity hypothesis
and without the dimension hypothesis, and gives convergence from every nonzero start in the cone.
Its positive eigenvalue fails in dimension one, where `F = 0` satisfies every other
hypothesis. -/
theorem IsConcaveHomogeneous.nonlinear_perron_frobenius [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F)
    (hcont : ContinuousOn F (Set.Ici 0)) :
    ∃ z : ι → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧ ∑ i, z i ^ 2 = 1 ∧ F z = μ • z ∧ 0 < μ ∧
      (∀ (w : ι → ℝ) (ν : ℝ), 0 ≤ w → w ≠ 0 → F w = ν • w →
        ν = μ ∧ ∃ t : ℝ, 0 < t ∧ w = t • z) ∧
      ∀ c : ℝ, 0 < c → ∀ z₀ : ι → ℝ, (∀ i, 0 < z₀ i) →
        Tendsto (shiftedPowerIter F c z₀) atTop (𝓝 z) := by
  obtain ⟨w, hw, μ, hFw⟩ := hF.exists_pos_eigenvector hC2 hcont
  have hs : 0 < ∑ i, w i ^ 2 := sum_sq_pos (lt_of_strongLT hw).ne'
  have hsq : 0 < (√(∑ i, w i ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
  have hz : ∀ i, 0 < l2Normalize w i := fun i => mul_pos hsq (hw i)
  have hFz : F (l2Normalize w) = μ • l2Normalize w := by
    rw [l2Normalize, hF.homogeneous w (fun i => (hw i).le) _ hsq.le, hFw, smul_comm]
  refine ⟨l2Normalize w, μ, hz, ?_, hFz, hF.eigenvalue_pos hC2 hz hFz, fun w' ν hw'0 hw'ne hFw' =>
    hF.eq_smul_of_eigenvector hC2 (hF.pos_of_eigenvector hC2 hw'0 hw'ne hFw') hz hFw' hFz,
    fun c hc z₀ hz₀ => ?_⟩
  · simp only [l2Normalize, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  · rw [← l2Normalize_smul w hsq]
    exact tendsto_shiftedPowerIter hF hC2 hcont hz hFz hc hz₀

end Convergence

end ConcavePerronFrobenius
