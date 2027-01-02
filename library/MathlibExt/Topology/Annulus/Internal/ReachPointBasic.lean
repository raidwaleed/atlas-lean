/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.IsometryForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Isometries over a point: the setting

For an isometry `W` of hyperbolic modules with finite bases we follow the images of the basis
vectors of the first part. The vectors of a set `S` are already mapped to basis vectors of the first
part; the image of one more basis vector is isotropic, orthogonal to them and primitive on the
remaining coordinates.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}

private theorem Geo.dot_eq_sum [Fintype B.ι] (x y : N) : B.dot x y = ∑ b, B.basis.repr x b *
    B.basis.repr y b := by
  conv_lhs => rw [← B.basis.sum_repr x]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Geo.dot_basis_left]

-- The vectors of `S` are mapped to basis vectors of the first part.
@[nolint docBlame]
structure Good (W : HIso (-ε) A B) (S : Finset A.ι) (σ : A.ι → B.ι) : Prop where
  inj : Set.InjOn σ S
  map : ∀ a ∈ S, W.f (A.basis a, 0) = (B.basis (σ a), 0)

-- A good isometry stays good after an isometry that fixes the images of the treated basis
-- vectors.
theorem Good.comp {W : HIso (-ε) A B} {S : Finset A.ι} {σ : A.ι → B.ι} (h : Good W S σ)
    (G : HIso (-ε) B B)
    (hG : ∀ a ∈ S, G.f (B.basis (σ a), 0) = (B.basis (σ a), 0)) : Good (G.comp W) S σ :=
  ⟨h.inj, fun a ha => by
    change G.f (W.f _) = _
    rw [h.map a ha, hG a ha]⟩

variable [DecidableEq B.ι]

-- The remaining coordinates.
@[nolint docBlame]
noncomputable def restCoords [Fintype B.ι] (S : Finset A.ι) (σ : A.ι → B.ι) : Finset B.ι :=
  Finset.univ.filter fun b => b ∉ S.image σ

-- The remaining indices are those that are not images of treated ones.
theorem mem_restCoords [Fintype B.ι] {S : Finset A.ι} {σ : A.ι → B.ι} {b : B.ι} :
    b ∈ restCoords S σ ↔ ∀ a ∈ S, σ a ≠ b := by
  simp [restCoords]

variable (hε : ε * ε = 1) {W : HIso (-ε) A B} {S : Finset A.ι} {σ : A.ι → B.ι} (h : Good W S σ)
  {a : A.ι}
  (ha : a ∉ S)
include hε h ha

omit [DecidableEq B.ι] ha in
-- The image of a new basis vector is orthogonal to the old ones.
theorem Good.snd_eq_zero {a' : A.ι} (ha' : a' ∈ S) : B.basis.repr (W.f (A.basis a, 0)).2 (σ a') =
    0 := by
  have h1 := W.hb_f hε (A.basis a, 0) (A.basis a', 0)
  rw [h.map a' ha'] at h1
  simp only [hb, map_zero, LinearMap.zero_apply, mul_zero, sub_zero, Geo.dot_basis_right] at h1
  exact h1

omit ha in
-- The image of a new basis vector is primitive on the remaining coordinates.
theorem Good.exists_primitive [Fintype B.ι] (ha : a ∉ S) : ∃ α β : B.ι → ℤ, ∑ b ∈ restCoords S σ,
    (α b * B.basis.repr (W.f (A.basis a, 0)).1 b + β b * B.basis.repr (W.f (A.basis a, 0)).2 b) =
    1 := by
  classical
  let ψ : N × N →ₗ[ℤ] ℤ := (A.basis.coord a).comp ((LinearMap.fst ℤ M M).comp W.g.toFun)
  refine ⟨fun b => ψ (B.basis b, 0), fun b => ψ (0, B.basis b), ?_⟩
  set x := W.f (A.basis a, 0) with hx
  have h1 : ψ x = 1 := by
    simp only [ψ, LinearMap.comp_apply, hx]
    change A.basis.repr (W.g (W.f (A.basis a, 0))).1 a = 1
    rw [W.g_f]
    simp
  have h2 : x = ∑ b, (B.basis.repr x.1 b • (B.basis b, (0 : N)) + B.basis.repr x.2 b •
      ((0 : N), B.basis b)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
      exact (B.basis.sum_repr x.1).symm
    · rw [Prod.snd_sum]
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
      exact (B.basis.sum_repr x.2).symm
  rw [h2, map_sum] at h1
  simp only [map_add, map_zsmul, smul_eq_mul] at h1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∉ S.image σ)] at h1
  have h3 : ∑ b ∈ Finset.univ.filter (fun b => ¬ b ∉ S.image σ),
      (B.basis.repr x.1 b * ψ (B.basis b, 0) + B.basis.repr x.2 b * ψ (0, B.basis b)) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image] at hb
    obtain ⟨a', ha', rfl⟩ := hb
    have h4 : ψ (B.basis (σ a'), 0) = 0 := by
      simp only [ψ, LinearMap.comp_apply]
      change A.basis.repr (W.g (B.basis (σ a'), 0)).1 a = 0
      rw [← h.map a' ha', W.g_f]
      simp only [Basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun h5 => ha (h5 ▸ ha'))
    rw [h4, h.snd_eq_zero hε ha', mul_zero, zero_mul, add_zero]
  rw [h3, add_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

omit ha in
-- The image of a new basis vector is isotropic.
theorem Good.exists_isotropic [Fintype B.ι] : ∃ c : ℤ, ∑ b ∈ restCoords S σ,
    B.basis.repr (W.f (A.basis a, 0)).2 b * B.basis.repr (W.f (A.basis a, 0)).1 b = (1 + ε) *
    c := by
  classical
  obtain ⟨c, hc⟩ := W.dot_hyp_f (A.basis a, 0)
  refine ⟨c, ?_⟩
  rw [Geo.dot_eq_sum] at hc
  simp only [map_zero, LinearMap.zero_apply, zero_add] at hc
  rw [← hc, restCoords, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∉ S.image σ)]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun b hb => ?_)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image] at hb
  obtain ⟨a', ha', rfl⟩ := hb
  rw [h.snd_eq_zero hε ha', zero_mul]

end MathlibExt.Topology.Annulus.Internal
