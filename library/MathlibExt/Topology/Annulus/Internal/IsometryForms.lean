/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachIff
public import MathlibExt.Topology.Annulus.Internal.FiniteGeo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# The forms preserved by an isometry of hyperbolic modules

An isometry of hyperbolic modules preserves the bilinear form of the hyperbolic modules, which is
symmetric for `ε = -1` and alternating for `ε = 1`, and it preserves the quadratic form modulo
`1 + ε`.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}

-- The bilinear form of the hyperbolic module.
@[nolint docBlame]
noncomputable def hb (ε : ℤ) (B : Geo X N) (x y : N × N) : ℤ := B.dot x.2 y.1 - ε * B.dot x.1 y.2

-- The bilinear form of the hyperbolic module in terms of the scalar product.
theorem dot_lam_hyp (x y : N × N) : (B.prod B).dot (lam (-ε) (hyp B) x) y = hb ε B x y := by
  rw [Geo.dot_prod]
  simp only [lam_apply, hyp_apply, star_hyp_apply, Prod.fst_add, Prod.snd_add, hb]
  change B.dot (x.2 + (-ε) • 0) y.1 + B.dot (0 + (-ε) • x.1) y.2 = _
  simp only [smul_zero, add_zero, zero_add, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  ring

-- An isometry preserves the bilinear form.
theorem HIso.hb_f (hε : ε * ε = 1) (W : HIso (-ε) A B) (x y : M × M) : hb ε B (W.f x)
    (W.f y) = hb ε A x y := by
  have h1 := W.isom.lam_eq (by rw [neg_mul_neg, hε])
  rw [lam_pull] at h1
  have h2 := congrArg (fun F : BHom (A.prod A) (A.prod A) => (A.prod A).dot (F x) y) h1
  simp only [pull_apply] at h2
  rw [← dot_lam_hyp, ← dot_lam_hyp, BHom.dot_right]
  exact h2

-- An isometry and its inverse are adjoint for the bilinear form.
theorem HIso.hb_g (hε : ε * ε = 1) (W : HIso (-ε) A B) (x : N × N) (y : M × M) :
    hb ε A (W.g x) y = hb ε B x (W.f y) := by
  rw [← W.hb_f hε, W.f_g]

-- The quadratic value of the image of a vector.
theorem HIso.dot_hyp_f (W : HIso (-ε) A B) (x : M × M) :
    ∃ c : ℤ, B.dot (W.f x).2 (W.f x).1 = A.dot x.2 x.1 + (1 + ε) * c := by
  obtain ⟨χ, h⟩ := W.isom
  have h2 : (A.prod A).dot (χ.star x) x = (A.prod A).dot (χ x) x := by
    rw [(A.prod A).dot_comm, BHom.dot_right, BHom.star_star]
  have h1 := congrArg (fun z => (A.prod A).dot z x) (h x)
  beta_reduce at h1
  rw [pull_apply, ← BHom.dot_right] at h1
  rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
    h2] at h1
  rw [Geo.dot_prod, Geo.dot_prod, hyp_apply, hyp_apply] at h1
  simp only [map_zero, LinearMap.zero_apply, add_zero, smul_eq_mul] at h1
  exact ⟨(A.prod A).dot (χ x) x, by linear_combination h1⟩

end MathlibExt.Topology.Annulus.Internal
