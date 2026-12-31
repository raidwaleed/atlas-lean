/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Maps.Proper.Basic

/-! # Supporting planes at boundary points in Euclidean three-space -/

public section

namespace BoundarySupport

open Set Metric NormedSpace
open scoped InnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- At each boundary point `p` of a closed convex set `K` in Euclidean three-space there
is a supporting plane through `p` with unit normal `n`. The point belongs to `K`, and
all of `K` lies in the closed half-space `⟪n, x - p⟫ ≤ 0`. The set may be unbounded or
have empty interior.

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and
surfaces* (third printing, arXiv:2012.11814v7, 2025, Appendix A, §D, Lemma A.18,
p. 179)][petrunin2025curves] (not read; unverified).

Source: R. Webster, *Convexity*, 1994 (not read; unverified). -/
theorem supporting_plane_normal (K : Set V) (hc : IsClosed K) (hK : Convex ℝ K)
    (p : V) (hp : p ∈ frontier K) :
    ∃ n : V, ‖n‖ = 1 ∧ p ∈ K ∧ ∀ x ∈ K, ⟪n, x - p⟫_ℝ ≤ 0 := by
  rw [frontier_eq_closure_inter_closure, hc.closure_eq] at hp
  -- Project away the unit normal. Compactness of the sphere keeps the image closed.
  let S : Set (V × sphere (0 : V) 1) := ⋂ x ∈ K, {z | ⟪z.2.val, x - z.1⟫_ℝ ≤ 0}
  have hS : IsClosed S := by
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    exact continuous_snd.subtype_val.inner (continuous_const.sub continuous_fst)
  have hext : Kᶜ ⊆ Prod.fst '' S := by
    intro y hy
    obtain ⟨f, t, hf, ht⟩ := geometric_hahn_banach_closed_point hK hc hy
    let v := (InnerProductSpace.toDual ℝ V).symm f
    have hsep (x : V) (hx : x ∈ K) : ⟪v, x - y⟫_ℝ < 0 := by
      rw [InnerProductSpace.toDual_symm_apply, map_sub]
      exact sub_neg.mpr ((hf x hx).trans ht)
    have hv : v ≠ 0 := by
      intro h
      simpa [h] using hsep p hp.1
    refine ⟨(y, ⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize hv)⟩),
      mem_iInter₂.mpr ?_, rfl⟩
    intro x hx
    change ⟪normalize v, x - y⟫_ℝ ≤ 0
    rw [NormedSpace.normalize, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) (hsep x hx).le
  obtain ⟨⟨_, n⟩, hn, rfl⟩ := closure_minimal hext (isClosedMap_fst_of_compactSpace S hS) hp.2
  exact ⟨n, norm_eq_of_mem_sphere n, hp.1, mem_iInter₂.mp hn⟩

end BoundarySupport
