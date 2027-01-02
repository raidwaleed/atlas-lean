/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.MeasureTheory.Function.CompactApproximation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# The actual compact-support inclusion into vector-valued Haar L2

Continuous compact-support vectors map into the original Lp H 2 measure
carrier with their literal almost-everywhere values, original integral squared
norm and, for an inner-product target, original integral inner product.
Compact-local Radon approximation proves dense range without global normality,
countability, separability or sigma-finiteness assumptions.

The inclusion and its norm formula need only a measure finite on compact sets
whose σ-algebra contains the open sets, and a complex normed target; dense range
uses a regular Borel measure on a locally compact R₁ space. Regular Radon measures
with Hilbert-space targets are the special case, which includes the original Haar
measure on every locally compact group. Its target stays the actual Lp space; no
completed-tensor comparison is selected as data here.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped ENNReal NNReal Topology CompactlySupported InnerProductSpace

namespace MeasureTheory
namespace HaarL2

noncomputable section

universe uG uH

variable {G : Type uG} [TopologicalSpace G] [MeasurableSpace G]
variable (μ : Measure G)

section Finite

variable [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

section NormedH

variable {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Let `G` be a topological space whose σ-algebra contains the open sets, let `μ` be a measure on
`G` that is finite on compact sets, and let `H` be a complex normed space. A regular measure on the
Borel σ-algebra and a complex inner-product space `H` form a special case.

The compact-support linear inclusion into the vector-valued L2 space. -/
def compactSupportInclusion : C_c(G, H) →ₗ[ℂ] Lp H 2 μ where
  toFun f :=
    ((map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport).toLp (f : G → H)
  map_add' f g := by
    exact MemLp.toLp_add
      ((map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport)
      ((map_continuous g).memLp_of_hasCompactSupport g.hasCompactSupport)
  map_smul' c f := by
    have hf : MemLp (f : G → H) 2 μ :=
      (map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport
    have hcf : MemLp ((c • f : C_c(G, H)) : G → H) 2 μ :=
      (map_continuous (c • f)).memLp_of_hasCompactSupport (c • f).hasCompactSupport
    apply Lp.ext
    filter_upwards [hcf.coeFn_toLp, hf.coeFn_toLp,
      Lp.coeFn_smul c (hf.toLp (f : G → H))] with s h₁ h₂ h₃
    rw [RingHom.id_apply, h₁, h₃]
    change c • f s = c • (hf.toLp (f : G → H)) s
    rw [h₂]

/-- Let `G` be a topological space whose σ-algebra contains the open sets, let `μ` be a measure on
`G` that is finite on compact sets, and let `H` be a complex normed space. A regular measure on the
Borel σ-algebra and a complex inner-product space `H` form a special case.

The inclusion has the exact compact-support representative almost everywhere. -/
theorem compactSupportInclusion_ae_eq (f : C_c(G, H)) :
    compactSupportInclusion (H := H) μ f =ᵐ[μ] (f : G → H) :=
  MemLp.coeFn_toLp ((map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport)

end NormedH

section InnerH

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Let `G` be a topological space whose σ-algebra contains the open sets, let `μ` be a measure on
`G` that is finite on compact sets, and let `H` be a complex normed inner-product space. A regular
measure on the Borel σ-algebra is a special case.

The compact-support integral is the L2 inner product, linear in the second variable. -/
theorem compactSupportInclusion_inner (f g : C_c(G, H)) :
    ⟪compactSupportInclusion (H := H) μ f, compactSupportInclusion μ g⟫_ℂ =
      ∫ s : G, ⟪f s, g s⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [compactSupportInclusion_ae_eq μ f,
    compactSupportInclusion_ae_eq μ g] with s hf hg
  rw [hf, hg]

end InnerH

section NormedH

variable {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Let `G` be a topological space whose σ-algebra contains the open sets, let `μ` be a measure on
`G` that is finite on compact sets, and let `H` be a complex normed space. A regular measure on the
Borel σ-algebra and a complex inner-product space `H` form a special case.

The inclusion preserves the exact squared integral norm. -/
theorem norm_compactSupportInclusion_sq (f : C_c(G, H)) :
    ‖compactSupportInclusion (H := H) μ f‖ ^ 2 = ∫ s : G, ‖f s‖ ^ 2 ∂μ := by
  let ζ := compactSupportInclusion (H := H) μ f
  have h := (Lp.memLp ζ).eLpNorm_eq_integral_rpow_norm (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top
  have hnn : 0 ≤ ∫ s : G, ‖(ζ : G → H) s‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun _ => by positivity
  change ‖ζ‖ ^ 2 = _
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  apply integral_congr_ae
  filter_upwards [compactSupportInclusion_ae_eq μ f] with s hs
  rw [hs]

end NormedH

end Finite

section Dense

variable {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable [BorelSpace G] [μ.Regular] [R1Space G] [LocallyCompactSpace G]

/-- Let `G` be a topological space with its Borel σ-algebra, let `μ` be a regular measure on `G`,
and let `H` be a complex normed space. Assume `G` is locally compact and R₁. A complex
inner-product space `H` is a special case.

Compact-support vectors are dense in the vector-valued L2 space for a regular measure. -/
theorem denseRange_compactSupportInclusion :
    DenseRange (compactSupportInclusion (H := H) μ) := by
  intro ξ
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨f, hfcomp, happrox, hfcont, hf⟩ :=
    MeasureTheory.locallyCompactVectorApprox μ ENNReal.ofNat_ne_top (Lp.memLp ξ)
      (ENNReal.ofReal_pos.mpr hhalf).ne'
  let F : C_c(G, H) := ⟨⟨f, hfcont⟩, hfcomp⟩
  have hF : compactSupportInclusion (H := H) μ F = hf.toLp f := by
    apply Lp.ext
    exact (compactSupportInclusion_ae_eq μ F).trans hf.coeFn_toLp.symm
  have hedist : edist ξ (compactSupportInclusion (H := H) μ F) =
      eLpNorm ((ξ : G → H) - f) 2 μ := by
    rw [hF]
    simpa only [Lp.toLp_coeFn] using
      (Lp.edist_toLp_toLp (ξ : G → H) f (Lp.memLp ξ) hf)
  have hdist : dist ξ (compactSupportInclusion (H := H) μ F) ≤ ε / 2 := by
    have h : ENNReal.ofReal (dist ξ (compactSupportInclusion (H := H) μ F)) ≤
        ENNReal.ofReal (ε / 2) := by
      rw [← edist_dist, hedist]
      exact happrox
    exact (ENNReal.ofReal_le_ofReal_iff hhalf.le).mp h
  exact ⟨compactSupportInclusion (H := H) μ F, ⟨F, rfl⟩, hdist.trans_lt (half_lt_self hε)⟩

end Dense

end

end HaarL2
end MeasureTheory
