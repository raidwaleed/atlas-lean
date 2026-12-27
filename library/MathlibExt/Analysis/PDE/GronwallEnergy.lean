/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.GronwallIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Energy bounds with almost-everywhere time hypotheses

Applying the integral form of Gronwall to the primitive avoids imposing a pointwise
condition on a chosen representative. Bounds on the primitive persist at the final time.
-/

namespace MathlibExt.Analysis.PDE.GronwallEnergy

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.ODE

variable {T C : ℝ} {v g : ℝ → ℝ}

/-- Let `v,g` be nonnegative everywhere and integrable on `(0,T]`, with
`v(t) ≤ g(t) + C ∫₀ᵗ v` almost everywhere there for `C ≥ 0`. Then at every `S ∈ [0,T]`
the integral of `v` up to `S` is at most `exp(C T)` times the integral of `g` up to `T`.
This uses `MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral` on the primitive. -/
public theorem integral_bound (hc : 0 ≤ C) (hv : IntegrableOn v (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T)) (hv₀ : ∀ t, 0 ≤ v t) (hg₀ : ∀ t, 0 ≤ g t)
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), v t ≤ g t + C * ∫ s in Ioc 0 t, v s)
    {S : ℝ} (hs : S ∈ Icc 0 T) :
    (∫ s in Ioc 0 S, v s) ≤ Real.exp (C * T) * ∫ s in Ioc 0 T, g s := by
  let V t := ∫ s in Ioc 0 t, v s
  let G := ∫ s in Ioc 0 T, g s
  have hi : ContinuousOn V (Icc 0 T) := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (f := v) (a := 0) (by finiteness)).mpr hv)
  have hn (t) (_ : t ∈ Icc 0 T) : 0 ≤ V t := integral_nonneg hv₀
  have he (t) (ht : t ∈ Icc 0 T) : V t ≤ G + C * ∫ r in (0 : ℝ)..t, V r := by
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hf : IntegrableOn V (Ioc 0 t) :=
      hi.integrableOn_Icc.mono_set (hsub.trans Ioc_subset_Icc_self)
    have ha := integral_mono_ae (hv.mono_set hsub) ((hg.mono_set hsub).add (hf.const_mul C))
      (ae_mono (Measure.restrict_mono_set volume hsub) h)
    rw [integral_add' (hg.mono_set hsub) (hf.const_mul C), integral_const_mul] at ha
    rw [intervalIntegral.integral_of_le ht.1]
    exact ha.trans (add_le_add (setIntegral_mono_set hg (Eventually.of_forall hg₀)
      (Eventually.of_forall fun _ hx => hsub hx)) le_rfl)
  have hb := le_mul_exp_of_le_add_integral hc hi.integrableOn_Icc hn he S hs
  rw [mul_comm]
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hs.2 hc)) (integral_nonneg hg₀))

/-- On a positive interval, a constant bound for almost every prefix integral of an
integrable function is also a bound for the integral on the entire interval. -/
public theorem terminal_bound (hT : 0 < T) (hv : IntegrableOn v (Ioc 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ s in Ioc 0 t, v s) ≤ C) :
    (∫ s in Ioc 0 T, v s) ≤ C := by
  by_contra! hlt
  have hc := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (f := v) (a := 0) (by finiteness)).mpr hv)
  have he : ∀ᶠ t in 𝓝[<] T, C < ∫ s in Ioc 0 t, v s := by
    have ha : 𝓝[<] T ≤ 𝓝[Icc 0 T] T := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Icc_mem_nhdsLT hT))
    exact (hc T (right_mem_Icc.mpr hT.le)).tendsto.mono_left ha (lt_mem_nhds hlt)
  obtain ⟨a, ha, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (he.and (Ioc_mem_nhdsLT hT))
  have hp : volume (Ioo a T) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne'
  have hm : Ioo a T ⊆ Ioc 0 T := fun _ hx => (hu hx).2
  obtain ⟨t, ht, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_mono (Measure.restrict_mono_set volume hm) h)
  exact ht'.not_gt (hu ht).1

end MathlibExt.Analysis.PDE.GronwallEnergy
