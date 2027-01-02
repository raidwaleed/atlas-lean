/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl
public import MathlibExt.Analysis.PDE.WeakEnergy
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith

/-!
# Slices and primitives in the lactate model

Use the half-open time interval for all integrated estimates. In particular the spatial
derivative of a displacement has its own primitive representation, even though the
specified temporal representative concerns only the displacement itself.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.InwardPatches
open MathlibExt.Analysis.PDE.TimePrimitive

variable {d : ℕ} {D : C2Domain d} {T : ℝ} {u₀ g₀ : E d → ℝ} {u v f g : ℝ → E d → ℝ}
  {i : Fin d}

namespace C2Domain

/-- The spatial volume of the model domain is finite by
`Bornology.IsBounded.measure_lt_top` and `MeasureTheory.isFiniteMeasure_restrict`. -/
public theorem finite_volume (D : C2Domain d) : IsFiniteMeasure (volume.restrict D.carrier) :=
  isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne

/-- Every model domain has a finite inward cover by regularity of its defining function. -/
public theorem inward (D : C2Domain d) : HasInwardCover D.carrier :=
  exists_inward_cover D.isBounded (D.contDiff_ρ.of_le (by norm_num)) D.carrier_eq D.fderiv_ne_zero

/-- By `MeasureTheory.Measure.prod_restrict` and nullity of the time endpoint, the open
model cylinder carries the product of the time measure on `(0,T]` with spatial volume
restricted to the model domain. -/
public theorem cylinder_measure (D : C2Domain d) (T : ℝ) :
    volume.restrict (cylinder T D.carrier) =
      (volume.restrict (Ioc 0 T)).prod (volume.restrict D.carrier) := by
  rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

local notation "μ" => volume.restrict D.carrier
local notation "ν" => volume.restrict (Ioc 0 T)

/-- A slice derivative gives square integrability of both fields and the spatial weak
derivative identity at almost every time on `(0,T]`. -/
public theorem IsSliceDeriv.data (h : D.IsSliceDeriv T i u g) :
    OnCylinder μ T u ∧ OnCylinder μ T g ∧
      ∀ᵐ t ∂ν, IsWeakPartialDerivOn D.carrier i (u t) (g t) := by
  rw [IsSliceDeriv, cylinder_measure, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  exact h

/-- On the model domain, differences of two square-integrable fields with
square-integrable weak partials have the difference of those weak partials. -/
public theorem weak_sub {a b c e : E d → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hc : MemLp c 2 μ) (he : MemLp e 2 μ) (h₁ : IsWeakPartialDerivOn D.carrier i a c)
    (h₂ : IsWeakPartialDerivOn D.carrier i b e) :
    IsWeakPartialDerivOn D.carrier i (a - b) (c - e) := by
  intro φ hφ
  have hp : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hd : MemLp (partialDeriv i φ) 2 μ :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (f := fun x => a x * partialDeriv i φ x)
    (g := fun x => b x * partialDeriv i φ x) (ha.integrable_mul hd) (hb.integrable_mul hd),
    integral_sub (f := fun x => c x * φ x) (g := fun x => e x * φ x)
      (hc.integrable_mul hp) (he.integrable_mul hp), h₁ _ hφ, h₂ _ hφ]
  abel

/-- Subtracting two spatial slice derivatives gives the corresponding slice derivative of
the difference on the same model cylinder. -/
public theorem IsSliceDeriv.sub (h : D.IsSliceDeriv T i u f) (h' : D.IsSliceDeriv T i v g) :
    D.IsSliceDeriv T i (u - v) (f - g) := by
  obtain ⟨hu, hf, hw⟩ := h.data
  obtain ⟨hv, hg, hw'⟩ := h'.data
  rw [IsSliceDeriv, cylinder_measure, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ⟨hu.sub hv, hf.sub hg, ?_⟩
  filter_upwards [slices hu, slices hv, slices hf, slices hg, hw, hw']
    with t ha hb hc he h₁ h₂ using weak_sub ha hb hc he h₁ h₂

/-- The difference of two time primitives with the same initial value is a primitive
of the difference of the velocities from zero, at each time in `[0,T]`. -/
public theorem IsTimePrimitive.sub {w : ℝ → E d → ℝ}
    (hu : D.IsTimePrimitive T u₀ v u) (hf : D.IsTimePrimitive T u₀ w f) :
    D.IsTimePrimitive T 0 (v - w) (u - f) := by
  refine ⟨hu.1.sub hf.1, ?_⟩
  intro t ht
  let : IsFiniteMeasure μ := D.finite_volume
  have hv := hu.1
  have hw := hf.1
  rw [cylinder_measure] at hv hw
  filter_upwards [hu.2 t ht, hf.2 t ht,
    ((on_prefix hv ht.2).integrable (by norm_num)).prod_left_ae,
    ((on_prefix hw ht.2).integrable (by norm_num)).prod_left_ae] with x hx hy hi hj
  change Integrable (fun s => v s x) (volume.restrict (Ioc 0 t)) at hi
  change Integrable (fun s => w s x) (volume.restrict (Ioc 0 t)) at hj
  simp only [Pi.sub_apply, Pi.zero_apply, zero_add, hx, hy, integral_sub hi hj]
  abel

/-- Spatial weak partials in `L²` of the same function on the model domain agree
almost everywhere. -/
public theorem unique_partial {a b c : E d → ℝ} (hb : MemLp b 2 μ) (hc : MemLp c 2 μ)
    (h₁ : IsWeakPartialDerivOn D.carrier i a b) (h₂ : IsWeakPartialDerivOn D.carrier i a c) :
    b =ᵐ[μ] c := by
  let : IsFiniteMeasure μ := D.finite_volume
  have hi : IntegrableOn (b - c) D.carrier := (hb.sub hc).integrable (by norm_num)
  apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
  have hz := D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn ?_
  · filter_upwards [hz] with x hx hxD using sub_eq_zero.mp (hx hxD)
  intro φ hφ hs hs'
  have htest : IsTestFunctionOn D.carrier φ := ⟨hφ, hs, hs'⟩
  have hp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D.carrier) (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs' h)), zero_smul])]
  simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
  rw [integral_sub (f := fun x => φ x * b x) (g := fun x => φ x * c x)
    (hp.integrable_mul hb) (hp.integrable_mul hc)]
  simp only [mul_comm (φ _)]
  exact sub_eq_zero.mpr (neg_injective ((h₁ φ htest).symm.trans (h₂ φ htest)))

/-- If `u` is a time primitive of `v`, the initial value and its `i`th weak partial are in
`L²`, and `f, g` are the `i`th spatial slice derivatives of `u, v`, then `f` is the primitive
of `g` from that initial partial almost everywhere in time and space. -/
public theorem IsTimePrimitive.partial (ht : D.IsTimePrimitive T u₀ v u)
    (h₀ : MemLp u₀ 2 μ) (hg₀ : MemLp g₀ 2 μ) (hd : IsWeakPartialDerivOn D.carrier i u₀ g₀)
    (hf : D.IsSliceDeriv T i u f) (hg : D.IsSliceDeriv T i v g) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f t x = g₀ x + ∫ s in Ioc 0 t, g s x := by
  obtain ⟨-, hf, hf'⟩ := hf.data
  obtain ⟨hv, hg, hg'⟩ := hg.data
  filter_upwards [slices hf, hf', ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ ht₃
  have hvt := (primitive_bound hv (Ioc_subset_Icc_self ht₃)).1
  have hgt := (primitive_bound hg (Ioc_subset_Icc_self ht₃)).1
  refine unique_partial ht₁ (hg₀.add hgt) ht₂ ?_
  intro φ hφ
  have hp : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hdp : MemLp (partialDeriv i φ) 2 μ :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)
  have hv' : (∫ x in D.carrier, u t x * partialDeriv i φ x) =
      ∫ x in D.carrier, (u₀ x + ∫ r in Ioc 0 t, v r x) * partialDeriv i φ x := by
    apply integral_congr_ae
    filter_upwards [ht.2 t (Ioc_subset_Icc_self ht₃)] with x hx using congrArg (· * _) hx
  rw [hv']
  simp only [add_mul]
  rw [integral_add (f := fun x => u₀ x * partialDeriv i φ x)
      (g := fun x => (∫ r in Ioc 0 t, v r x) * partialDeriv i φ x)
      (h₀.integrable_mul hdp) (hvt.integrable_mul hdp),
    integral_add (f := fun x => g₀ x * φ x) (g := fun x => (∫ r in Ioc 0 t, g r x) * φ x)
      (hg₀.integrable_mul hp) (hgt.integrable_mul hp), hd _ hφ,
    primitive_pair hv ht₃.2 hdp, primitive_pair hg ht₃.2 hp, neg_add]
  congr 1
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht₃.2)) hg']
    with s hs using hs φ hφ

/-- Squared spatial `L²` norm at a time, as a real integral. -/
@[expose] public noncomputable def mass (D : C2Domain d) (u : ℝ → E d → ℝ) (t : ℝ) :=
  ∫ x in D.carrier, u t x ^ 2

/-- Total squared spatial `L²` norm of a family of gradient components at a time. -/
@[expose] public noncomputable def gradientMass (D : C2Domain d) (G : Fin d → ℝ → E d → ℝ)
    (t : ℝ) := ∑ i, D.mass (G i) t

/-- The squared `L²` norm of any slice is nonnegative, also with the convention that an
undefined integral is zero. -/
public theorem mass_nonneg (D : C2Domain d) (u : ℝ → E d → ℝ) (t : ℝ) : 0 ≤ D.mass u t :=
  integral_nonneg fun _ => sq_nonneg _

/-- For a square-integrable field on the model cylinder, its squared spatial norm is
integrable in time up to any `S ≤ T`. -/
public theorem mass_integrable (hu : OnCylinder μ T u) {S : ℝ} (hs : S ≤ T) :
    IntegrableOn (D.mass u) (Ioc 0 S) := (on_prefix hu hs).integrable_sq.integral_prod_left

/-- The squared spatial norms of a family of square-integrable gradient components have
an integrable sum on each time interval `(0,S]`, `S ≤ T`. -/
public theorem gradientMass_integrable {G : Fin d → ℝ → E d → ℝ}
    (hG : ∀ i, OnCylinder μ T (G i)) {S : ℝ} (hs : S ≤ T) :
    IntegrableOn (D.gradientMass G) (Ioc 0 S) :=
  integrable_finsetSum _ fun i _ => mass_integrable (hG i) hs

end C2Domain

namespace Model

/-- On a model cylinder of positive dimension, both components of a bounded control are
square integrable. -/
public theorem ControlBound.onCylinder {P : Model d} {R : ℝ}
    {χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} (hc : P.ControlBound R χ) (hd : 0 < d) :
    OnCylinder (volume.restrict P.dom.carrier) P.T χ.1 ∧
    OnCylinder (volume.restrict P.dom.carrier) P.T χ.2 := by
  let : IsFiniteMeasure (volume.restrict P.dom.carrier) := P.dom.finite_volume
  obtain ⟨⟨G, hG, -⟩, hχ, hχ'⟩ := hc
  rw [P.dom.cylinder_measure] at hχ hχ'
  refine ⟨(hG ⟨0, hd⟩).data.1, MemLp.of_bound hχ R ?_⟩
  filter_upwards [hχ'] with p hp using hp.2

end Model
end Domains.Biology.CancerGenomics.LactateDamageControl
