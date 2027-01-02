/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Nutrient
import MathlibExt.Analysis.PDE.NeumannLevelBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar diffusion estimates in the lactate model

For each of the two equations with a square-integrable time derivative, estimate the
weak Laplacian on a time prefix by pairing it with that derivative. The elliptic bound
then gives a measurable majorant for the squared difference at almost every spatial point.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.TimePrimitive
open MathlibExt.Analysis.PDE.WeakEnergy
open MathlibExt.Analysis.PDE.NeumannLevelBound

variable {d : ℕ} {D : C2Domain d} {T : ℝ} {u₀ : E d → ℝ} {u v F : ℝ → E d → ℝ}
  {G : Fin d → ℝ → E d → ℝ}

local notation "μ" => volume.restrict D.carrier
local notation "ν" => volume.restrict (Ioc 0 T)

/-- Scalar diffusion balance: `u` is the primitive of `v` from `u₀`, `G` gives its spatial
slice derivatives, and `F` is square integrable. At almost every time in `(0,T]`, `v - F`
is the weak Neumann Laplacian tested on all compact smooth whole-space functions. -/
public structure HeatBalance (D : C2Domain d) (T : ℝ) (u₀ : E d → ℝ)
    (u v : ℝ → E d → ℝ) (G : Fin d → ℝ → E d → ℝ) (F : ℝ → E d → ℝ) : Prop where
  /-- Time primitive, including the initial condition. -/
  time : D.IsTimePrimitive T u₀ v u
  /-- Spatial slice derivatives. -/
  grad : ∀ i, D.IsSliceDeriv T i u (G i)
  /-- Square integrability of the forcing. -/
  source : OnCylinder (volume.restrict D.carrier) T F
  /-- Neumann identity. -/
  balance : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ, IsTestFunctionOn univ φ →
    (∫ x in D.carrier, (v t x - F t x) * φ x) +
      (∑ i, ∫ x in D.carrier, G i t x * partialDeriv i φ x) = 0

/-- Two diffusion balances with the same initial datum give a zero-initial balance for
their difference, with the difference of their sources. -/
public theorem HeatBalance.sub {u' v' F' : ℝ → E d → ℝ} {G' : Fin d → ℝ → E d → ℝ}
    (h : D.HeatBalance T u₀ u v G F) (h' : D.HeatBalance T u₀ u' v' G' F') :
    D.HeatBalance T 0 (u - u') (v - v') (G - G') (F - F') := by
  refine ⟨h.time.sub h'.time, fun i => (h.grad i).sub (h'.grad i), h.source.sub h'.source, ?_⟩
  have hv := h.time.1
  have hv' := h'.time.1
  rw [cylinder_measure] at hv hv'
  filter_upwards [h.balance, h'.balance, slices (f := v) hv, slices (f := v') hv',
    slices h.source, slices h'.source, ae_all_iff.mpr fun i => slices (h.grad i).data.2.1,
    ae_all_iff.mpr fun i => slices (h'.grad i).data.2.1] with t ht ht' ha ha' hb hb' hc hc' φ hφ
  have hp : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hdp (i) : MemLp (partialDeriv i φ) 2 μ :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)
  have hq : (∫ x in D.carrier, ((v - v') t x - (F - F') t x) * φ x) =
      (∫ x in D.carrier, (v t x - F t x) * φ x) - ∫ x in D.carrier, (v' t x - F' t x) * φ x := by
    refine Eq.trans ?_ (integral_sub ((ha.sub hb).integrable_mul hp)
      ((ha'.sub hb').integrable_mul hp))
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  have hg (i) : (∫ x in D.carrier, (G - G') i t x * partialDeriv i φ x) =
      (∫ x in D.carrier, G i t x * partialDeriv i φ x) -
      ∫ x in D.carrier, G' i t x * partialDeriv i φ x := by
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub ((hc i).integrable_mul (hdp i)) ((hc' i).integrable_mul (hdp i))
  simp only [hq, hg, Finset.sum_sub_distrib]
  linarith only [ht φ hφ, ht' φ hφ]

private theorem weak_primitive (h : D.HeatBalance T 0 u v G F) :
    WeakPrimitive D.carrier T u F (-G) := by
  intro t ht φ hφ
  have hv : OnCylinder μ T v := by
    have hv := h.time.1
    rwa [cylinder_measure] at hv
  have hp : MemLp φ 2 μ := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hdp (i) : MemLp (partialDeriv i φ) 2 μ :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)
  have he : (∫ x, u t x * φ x ∂μ) = ∫ r in Ioc 0 t, ∫ x, v r x * φ x ∂μ := by
    rw [← primitive_pair hv ht.2 hp]
    apply integral_congr_ae
    filter_upwards [h.time.2 t (Ioc_subset_Icc_self ht)] with x hx
    simp [hx]
  have hi : IntegrableOn (fun r => ∫ x, F r x * φ x ∂μ) (Ioc 0 t) :=
    ((on_prefix h.source ht.2).integrable_mul (hp.comp_snd _)).integral_prod_left
  have hj (i) : IntegrableOn (fun r => ∫ x, (-G) i r x * partialDeriv i φ x ∂μ) (Ioc 0 t) :=
    ((on_prefix (h.grad i).data.2.1 ht.2).neg.integrable_mul
      ((hdp i).comp_snd _)).integral_prod_left
  rw [he, ← integral_finsetSum _ (fun i _ => hj i),
    ← integral_add hi (integrable_finsetSum _ (fun i _ => hj i))]
  apply integral_congr_ae
  apply ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2))
  filter_upwards [h.balance, slices hv, slices h.source] with r hr hv' hf'
  have eq := hr φ hφ
  simp only [sub_mul] at eq
  rw [integral_sub (f := fun x => v r x * φ x) (g := fun x => F r x * φ x)
    (hv'.integrable_mul hp) (hf'.integrable_mul hp)] at eq
  simp only [Pi.neg_apply, neg_mul, integral_neg, Finset.sum_neg_distrib]
  linarith only [eq]

private theorem energy (hd : 0 < d) (h : D.HeatBalance T 0 u v G F) :
    ∀ᵐ S ∂ν, D.mass u S + (∫ t in Ioc 0 S, D.gradientMass G t) ≤
      (∫ t in Ioc 0 S, D.mass F t) + ∫ t in Ioc 0 S, D.mass u t := by
  have hv := h.time.1
  rw [cylinder_measure] at hv
  have hs (t) (ht : t ∈ Ioc 0 T) : MemLp (u t) 2 μ := by
    refine (primitive_bound hv (Ioc_subset_Icc_self ht)).1.ae_eq ?_
    filter_upwards [h.time.2 t (Ioc_subset_Icc_self ht)] with x hx using by simpa using hx.symm
  have he := energy_estimate (C := 1) (g := -G) (h.grad ⟨0, hd⟩).data.1 h.source
    (fun i => (h.grad i).data.2.1.neg) h.source hs h.grad (weak_primitive h) ?_
  · simpa only [one_mul] using he
  · filter_upwards with t
    filter_upwards with x
    simp only [Pi.neg_apply, neg_mul, ← sq, Finset.sum_neg_distrib]
    have hn : 0 ≤ ∑ i, G i t x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hn, sq_nonneg (F t x - u t x)]

private theorem laplacian_bound (hd : 0 < d) (h : D.HeatBalance T 0 u v G F)
    {S : ℝ} (hS : S ∈ Icc 0 T) :
    (∫ t in Ioc 0 S, D.mass (v - F) t) ≤ ∫ t in Ioc 0 S, D.mass F t := by
  have hv : OnCylinder μ T v := by
    have hv := h.time.1
    rwa [cylinder_measure] at hv
  have hq : OnCylinder μ T (v - F) := hv.sub h.source
  have ht : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u t x = ∫ s in Ioc 0 t, v s x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Pi.zero_apply, zero_add] using h.time.2 t (Ioc_subset_Icc_self ht)
  have hle := laplacian_pair_nonpos D.isOpen D.isBounded D.inward (h.grad ⟨0, hd⟩).data.1
    hv hq (fun i => (h.grad i).data.2.1) (fun i => (h.grad i).data.2.2) ht h.balance hS
  have hpair : IntegrableOn (fun t => ∫ x, v t x * (v - F) t x ∂μ) (Ioc 0 S) :=
    ((on_prefix hv hS.2).integrable_mul (on_prefix hq hS.2)).integral_prod_left
  refine le_trans (b := (∫ t in Ioc 0 S, D.mass F t) +
    2 * ∫ t in Ioc 0 S, ∫ x, v t x * (v - F) t x ∂μ) ?_ (by linarith)
  rw [← integral_const_mul, ← integral_add (mass_integrable h.source hS.2) (hpair.const_mul 2)]
  apply integral_mono_ae (mass_integrable hq hS.2)
    ((mass_integrable h.source hS.2).add (hpair.const_mul 2))
  apply ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hS.2))
  filter_upwards [slices hv, slices hq, slices h.source] with t ha hb hc
  have hmul : Integrable (fun x => v t x * (v - F) t x) μ := ha.integrable_mul hb
  change (∫ x, (v - F) t x ^ 2 ∂μ) ≤ (∫ x, F t x ^ 2 ∂μ) + 2 * ∫ x, v t x * (v - F) t x ∂μ
  rw [← integral_const_mul, ← integral_add hc.integrable_sq (hmul.const_mul 2)]
  apply integral_mono hb.integrable_sq (hc.integrable_sq.add (hmul.const_mul 2))
  intro x
  simp only [Pi.add_apply, Pi.sub_apply]
  nlinarith [sq_nonneg (v t x)]

/-- On a model domain of dimension between one and three, every zero-initial scalar
diffusion balance obeys the energy inequality at almost every terminal time. A nonnegative
integrable function of time bounds the squared value almost everywhere in time and space.
Its integral up to any time in `[0,T]` is bounded by a common positive domain constant times
the sum of the integrated squared forcing and value norms up to that time. -/
public theorem scalar_estimate (D : C2Domain d) (hd : 0 < d) (hd' : d ≤ 3) :
    ∃ K > (0 : ℝ), ∀ {T : ℝ} {u v F : ℝ → E d → ℝ} {G : Fin d → ℝ → E d → ℝ},
      D.HeatBalance T 0 u v G F →
      (∀ᵐ S ∂volume.restrict (Ioc 0 T), D.mass u S + (∫ t in Ioc 0 S, D.gradientMass G t) ≤
        (∫ t in Ioc 0 S, D.mass F t) + ∫ t in Ioc 0 S, D.mass u t) ∧
      ∃ M : ℝ → ℝ, (∀ t, 0 ≤ M t) ∧ IntegrableOn M (Ioc 0 T) ∧
        (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume.restrict D.carrier, u t x ^ 2 ≤ M t) ∧
        ∀ S ∈ Icc 0 T, (∫ t in Ioc 0 S, M t) ≤ K *
          ((∫ t in Ioc 0 S, D.mass F t) + ∫ t in Ioc 0 S, D.mass u t) := by
  obtain ⟨K, hK, hℓ⟩ := exists_sq_bound hd' D.isOpen D.isBounded D.inward
  refine ⟨K, hK, ?_⟩
  intro T u v F G h
  have hu := (h.grad ⟨0, hd⟩).data.1
  have hv := h.time.1
  rw [cylinder_measure] at hv
  have hq : OnCylinder (volume.restrict D.carrier) T (v - F) := hv.sub h.source
  have hg (i) := (h.grad i).data.2.1
  refine ⟨energy hd h, fun t => K * (D.mass u t + D.mass (v - F) t),
    fun t => mul_nonneg hK.le (add_nonneg (D.mass_nonneg _ _) (D.mass_nonneg _ _)),
    ((mass_integrable hu le_rfl).add (mass_integrable hq le_rfl)).const_mul K, ?_, ?_⟩
  · filter_upwards [slices hu, slices hq, ae_all_iff.mpr fun i => slices (hg i),
      ae_all_iff.mpr fun i => (h.grad i).data.2.2, h.balance] with t ha hb hc he ht
    exact hℓ (u t) ((v - F) t) (fun i => G i t) ha hb (fun i => ⟨hc i, he i⟩) ht
  · intro S hS
    rw [integral_const_mul, integral_add (mass_integrable hu hS.2) (mass_integrable hq hS.2),
      add_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add (laplacian_bound hd h hS) le_rfl) hK.le

end Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain
