/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Model
public import Domains.Biology.CancerGenomics.LactateControlDependence.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The integrated lactate balance with volume coefficients

The prescribed boundary supply is kept separate until the two weak equations are
subtracted. The two unknown traces are eliminated with the same extended normal field.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.TimePrimitive
open MathlibExt.Analysis.PDE.WeakEnergy

variable {d : ℕ} (P : Model d) (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d)

/-- Lactate production by the second control minus cellular uptake. -/
@[expose] public noncomputable def feed (t : ℝ) (x : E d) :=
  χ.2 t x * P.S (s.φ t x) (s.z t x) - P.uptake (s.φ t x) (s.σ t x) (s.z t x)

/-- The coefficient of the test value in the lactate equation after elimination of the
unknown trace: net production minus the divergence of lactate times the extended normal. -/
@[expose] public noncomputable def robinValue (t : ℝ) (x : E d) :=
  P.feed χ s t x - ∑ i, (s.σ t x * partialDeriv i (P.dom.field i) x +
    s.Dσ i t x * P.dom.field i x)

/-- Coefficient of the `i`th test partial in the volume representation of the lactate
primitive: negative lactate gradient minus lactate times the extended normal component. -/
@[expose] public noncomputable def robinFlux (D : C2Domain d) (i : Fin d) (t : ℝ) (x : E d) :=
  -(s.Dσ i t x + s.σ t x * D.field i x)

variable {P χ s} {R : ℝ}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)
local notation "Q" => Measure.prod (volume.restrict (Ioc 0 P.T)) (volume.restrict P.dom.carrier)

private theorem feed_mem (hP : P.Hypotheses) (hχ : P.ControlBound R χ)
    (hs : P.IsWeakSolution χ s) : OnCylinder μ P.T (P.feed χ s) := by
  let : IsFiniteMeasure μ := P.dom.finite_volume
  have hd : 0 < d := by rcases hP.dim with h | h <;> omega
  let i : Fin d := ⟨0, hd⟩
  have hy := (hs.φ_grad i).data.1.aestronglyMeasurable
  have hz := (hs.z_grad i).data.1.aestronglyMeasurable
  have hσ := (hs.σ_grad i).data.1.aestronglyMeasurable
  have hχ₂ := (hχ.onCylinder hd).2
  obtain ⟨K, hK⟩ := hP.k₁_bounds
  obtain ⟨c, C, hpos, hc⟩ := hP.k₂_bounds
  obtain ⟨B, hB⟩ := hP.S_bounds
  have hS : MemLp (fun p : ℝ × E d => P.S (s.φ p.1 p.2) (s.z p.1 p.2)) ⊤ Q := by
    refine memLp_top_of_bound (hP.S_contDiff.continuous.comp_aestronglyMeasurable
      (hy.prodMk hz)) B (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hB _ _).1]
    exact (hB _ _).2
  have hu : MemLp (fun p : ℝ × E d =>
      P.uptake (s.φ p.1 p.2) (s.σ p.1 p.2) (s.z p.1 p.2)) 2 Q := by
    have h1 := hP.k₁_contDiff.continuous.comp_aestronglyMeasurable (hy.prodMk hz)
    have h2 := hP.k₂_contDiff.continuous.comp_aestronglyMeasurable (hy.prodMk hz)
    refine MemLp.of_bound (((h1.aemeasurable.mul hσ.aemeasurable).div
      (h2.aemeasurable.add hσ.aemeasurable)).aestronglyMeasurable) K ?_
    obtain ⟨M, hM⟩ := hs.σ_bounds
    rw [P.dom.cylinder_measure] at hM
    filter_upwards [hM] with p hp
    have hu := P.uptake_mem_Icc (φ := s.φ p.1 p.2) (z := s.z p.1 p.2)
      (hK _ _).1 (hK _ _).2 (hpos.trans_le (hc _ _).1) hp.1
    rw [Real.norm_of_nonneg hu.1]
    exact hu.2
  exact (hχ₂.mul (r := 2) hS).sub hu

/-- The net lactate source and both types of volume coefficient lie in `L²` on the
half-open model cylinder for a bounded control and a weak solution under (H1)–(H9). -/
public theorem IsWeakSolution.robin_mem (hs : P.IsWeakSolution χ s) (hP : P.Hypotheses)
    (hχ : P.ControlBound R χ) :
    OnCylinder μ P.T (P.feed χ s) ∧ OnCylinder μ P.T (P.robinValue χ s) ∧
      ∀ i, OnCylinder μ P.T (robinFlux s P.dom i) := by
  have htop {b : E d → ℝ} (hb : Continuous b) : MemLp (fun p : ℝ × E d => b p.2) ⊤ Q := by
    obtain ⟨C, hc⟩ := P.dom.isBounded.isCompact_closure.exists_bound_of_continuousOn hb.continuousOn
    apply memLp_top_of_bound (hb.comp continuous_snd).aestronglyMeasurable C
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem P.dom.isOpen.measurableSet)]
      with p hp using hc _ (subset_closure hp)
  have hb (i) := htop (P.dom.field_contDiff i).continuous
  have hd (i) : Continuous (partialDeriv i (P.dom.field i)) :=
    ((P.dom.field_contDiff i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf := feed_mem hP hχ hs
  have hu : OnCylinder μ P.T s.σ := (hs.σ_grad ⟨0, by rcases hP.dim with h|h <;> omega⟩).data.1
  have hg (i) := (hs.σ_grad i).data.2.1
  refine ⟨hf, hf.sub (memLp_finsetSum _ (fun i _ => ?_)), fun i => ?_⟩
  · exact (hu.mul (r := 2) (htop (hd i))).add ((hg i).mul (r := 2) (hb i))
  · exact ((hg i).add (hu.mul (r := 2) (hb i))).neg

private theorem slice_balance (hs : P.IsWeakSolution χ s) (hP : P.Hypotheses)
    (hχ : P.ControlBound R χ) {η : E d → ℝ} (hη : IsTestFunctionOn univ η) :
    ∀ᵐ t ∂ν,
      (∫ x in P.dom.carrier, ((∑ i, s.Dσ i t x * partialDeriv i η x) +
          P.uptake (s.φ t x) (s.σ t x) (s.z t x) * η x -
          χ.2 t x * P.S (s.φ t x) (s.z t x) * η x)) +
        (∫ x, (s.σb t x - P.σΓ t x) * η x ∂P.dom.surface) =
      -((∫ x, P.robinValue χ s t x * η x ∂μ) +
        (∑ i, ∫ x, robinFlux s P.dom i t x * partialDeriv i η x ∂μ) +
        ∫ x, P.σΓ t x * η x ∂P.dom.surface) := by
  let : IsFiniteMeasure P.dom.surface := P.dom.finite_surface
  let : IsFiniteMeasure μ := P.dom.finite_volume
  obtain ⟨hL, hF, hG⟩ := hs.robin_mem hP hχ
  have ht := hs.σb_trace
  have hb := hs.σb_memLp
  have hΓ := hP.σΓ_memLp
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at ht hb hΓ
  have hd (i) := (hs.σ_grad i).data.2.1
  filter_upwards [ht, slices hb, slices hΓ, slices hL, slices hF,
    ae_all_iff.mpr (fun i => slices (hG i)), ae_all_iff.mpr (fun i => slices (hd i)),
    ae_restrict_mem measurableSet_Ioc] with t ht' hb' hΓ' hL' hF' hG' hd' ht₀
  have hu := hs.σ_slice t (Ioc_subset_Icc_self ht₀)
  have hp : MemLp η 2 μ := hη.1.continuous.memLp_of_hasCompactSupport hη.2.1
  have hp' : MemLp η 2 P.dom.surface := hη.1.continuous.memLp_of_hasCompactSupport hη.2.1
  have hdp (i) : MemLp (partialDeriv i η) 2 μ :=
    ((hη.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hη.2.1.fderiv_apply ℝ _)
  have htrace := P.dom.boundary_pair (g := fun i => s.Dσ i t) hu hd' hb' ht' hη
  let B := P.dom.field
  let L (i : Fin d) x := s.σ t x *
    (B i x * partialDeriv i η x + η x * partialDeriv i (B i) x)
  let H (i : Fin d) x := s.Dσ i t x * (B i x * η x)
  let G (i : Fin d) x := robinFlux s P.dom i t x * partialDeriv i η x
  let W (i : Fin d) x := s.Dσ i t x * partialDeriv i η x
  have hi {b : E d → ℝ} (h : Continuous b) : MemLp b ⊤ μ := by
    obtain ⟨C, hc⟩ := P.dom.isBounded.isCompact_closure.exists_bound_of_continuousOn h.continuousOn
    exact memLp_top_of_bound h.aestronglyMeasurable C ((ae_restrict_mem
      P.dom.isOpen.measurableSet).mono fun _ hx => hc _ (subset_closure hx))
  have hB (i) := hi (P.dom.field_contDiff i).continuous
  have hB' (i) : MemLp (partialDeriv i (B i)) ⊤ μ :=
    hi (((P.dom.field_contDiff i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hLi (i) : Integrable (L i) μ := hu.integrable_mul
    (((hB i).mul (r := 2) (hdp i)).add (hp.mul (r := 2) (hB' i)))
  have hHi (i) : Integrable (H i) μ := (hd' i).integrable_mul ((hB i).mul (r := 2) hp)
  have hGi (i) : Integrable (G i) μ := (hG' i).integrable_mul (hdp i)
  have hWi (i) : Integrable (W i) μ := (hd' i).integrable_mul (hdp i)
  have hLHS : Integrable (fun x => (∑ i, W i x) +
      P.uptake (s.φ t x) (s.σ t x) (s.z t x) * η x - χ.2 t x *
        P.S (s.φ t x) (s.z t x) * η x) μ := by
    refine ((integrable_finsetSum Finset.univ (fun i _ => hWi i)).sub
      (hL'.integrable_mul hp)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, feed]
    ring
  have hFg : Integrable (fun x => P.robinValue χ s t x * η x) μ := hF'.integrable_mul hp
  have hLH (i) : Integrable (fun x => L i x + H i x) μ := (hLi i).add (hHi i)
  have hsum : (∑ i, ((∫ x, L i x ∂μ) + ∫ x, H i x ∂μ)) =
      ∫ x, ∑ i, (L i x + H i x) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hLH i)]
    exact Finset.sum_congr rfl fun i _ => (integral_add (hLi i) (hHi i)).symm
  have hvol : (∫ x, (∑ i, W i x) + P.uptake (s.φ t x) (s.σ t x) (s.z t x) * η x -
      χ.2 t x * P.S (s.φ t x) (s.z t x) * η x ∂μ) +
      (∫ x, s.σb t x * η x ∂P.dom.surface) =
      -((∫ x, P.robinValue χ s t x * η x ∂μ) + ∑ i, ∫ x, G i x ∂μ) := by
    change (∫ x, s.σb t x * η x ∂P.dom.surface) =
      ∑ i, ((∫ x, L i x ∂μ) + ∫ x, H i x ∂μ) at htrace
    rw [htrace, hsum, ← integral_add hLHS (integrable_finsetSum _ (fun i _ => hLH i)),
      ← integral_finsetSum _ (fun i _ => hGi i),
      ← integral_add hFg (integrable_finsetSum _ (fun i _ => hGi i)), ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have he : (∑ i, W i x) + (∑ i, (L i x + H i x)) + (∑ i, G i x) =
        ∑ i, (s.σ t x * partialDeriv i (P.dom.field i) x + s.Dσ i t x * P.dom.field i x) * η x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold W G L H B robinFlux
      ring
    simp only [robinValue, feed, sub_mul, Finset.sum_mul]
    linarith only [he]
  simp only [sub_mul]
  rw [integral_sub (f := fun x => s.σb t x * η x) (g := fun x => P.σΓ t x * η x)
    (hb'.integrable_mul hp') (hΓ'.integrable_mul hp')]
  unfold G W at hvol
  linarith only [hvol]

private theorem integrated (hs : P.IsWeakSolution χ s) (hP : P.Hypotheses)
    (hχ : P.ControlBound R χ) {t : ℝ} (ht : t ∈ Ioc 0 P.T)
    {η : E d → ℝ} (hη : IsTestFunctionOn univ η) :
    (∫ x, s.σ t x * η x ∂μ) = (∫ x, P.σ₀ x * η x ∂μ) +
      (∫ r in Ioc 0 t, ∫ x, P.robinValue χ s r x * η x ∂μ) +
      (∑ i, ∫ r in Ioc 0 t, ∫ x, robinFlux s P.dom i r x * partialDeriv i η x ∂μ) +
      ∫ r in Ioc 0 t, ∫ x, P.σΓ r x * η x ∂P.dom.surface := by
  let : IsFiniteMeasure P.dom.surface := P.dom.finite_surface
  obtain ⟨-, hf, hg⟩ := hs.robin_mem hP hχ
  have hΓ := hP.σΓ_memLp
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hΓ
  have hp : MemLp η 2 μ := hη.1.continuous.memLp_of_hasCompactSupport hη.2.1
  have hp' : MemLp η 2 P.dom.surface := hη.1.continuous.memLp_of_hasCompactSupport hη.2.1
  have hdp (i) : MemLp (partialDeriv i η) 2 μ :=
    ((hη.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hη.2.1.fderiv_apply ℝ _)
  have hi : IntegrableOn (fun r => ∫ x, P.robinValue χ s r x * η x ∂μ) (Ioc 0 t) :=
    ((on_prefix hf ht.2).integrable_mul (hp.comp_snd _)).integral_prod_left
  have hj (i) : IntegrableOn (fun r => ∫ x, robinFlux s P.dom i r x * partialDeriv i η x ∂μ)
      (Ioc 0 t) := ((on_prefix (hg i) ht.2).integrable_mul ((hdp i).comp_snd _)).integral_prod_left
  have hk : IntegrableOn (fun r => ∫ x, P.σΓ r x * η x ∂P.dom.surface) (Ioc 0 t) :=
    ((on_prefix hΓ ht.2).integrable_mul (hp'.comp_snd _)).integral_prod_left
  have h := hs.σ_eq t (Ioc_subset_Icc_self ht) η hη
  have he := ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2))
    (slice_balance hs hP hχ hη)
  have hij : IntegrableOn (fun r => (∫ x, P.robinValue χ s r x * η x ∂μ) +
      ∑ i, ∫ x, robinFlux s P.dom i r x * partialDeriv i η x ∂μ) (Ioc 0 t) :=
    hi.add (integrable_finsetSum Finset.univ (fun i _ => hj i))
  rw [integral_congr_ae he, integral_neg, integral_add hij hk,
    integral_add hi (integrable_finsetSum _ (fun i _ => hj i)),
    integral_finsetSum _ (fun i _ => hj i)] at h
  linarith

/-- For two weak solutions of the same model satisfying (H1)–(H9), with both controls
bounded by `R`, the lactate difference is the weak primitive of the differences of the
volume coefficients. No boundary datum occurs on the right. -/
public theorem IsWeakSolution.lactate_primitive
    {χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s' : State d}
    (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s') (hP : P.Hypotheses)
    (hχ : P.ControlBound R χ) (hχ' : P.ControlBound R χ') :
    WeakPrimitive P.dom.carrier P.T (s.σ - s'.σ) (P.robinValue χ s - P.robinValue χ' s')
      (fun i => robinFlux s P.dom i - robinFlux s' P.dom i) := by
  intro t ht η hη
  obtain ⟨-, hf, hg⟩ := hs.robin_mem hP hχ
  obtain ⟨-, hf', hg'⟩ := hs'.robin_mem hP hχ'
  have hp : MemLp η 2 μ := hη.1.continuous.memLp_of_hasCompactSupport hη.2.1
  have hdp (i) : MemLp (partialDeriv i η) 2 μ :=
    ((hη.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hη.2.1.fderiv_apply ℝ _)
  have hsub {v v' : ℝ → E d → ℝ} {φ : E d → ℝ} (hv : OnCylinder μ P.T v)
      (hv' : OnCylinder μ P.T v') (hφ : MemLp φ 2 μ) :
      (∫ r in Ioc 0 t, ∫ x, (v - v') r x * φ x ∂μ) =
        (∫ r in Ioc 0 t, ∫ x, v r x * φ x ∂μ) - ∫ r in Ioc 0 t, ∫ x, v' r x * φ x ∂μ := by
    have hi := on_prefix hv ht.2
    have hi' := on_prefix hv' ht.2
    have hj : IntegrableOn (fun r => ∫ x, v r x * φ x ∂μ) (Ioc 0 t) :=
      (hi.integrable_mul (hφ.comp_snd _)).integral_prod_left
    have hj' : IntegrableOn (fun r => ∫ x, v' r x * φ x ∂μ) (Ioc 0 t) :=
      (hi'.integrable_mul (hφ.comp_snd _)).integral_prod_left
    rw [← integral_sub hj hj']
    apply integral_congr_ae
    filter_upwards [slices hi, slices hi'] with r hr hr'
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (hr.integrable_mul hφ) (hr'.integrable_mul hφ)
  have hi := hs.σ_slice t (Ioc_subset_Icc_self ht)
  have hi' := hs'.σ_slice t (Ioc_subset_Icc_self ht)
  simp only [hsub hf hf' hp, fun i => hsub (hg i) (hg' i) (hdp i), Finset.sum_sub_distrib]
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (f := fun x => s.σ t x * η x) (g := fun x => s'.σ t x * η x)
    (hi.integrable_mul hp) (hi'.integrable_mul hp), integrated hs hP hχ ht hη,
    integrated hs' hP hχ' ht hη]
  ring

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
