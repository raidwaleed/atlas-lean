/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl
public import MathlibExt.Analysis.PDE.TimePrimitive
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import MathlibExt.Analysis.PDE.RobinTrace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary pairings in the lactate equation

The denominator `√(|∇ρ|² + ρ²)` never vanishes and equals `|∇ρ|` on the boundary.
This gives a global `C¹` field with which to turn the trace term into a volume pairing.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.RobinTrace

variable {d : ℕ} (D : C2Domain d)

private theorem boundary_zero (x : E d) (hx : x ∈ frontier D.carrier) : D.ρ x = 0 := by
  rw [D.carrier_eq] at hx
  exact frontier_lt_subset_eq D.contDiff_ρ.continuous continuous_const hx

/-- The normalized surface measure of a bounded regular `C²` sublevel domain is finite. -/
public theorem finite_surface : IsFiniteMeasure D.surface := by
  -- As in BoundaryDrugInjectionDecay, the inverse chart on the tangent hyperplane
  -- covers a boundary neighborhood. Here the dimension in the measure is a natural.
  constructor
  rw [surface, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  apply ENNReal.mul_lt_top (ENNReal.div_lt_top measure_ball_lt_top.ne (by positivity))
  have hc := D.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  apply hc.measure_lt_top_of_nhdsWithin
  intro x hx
  let L := fderiv ℝ D.ρ x
  have hn : L.toLinearMap ≠ 0 := fun e => D.fderiv_ne_zero x (D.boundary_zero x hx)
    (ContinuousLinearMap.ext fun y => LinearMap.congr_fun e y)
  obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.mpr hn 1
  change L u = 1 at hu
  let P := LinearMap.ker L.toLinearMap
  have hdim : Module.finrank ℝ P = d - 1 := by
    have hd : Module.finrank ℝ P + 1 = d := by
      simpa [E, P] using Module.Dual.finrank_ker_add_one_of_ne_zero hn
    omega
  let F := fun y => y + (D.ρ y - L y) • u
  have hF : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ (E d) : E d →L[ℝ] E d) x := by
    have hd : HasStrictFDerivAt D.ρ L x := D.contDiff_ρ.hasStrictFDerivAt (by norm_num)
    have h0 := (hasStrictFDerivAt_id (𝕜 := ℝ) x).add ((hd.sub L.hasStrictFDerivAt).smul_const u)
    rw [sub_self, ContinuousLinearMap.zero_smulRight, add_zero] at h0
    exact h0
  obtain ⟨K, s, hs, hK⟩ := hF.to_localInverse.exists_lipschitzOnWith
  let r := ‖F x‖ + 1
  let B := Subtype.val '' (Metric.closedBall (0 : P) r)
  have hb : Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) B < ⊤ := by
    have hi : Isometry (Subtype.val : P → E d) := fun _ _ => rfl
    unfold B
    rw [← hdim, hi.hausdorffMeasure_image (.inl (by positivity))]
    exact (isCompact_closedBall _ _).measure_lt_top
  refine ⟨_, ?_, lt_of_le_of_lt ((hK.mono (inter_subset_left (t := B))).hausdorffMeasure_image_le
    (show 0 ≤ ((d - 1 : ℕ) : ℝ) by positivity))
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        ENNReal.coe_ne_top) ((measure_mono inter_subset_right).trans_lt hb))⟩
  have hf := hF.hasFDerivAt.continuousAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hF.eventually_left_inverse,
    mem_nhdsWithin_of_mem_nhds (hf hs), mem_nhdsWithin_of_mem_nhds
      (hf.norm.eventually (gt_mem_nhds (show ‖F x‖ < r by dsimp [r]; linarith)))]
    with y hy he hys hyr
  refine ⟨F y, ⟨hys, ?_⟩, he⟩
  have hyp : F y ∈ P := by
    change L (F y) = 0
    simp [F, hu, D.boundary_zero y hy]
  exact ⟨⟨F y, hyp⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hyr, rfl⟩

/-- A field on the whole space extending the normal to the boundary of the domain.
Each component is the corresponding partial of `ρ` divided by `√(|∇ρ|² + ρ²)`. -/
@[expose] public noncomputable def field (i : Fin d) (x : E d) : ℝ :=
  (√(‖gradient D.ρ x‖ ^ 2 + D.ρ x ^ 2))⁻¹ * gradient D.ρ x i

private theorem grad_ne {x : E d} (hx : D.ρ x = 0) : gradient D.ρ x ≠ 0 := by
  intro h
  apply D.fderiv_ne_zero x hx
  ext y
  rw [← inner_gradient_left, h, inner_zero_left]
  rfl

/-- Every component of the extended normal field is continuously differentiable. -/
public theorem field_contDiff (i : Fin d) : ContDiff ℝ 1 (D.field i) := by
  have hg : ContDiff ℝ 1 (gradient D.ρ) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.contDiff.comp (D.contDiff_ρ.fderiv_right le_rfl)
  have hp (x) : 0 < ‖gradient D.ρ x‖ ^ 2 + D.ρ x ^ 2 := by
    by_cases hx : D.ρ x = 0
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (D.grad_ne hx)))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx)
  have hd : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)
  have hs := ((hg.norm_sq ℝ).add (hd.pow 2)).sqrt
    (fun x => (hp x).ne')
  exact (hs.inv (fun x => (Real.sqrt_pos.mpr (hp x)).ne')).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg)

private theorem field_normal : ∀ᵐ x ∂D.surface,
    (∀ i, D.field i x = D.normal x i) ∧ ∑ i, D.field i x ^ 2 = 1 := by
  have ha : ∀ᵐ x ∂D.surface, x ∈ frontier D.carrier :=
    Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _
  filter_upwards [ha] with x hx
  have hz := D.boundary_zero x hx
  have hn : ‖D.normal x‖ = 1 := by
    rw [normal, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (D.grad_ne hz))]
  have he (i) : D.field i x = D.normal x i := by
    simp [field, normal, hz, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨he, ?_⟩
  have hsq : ‖D.normal x‖ ^ 2 = 1 := by rw [hn, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa only [he, Real.norm_eq_abs, sq_abs] using hsq

private theorem coordinate_flux {u w : E d → ℝ} {g : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict D.carrier))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict D.carrier))
    (ht : ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
      (∫ x in D.carrier, (u x * ∑ i, partialDeriv i (Φ i) x + ∑ i, g i x * Φ i x)) =
        ∫ x, w x * ∑ i, Φ i x * D.normal x i ∂D.surface)
    (i : Fin d) (φ : E d → ℝ) (hφ : IsTestFunctionOn univ φ) :
    (∫ x in D.carrier, u x * partialDeriv i φ x) + (∫ x in D.carrier, g i x * φ x) =
      ∫ x, w x * D.field i x * φ x ∂D.surface := by
  let Φ (j : Fin d) : E d → ℝ := if i = j then φ else 0
  have hΦ (j) : IsTestFunctionOn univ (Φ j) := by
    unfold Φ
    split
    · exact hφ
    · exact ⟨contDiff_const, HasCompactSupport.zero, subset_univ _⟩
  have hd (x) : ∑ j, partialDeriv j (Φ j) x = partialDeriv i φ x := by
    rw [Finset.sum_eq_single i]
    · simp [Φ]
    · intro j _ hj
      simp [Φ, Ne.symm hj, partialDeriv]
    · simp
  have hg' (x) : ∑ j, g j x * Φ j x = g i x * φ x := by
    rw [Finset.sum_eq_single i]
    · simp [Φ]
    · intro j _ hj; simp [Φ, Ne.symm hj]
    · simp
  have h := ht Φ hΦ
  have hi : MemLp (partialDeriv i φ) 2 (volume.restrict D.carrier) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ _)
  simp only [hd, hg'] at h
  rw [integral_add (f := fun x => u x * partialDeriv i φ x) (g := fun x => g i x * φ x)
    (hu.integrable_mul hi) ((hg i).integrable_mul
      (hφ.1.continuous.memLp_of_hasCompactSupport (p := 2) hφ.2.1))] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [D.field_normal] with x hx
  rw [Finset.sum_eq_single i]
  · simp [Φ, hx.1]
    ac_rfl
  · intro j _ hj; simp [Φ, Ne.symm hj]
  · simp

/-- If square-integrable volume densities `u, g` and a square-integrable boundary density
`w` satisfy the trace identity of the lactate equation against all compact smooth vector
fields, the boundary integral of `w` against any compact smooth test is a volume pairing
with the test and its spatial partials. -/
public theorem boundary_pair {u w : E d → ℝ} {g : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict D.carrier))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict D.carrier)) (hw : MemLp w 2 D.surface)
    (ht : ∀ Φ : Fin d → E d → ℝ, (∀ i, IsTestFunctionOn univ (Φ i)) →
      (∫ x in D.carrier, (u x * ∑ i, partialDeriv i (Φ i) x + ∑ i, g i x * Φ i x)) =
        ∫ x, w x * ∑ i, Φ i x * D.normal x i ∂D.surface)
    {η : E d → ℝ} (hη : IsTestFunctionOn univ η) :
    (∫ x, w x * η x ∂D.surface) = ∑ i, ((∫ x in D.carrier, u x *
      (D.field i x * partialDeriv i η x + η x * partialDeriv i (D.field i) x)) +
      ∫ x in D.carrier, g i x * (D.field i x * η x)) := by
  let : IsFiniteMeasure D.surface := D.finite_surface
  let : IsFiniteMeasure (volume.restrict D.carrier) :=
    isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  refine boundary_eq_volume (W := fun i x => w x * D.field i x)
    (hu.integrable (by norm_num)) (fun i => (hg i).integrable (by norm_num)) ?_
    D.field_contDiff ?_ (D.coordinate_flux hu hg ht) hη
  · intro i
    apply (hw.integrable (by norm_num)).mul_bdd (D.field_contDiff i).continuous.aestronglyMeasurable
      (c := 1)
    filter_upwards [D.field_normal] with x hx
    have hle := Finset.single_le_sum (f := fun j => D.field j x ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [hx.2, sq_abs (D.field i x)]
  · filter_upwards [D.field_normal] with x hx
    simp only [mul_assoc, ← sq, ← Finset.mul_sum, hx.2, mul_one]

end Domains.Biology.CancerGenomics.LactateDamageControl.C2Domain
