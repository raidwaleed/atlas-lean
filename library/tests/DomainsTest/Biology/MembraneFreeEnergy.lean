/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.MembraneFreeEnergy
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Tests for the free-energy identity of a membrane

A resting spherical membrane of radius `1` in a ball of radius `2`, with one solute of entropy
density `c² / 2` and constant concentrations `c₀` inside and `c₁` outside. The passive flux
`c₀ - c₁` is balanced by a pump, and the elastic force balances a unit pressure jump. This model
satisfies all three hypotheses of the theorem, for every pair of nonnegative concentrations. Its
passive dissipation is `(c₀ - c₁)²` times the area of the membrane and its pump power is the
opposite, so for `c₀ ≠ c₁` both densities are nonzero; for `c₀ = c₁` the pumps are off and the
decay clause applies.
-/

namespace DomainsTest.Biology.MembraneFreeEnergy

open MeasureTheory Set Metric
open WantedExt.Biology.MembraneFreeEnergyWanted

/-- A resting unit sphere in the ball of radius two. -/
private noncomputable def cell : Geometry where
  outerLevel x := ‖x‖ ^ 2 - 4
  membraneLevel _ x := ‖x‖ ^ 2 - 1
  position _ := Homeomorph.refl Space
  referenceTime := 0

/-- One solute with constant concentrations `c 0` inside and `c 1` outside. -/
private noncomputable def fluid (c : Fin 2 → ℝ) : Model cell 1 where
  entropy v := v 0 ^ 2 / 2
  concentrationDomain := univ
  concentration s _ _ _ := c s
  velocity _ _ _ := 0
  pressure s _ _ := if s = 0 then 1 else 0
  diffusion _ _ := 1
  viscosity := 1
  thermalEnergy := 1
  passiveSoluteFlux _ _ _ := c 0 - c 1
  activeSoluteFlux _ _ _ := -(c 0 - c 1)
  waterFlux _ _ := 0
  elasticForce _ x := -x
  elasticEnergy _ := 7

/-! ### The sphere -/

private theorem domain_eq : cell.domain = ball 0 2 := by
  ext x
  simp only [Geometry.domain, cell, mem_ofPred_eq, mem_ball_zero_iff]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

private theorem inner_eq (t : ℝ) : cell.region 0 t = ball 0 1 := by
  rw [Geometry.region, domain_eq]
  ext x
  simp only [mem_inter_iff, mem_ball_zero_iff, cell, mem_ofPred_eq, ↓reduceIte]
  constructor
  · rintro ⟨-, h⟩
    nlinarith [norm_nonneg x]
  · intro h
    exact ⟨by linarith, by nlinarith [norm_nonneg x]⟩

private theorem outer_eq (t : ℝ) : cell.region 1 t = ball 0 2 ∩ (closedBall 0 1)ᶜ := by
  rw [Geometry.region, domain_eq]
  ext x
  simp only [mem_inter_iff, mem_ball_zero_iff, cell, mem_ofPred_eq, mem_compl_iff,
    mem_closedBall_zero_iff, not_le, one_ne_zero, ↓reduceIte]
  constructor
  · rintro ⟨h1, h⟩
    exact ⟨h1, by nlinarith [norm_nonneg x]⟩
  · rintro ⟨h1, h⟩
    exact ⟨h1, by nlinarith [norm_nonneg x]⟩

private theorem membrane_eq (t : ℝ) : cell.membrane t = sphere 0 1 := by
  ext x
  simp only [Geometry.membrane, cell, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    rw [h]
    norm_num

private theorem gradient_sq (r : ℝ) (x : Space) :
    gradient (fun y : Space => ‖y‖ ^ 2 - r) x = (2 : ℝ) • x := by
  have h : HasFDerivAt (fun y : Space => ‖y‖ ^ 2 - r) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const r
  rw [gradient, h.fderiv, LinearIsometryEquiv.symm_apply_eq]
  ext v
  simp

private theorem normal_eq {t : ℝ} {x : Space} (hx : x ∈ cell.membrane t) :
    cell.normal t x = x := by
  rw [membrane_eq, mem_sphere_zero_iff_norm] at hx
  have h : gradient (cell.membraneLevel t) x = (2 : ℝ) • x := gradient_sq 1 x
  rw [Geometry.normal, h, norm_smul, hx, smul_smul]
  norm_num

private theorem velocity_zero (t : ℝ) (x : Space) : cell.membraneVelocity t x = 0 := by
  simp [Geometry.membraneVelocity, cell]

/-- Spherical coordinates. -/
private noncomputable def polar (v : EuclideanSpace ℝ (Fin 2)) : Space :=
  !₂[Real.sin (v 0) * Real.cos (v 1), Real.sin (v 0) * Real.sin (v 1), Real.cos (v 0)]

private theorem polar_smooth : ContDiff ℝ 1 polar := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [polar] <;> fun_prop

private theorem sphere_subset : sphere (0 : Space) 1 ⊆ polar '' closedBall 0 10 := by
  intro x hx
  rw [mem_sphere_zero_iff_norm] at hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx, Fin.sum_univ_three] at h
    simpa using h.symm
  have h2 : -1 ≤ x 2 ∧ x 2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = √(1 - x 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith
  refine ⟨!₂[Real.arccos (x 2), z.arg], ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h3 := Real.arccos_nonneg (x 2)
    have h4 := Real.arccos_le_pi (x 2)
    have h5 := z.arg_mem_Ioc
    have h6 := Real.pi_le_four
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [h5.1, h5.2]
  · have hc : √(1 - x 2 ^ 2) * Real.cos z.arg = x 0 := by
      rw [← hz, Complex.norm_mul_cos_arg]
    have hs : √(1 - x 2 ^ 2) * Real.sin z.arg = x 1 := by
      rw [← hz, Complex.norm_mul_sin_arg]
    ext i
    fin_cases i
    · simpa [polar, Real.sin_arccos] using hc
    · simpa [polar, Real.sin_arccos] using hs
    · simpa [polar] using Real.cos_arccos h2.1 h2.2

private theorem area_finite (t : ℝ) : cell.surfaceMeasure t univ < ⊤ := by
  rw [Geometry.surfaceMeasure, Measure.restrict_apply_univ, membrane_eq]
  obtain ⟨K, hK⟩ := (polar_smooth.locallyLipschitz.locallyLipschitzOn
    (s := closedBall 0 10)).exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 10)
  have h1 := hK.hausdorffMeasure_image_le (d := ((2 : ℕ) : ℝ)) (by positivity)
  have h2 : (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2)))
      (closedBall 0 10) < ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact (isCompact_closedBall 0 10).measure_lt_top
  refine (measure_mono sphere_subset).trans_lt ?_
  have h3 : (Measure.euclideanHausdorffMeasure 2 : Measure Space) (polar '' closedBall 0 10) ≤
      (K : ENNReal) ^ ((2 : ℕ) : ℝ) * (Measure.euclideanHausdorffMeasure 2 :
        Measure (EuclideanSpace ℝ (Fin 2))) (closedBall 0 10) := by
    simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
    calc _ ≤ _ := mul_le_mul_right h1 _
      _ = _ := by ring
  exact h3.trans_lt (ENNReal.mul_lt_top (by simp) h2)

private theorem outer_frontier (t : ℝ) :
    frontier (cell.region 1 t) = sphere 0 1 ∪ sphere 0 2 := by
  rw [outer_eq]
  have ho : IsOpen (ball (0 : Space) 2 ∩ (closedBall 0 1)ᶜ) :=
    isOpen_ball.inter isClosed_closedBall.isOpen_compl
  apply Subset.antisymm
  · intro x hx
    rcases frontier_inter_subset _ _ hx with h | h
    · right
      have h1 := h.1
      rwa [frontier_ball (0 : Space) (by norm_num)] at h1
    · left
      have h1 := h.2
      rwa [frontier_compl, frontier_closedBall (0 : Space) (by norm_num)] at h1
  · rintro x (hx | hx)
    · rw [ho.frontier_eq]
      rw [mem_sphere_zero_iff_norm] at hx
      refine ⟨isOpen_ball.inter_closure ⟨by simp [hx], ?_⟩, fun h => h.2 (by simp [hx])⟩
      refine frontier_subset_closure ?_
      rw [frontier_compl, frontier_closedBall (0 : Space) (by norm_num)]
      simpa using hx
    · rw [ho.frontier_eq]
      rw [mem_sphere_zero_iff_norm] at hx
      refine ⟨?_, fun h => absurd h.1 (by simp [hx])⟩
      rw [inter_comm]
      refine isClosed_closedBall.isOpen_compl.inter_closure ⟨by simp [hx], ?_⟩
      rw [closure_ball (0 : Space) (by norm_num)]
      simp [hx]

private theorem cell_smooth : SmoothGeometry cell 0 1 where
  referenceTime_mem := ⟨le_rfl, zero_le_one⟩
  domain_nonempty := ⟨0, by simp [domain_eq]⟩
  bounded := by
    rw [domain_eq, closure_ball (0 : Space) (by norm_num)]
    exact isCompact_closedBall 0 2
  outer_smooth := (contDiff_norm_sq ℝ).sub contDiff_const
  outer_regular x hx := by
    rw [domain_eq, frontier_ball (0 : Space) (by norm_num), mem_sphere_zero_iff_norm] at hx
    have h : gradient cell.outerLevel x = (2 : ℝ) • x := gradient_sq 4 x
    rw [h]
    refine smul_ne_zero two_ne_zero fun h0 => ?_
    simp [h0] at hx
  level_smooth _ _ _ := (contDiffAt_snd.norm_sq ℝ).sub contDiffAt_const
  position_smooth _ _ _ := contDiffAt_snd
  inverse_smooth _ _ _ := contDiffAt_snd
  reference_position := rfl
  transport_regions _ _ _ := image_id _
  transport_membrane _ _ := image_id _
  membrane_compact t _ := by
    rw [membrane_eq]
    exact isCompact_sphere 0 1
  membrane_nonempty t _ := by
    rw [membrane_eq]
    exact ⟨EuclideanSpace.single 0 1, by simp⟩
  membrane_regular t _ x hx := by
    rw [membrane_eq, mem_sphere_zero_iff_norm] at hx
    have h : gradient (cell.membraneLevel t) x = (2 : ℝ) • x := gradient_sq 1 x
    rw [h]
    refine smul_ne_zero two_ne_zero fun h0 => ?_
    simp [h0] at hx
  interior_containment t _ := by
    rw [inner_eq, domain_eq, closure_ball (0 : Space) one_ne_zero]
    exact closedBall_subset_ball (by norm_num)
  interior_boundary t _ := by
    rw [inner_eq, membrane_eq, frontier_ball (0 : Space) one_ne_zero]
  exterior_boundary t _ := by
    rw [outer_frontier, membrane_eq, domain_eq, frontier_ball (0 : Space) (by norm_num)]
  surface_finite t _ := area_finite t

/-! ### The fields -/

private theorem potential (c : Fin 2 → ℝ) (s : Fin 2) (t : ℝ) (x : Space) (k : Fin 1) :
    (fluid c).chemicalPotential s t x k = c s := by
  have h : HasFDerivAt (fun v : Fin 1 → ℝ => v 0 ^ 2 / 2)
      (c s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) fun _ => c s := by
    have h1 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      (x := fun _ => c s)).pow 2).mul_const (1 / 2 : ℝ)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · ext v
      simp
      ring
    · simp [div_eq_mul_inv]
  change fderiv ℝ (fun v : Fin 1 → ℝ => v 0 ^ 2 / 2) (fun _ => c s) (Pi.single k 1) = c s
  rw [h.fderiv, Subsingleton.elim k 0]
  simp

private theorem gradient_potential (c : Fin 2 → ℝ) (s : Fin 2) (t : ℝ) (x : Space) (k : Fin 1) :
    gradient (fun y => (fluid c).chemicalPotential s t y k) x = 0 := by
  simp [potential, gradient]

private theorem flux_zero (c : Fin 2 → ℝ) (s : Fin 2) (t : ℝ) (x : Space) (k : Fin 1) :
    (fluid c).soluteFlux s t x k = 0 := by
  rw [Model.soluteFlux, gradient_potential, smul_zero, sub_zero]
  exact smul_zero _

private theorem bulk_zero (c : Fin 2 → ℝ) (s : Fin 2) (t : ℝ) (x : Space) :
    (fluid c).bulkDissipationDensity s t x = 0 := by
  simp only [Model.bulkDissipationDensity, gradient_potential]
  simp [velocityGradientSq, fluid]

private theorem passive_density (c : Fin 2 → ℝ) (t : ℝ) (x : Space) :
    (fluid c).passiveDissipationDensity t x = (c 0 - c 1) ^ 2 := by
  simp only [Model.passiveDissipationDensity, potential, jump, Fin.sum_univ_one]
  simp only [fluid]
  ring

private theorem active_density (c : Fin 2 → ℝ) (t : ℝ) (x : Space) :
    (fluid c).activePowerDensity t x = -(c 0 - c 1) ^ 2 := by
  simp only [Model.activePowerDensity, potential, jump, Fin.sum_univ_one]
  simp only [fluid]
  ring

private theorem fluid_smooth {c : Fin 2 → ℝ} (hc : ∀ s, 0 ≤ c s) :
    SmoothFields (fluid c) 0 1 where
  concentrationDomain_open := isOpen_univ
  entropy_smooth := by
    have h : ContDiff ℝ ⊤ fun v : Fin 1 → ℝ => v 0 := contDiff_pi.1 contDiff_id 0
    exact ((h.pow 2).div_const 2).contDiffOn
  thermalEnergy_pos := one_pos
  viscosity_pos := one_pos
  diffusion_nonneg _ _ := zero_le_one
  concentration_admissible s _ _ _ _ := ⟨mem_univ _, fun _ => hc s⟩
  concentration_smooth _ _ _ _ _ := contDiffAt_const
  velocity_smooth _ _ _ _ _ := contDiffAt_const
  pressure_smooth _ _ _ _ _ := contDiffAt_const
  passiveFlux_smooth _ _ _ _ := contDiffAt_const
  activeFlux_smooth _ _ _ _ := contDiffAt_const
  waterFlux_smooth _ _ _ _ := contDiffAt_const
  elasticForce_smooth _ _ _ _ := contDiffAt_snd.neg
  entropy_integrable s t _ := by
    change IntegrableOn (fun _ => c s ^ 2 / 2) (cell.region s t)
    refine integrableOn_const (hs := ?_)
    refine ((measure_mono (inter_subset_left.trans domain_eq.subset)).trans_lt ?_).ne
    exact measure_ball_lt_top
  bulk_integrable s t _ := by
    have h : (fluid c).bulkDissipationDensity s t = fun _ => 0 := funext (bulk_zero c s t)
    rw [h]
    exact integrableOn_zero
  passive_integrable t _ := by
    have h : (fluid c).passiveDissipationDensity t = fun _ => (c 0 - c 1) ^ 2 :=
      funext (passive_density c t)
    have : IsFiniteMeasure (cell.surfaceMeasure t) := ⟨area_finite t⟩
    rw [h]
    exact integrable_const _
  active_integrable t _ := by
    have h : (fluid c).activePowerDensity t = fun _ => -(c 0 - c 1) ^ 2 :=
      funext (active_density c t)
    have : IsFiniteMeasure (cell.surfaceMeasure t) := ⟨area_finite t⟩
    rw [h]
    exact integrable_const _
  elasticPower_integrable t _ := by
    simp only [velocity_zero, inner_zero_right]
    exact integrable_zero _ _ _
  energy_continuous := by
    have h : (fluid c).totalFreeEnergy = fun _ => (fluid c).totalFreeEnergy 0 := rfl
    rw [h]
    exact continuousOn_const

private theorem fluid_equations (c : Fin 2 → ℝ) : MembraneEquations (fluid c) 0 1 where
  advection_diffusion t _ s x _ k := by
    simp only [gradient_potential, smul_zero]
    simp [fluid, spatialDivergence]
  stokes t _ s x _ := by
    have h : (fluid c).velocity s t = fun _ => 0 := rfl
    have h1 : (fluid c).pressure s t = fun _ => if s = 0 then 1 else 0 := rfl
    rw [h, h1, InnerProductSpace.laplacian_const]
    simp [gradient]
  incompressible t _ s x _ := by
    have h : (fluid c).velocity s t = fun _ => 0 := rfl
    simp [h, spatialDivergence]
  solute_conservation t _ x _ s k := by
    rw [flux_zero, velocity_zero]
    simp [fluid]
  solute_passive t _ x _ k := by
    simp only [potential, jump]
    exact mul_self_nonneg (c 0 - c 1)
  force_balance t _ x hx := by
    have h : ∀ s, (fluid c).velocity s t = fun _ => 0 := fun _ => rfl
    simp only [jump, Model.stress, h, normal_eq hx]
    simp [fluid]
  elastic_variation t _ := by
    simp only [velocity_zero, inner_zero_right, integral_zero, neg_zero]
    exact hasDerivAt_const t 7
  osmotic_slip t _ x _ s := by
    rw [velocity_zero]
    simp [fluid]
  water_passive t _ x _ := (mul_zero _).ge
  outer_solute_noFlux t _ x _ k := by rw [flux_zero, inner_zero_left]
  outer_noSlip _ _ _ _ := rfl

/-! ### The theorem on this model -/

/-- With concentrations `2` and `1` the passive dissipation is the area of the membrane, the pump
power is its opposite, and the identity balances them. -/
example (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (fluid ![2, 1]).passiveDissipation t = (cell.surfaceMeasure t).real univ ∧
      (fluid ![2, 1]).activePower t = -(cell.surfaceMeasure t).real univ ∧
      HasDerivAt (fluid ![2, 1]).totalFreeEnergy 0 t := by
  have h1 : (fluid ![2, 1]).passiveDissipation t = (cell.surfaceMeasure t).real univ := by
    simp only [Model.passiveDissipation, passive_density]
    norm_num
  have h2 : (fluid ![2, 1]).activePower t = -(cell.surfaceMeasure t).real univ := by
    simp only [Model.activePower, active_density]
    norm_num
  have h3 : (fluid ![2, 1]).bulkDissipation t = 0 := by simp [Model.bulkDissipation, bulk_zero]
  have hc : ∀ s, 0 ≤ (![2, 1] : Fin 2 → ℝ) s := fun s => by fin_cases s <;> simp
  refine ⟨h1, h2, ((membrane_free_energy_identity cell 1 (fluid ![2, 1]) 0 1 zero_lt_one cell_smooth
    (fluid_smooth hc) (fluid_equations _)).1 t ht).congr_deriv ?_⟩
  rw [h1, h2, h3]
  ring

/-- Both passive dissipations are nonnegative up to the end of the time interval. -/
example {c : Fin 2 → ℝ} (hc : ∀ s, 0 ≤ c s) :
    0 ≤ (fluid c).bulkDissipation 1 ∧ 0 ≤ (fluid c).passiveDissipation 0 := by
  have h := membrane_free_energy_identity cell 1 (fluid c) 0 1 zero_lt_one cell_smooth
    (fluid_smooth hc) (fluid_equations c)
  exact ⟨h.2.1 1 (by simp), h.2.2.1 0 (by simp)⟩

/-- With equal concentrations the pumps are off, so the energy is nonincreasing up to the end. -/
example : AntitoneOn (fluid fun _ => 3).totalFreeEnergy (Icc 0 1) :=
  (membrane_free_energy_identity cell 1 (fluid fun _ => 3) 0 1 zero_lt_one cell_smooth
    (fluid_smooth fun _ => by norm_num) (fluid_equations _)).2.2.2
    fun _ _ _ _ _ => by simp [fluid]

end DomainsTest.Biology.MembraneFreeEnergy
