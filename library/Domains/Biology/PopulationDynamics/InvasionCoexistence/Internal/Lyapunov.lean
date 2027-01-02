/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A common tail bound

For dissipative coefficients use a small power of the weighted mass. In the absence of
noise, strict inward drift need not give any uniform decay rate for a power. Instead
choose the logarithmic derivative of the weight to compensate for slow inward motion.
-/

noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal Manifold

variable {n m : ℕ} {d : EcologicalCoefficients n m} {c : Fin n → ℝ}

private def biomass (c x : Fin n → ℝ) := 1 + ∑ i, c i * x i

private def flow (d : EcologicalCoefficients n m) (c : Fin n → ℝ) (z : State n m) :=
  ∑ i, c i * (z.1 i : ℝ) * d.f i z

private theorem biomass_smooth (c : Fin n → ℝ) : ContDiff ℝ 2 (biomass c) := by
  unfold biomass
  fun_prop

private theorem mass_one (hc : ∀ i, 0 < c i) (x : Fin n → ℝ≥0) : 1 ≤ biomass c (coords x) :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (x i).coe_nonneg)

private theorem mass_term (hc : ∀ i, 0 < c i) (x : Fin n → ℝ≥0) (i : Fin n) :
    c i * (x i : ℝ) ≤ biomass c (coords x) :=
  (Finset.single_le_sum (f := fun j => c j * (x j : ℝ))
    (fun j _ => mul_nonneg (hc j).le (x j).coe_nonneg) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem mass_lower (hn : 0 < n) (hc : ∀ i, 0 < c i) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : Fin n → ℝ≥0, b * ‖coords x‖ ≤ biomass c (coords x) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  refine ⟨c j, hc j, fun x => ?_⟩
  rw [mul_comm, ← le_div_iff₀ (hc j)]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (zero_le_one.trans (mass_one hc x))
    (hc j).le)).mpr fun i => ?_
  rw [le_div_iff₀ (hc j), Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ coords x i from (x i).coe_nonneg), mul_comm]
  exact (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) (x i).coe_nonneg).trans
    (mass_term hc x i)

private theorem partial_mass (c x : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (biomass c) x (Pi.single i 1) = c i := by
  have h (j : Fin n) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ
      (fun y : Fin n → ℝ => c j * y j) x := by fun_prop
  unfold biomass
  rw [fderiv_const_add, fderiv_fun_sum h, sum_apply]
  have e (j : Fin n) : fderiv ℝ (fun y : Fin n → ℝ => c j * y j) x (Pi.single i 1) =
      c j * (Pi.single i 1 : Fin n → ℝ) j := by
    rw [((hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul (c j)).fderiv]
    rfl
  simp [e, Pi.single_apply]

private theorem generator_mass (hd : Regular d) (c : Fin n → ℝ) (z : State n m) :
    d.generator (fun _ => biomass c) z = flow d c z := by
  simp only [generator_eq, partial_mass, fderiv_const_apply, zero_apply, mul_zero,
    Finset.sum_const_zero, zero_div, add_zero, ← Finset.sum_mul, hd.rows, zero_mul, flow]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_flow (hd : Regular d) (c : Fin n → ℝ) : Continuous (flow d c) := by
  have hf := hd.continuous_drift
  unfold flow
  fun_prop

private theorem extend_drift {V : (Fin n → ℝ) → ℝ} {γ R : ℝ}
    (hc : Continuous (fun z : State n m => d.generator (fun _ => V) z +
      γ * V (coords z.1) * control d z))
    (ht : ∀ z : State n m, R ≤ ‖coords z.1‖ →
      d.generator (fun _ => V) z ≤ -(γ * V (coords z.1) * control d z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, d.generator (fun _ => V) z ≤ C - γ * V (coords z.1) * control d z := by
  obtain ⟨B, hB⟩ := (isCompact_box R).bddAbove_image hc.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), fun z => ?_⟩
  rw [le_sub_iff_add_le]
  rcases le_total ‖coords z.1‖ R with hz | hz
  · exact le_max_of_le_right (hB (mem_image_of_mem _ hz))
  · exact le_max_of_le_left (by linarith [ht z hz])

/- The logarithmic derivative of the weight at a given mass must dominate the ratio of the control
to the inward speed at every tail state of that mass. On any bounded mass range the tail is
compact. -/
private theorem trapping_slope (hn : 0 < n) (hd : Regular d) (hc : ∀ i, 0 < c i) {R : ℝ}
    (ht : ∀ z : State n m, R ≤ ‖coords z.1‖ → flow d c z < 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧ (∀ u, 1 ≤ H u) ∧ ∀ z : State n m, R ≤ ‖coords z.1‖ →
      H (biomass c (coords z.1)) * flow d c z ≤ -control d z := by
  obtain ⟨b, hb, hmass⟩ := mass_lower hn hc
  let ratio := fun z => control d z / -flow d c z
  let s := fun u : ℝ => {a : ℝ | 1 ≤ a ∧ ∀ z : State n m, R ≤ ‖coords z.1‖ →
    biomass c (coords z.1) = u → ratio z ≤ a}
  have hs (u) : Convex ℝ (s u) := by
    refine Set.OrdConnected.convex (ordConnected_def.mpr ?_)
    intro x hx y _ a ha
    exact ⟨hx.1.trans ha.1, fun z hz he => (hx.2 z hz he).trans ha.1⟩
  have hloc (u : ℝ) : ∃ a, ∀ᶠ v in 𝓝 u, a ∈ s v := by
    let S := {z : State n m | ‖coords z.1‖ ≤ (u + 1) / b} ∩ {z | R ≤ ‖coords z.1‖}
    have hS : IsCompact S := (isCompact_box _).inter_right
      (isClosed_le continuous_const (continuous_coords.comp continuous_fst).norm)
    have hratio : ContinuousOn ratio S := (continuous_control hd).continuousOn.div
      (continuous_flow hd c).neg.continuousOn fun z hz => (neg_pos.mpr (ht z hz.2)).ne'
    obtain ⟨B, hB⟩ := hS.bddAbove_image hratio
    refine ⟨max 1 B, ?_⟩
    filter_upwards [gt_mem_nhds (show u < u + 1 by linarith)] with v hv
    refine ⟨le_max_left _ _, fun z hz he => le_max_of_le_right (hB (mem_image_of_mem _ ⟨?_, hz⟩))⟩
    change ‖coords z.1‖ ≤ (u + 1) / b
    rw [le_div_iff₀ hb, mul_comm]
    exact (hmass z.1).trans (he.le.trans hv.le)
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ) (n := 1) hs hloc
  refine ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun u => (hg u).1, fun z hz => ?_⟩
  have he := (div_le_iff₀ (neg_pos.mpr (ht z hz))).mp ((hg _).2 z hz rfl)
  linarith

private theorem trapping_weight (hn : 0 < n) (hd : Regular d) (h : d.TrappingPDMP) :
    ∃ U, IsLyapunov d U := by
  obtain ⟨hg, c, hc, R, ht⟩ := h
  obtain ⟨H, hH, h1, htail⟩ := trapping_slope hn hd hc (R := R) ht
  let F := fun v => ∫ u in (0 : ℝ)..v, H u
  have hF (v) : HasDerivAt F (H v) v :=
    intervalIntegral.integral_hasDerivAt_right (hH.continuous.intervalIntegrable _ _)
      hH.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hH.continuous.continuousAt
  have hFs : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v => (hF v).differentiableAt, by simp, ?_⟩
    rwa [show deriv F = H from funext fun v => (hF v).deriv]
  let w := fun v => Real.exp (F v)
  let V := fun x => w (biomass c x)
  have hw : ContDiff ℝ 2 w := hFs.exp
  have hdw (v) : deriv w v = w v * H v := (hF v).exp.deriv
  have hV (x) : biomass c (coords x) ≤ V (coords x) := by
    let u := biomass c (coords x)
    have hu : 0 ≤ u := zero_le_one.trans (mass_one hc x)
    have e : u ≤ F u := by
      simpa [F] using intervalIntegral.integral_mono_on (μ := volume) hu
        (intervalIntegrable_const (c := (1 : ℝ))) (hH.continuous.intervalIntegrable _ _)
        (fun r _ => h1 r)
    exact e.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hzero (W : (Fin n → ℝ) → ℝ) (z : State n m) : carre d W z = 0 := by simp [carre, hg]
  have hgen (z : State n m) : d.generator (fun _ => V) z =
      V (coords z.1) * H (biomass c (coords z.1)) * flow d c z := by
    unfold V
    rw [generator_comp hd (biomass_smooth c).contDiffAt hw.contDiffAt, generator_mass hd,
      hzero, hdw, mul_zero, add_zero]
  have hcont : Continuous (fun z : State n m => d.generator (fun _ => V) z +
      1 * V (coords z.1) * control d z) := by
    simp only [hgen, one_mul]
    have hm : Continuous (fun z : State n m => biomass c (coords z.1)) :=
      (biomass_smooth c).continuous.comp (continuous_coords.comp continuous_fst)
    have hv := hw.continuous.comp hm
    exact ((hv.mul (hH.continuous.comp hm)).mul (continuous_flow hd c)).add
      (hv.mul (continuous_control hd))
  obtain ⟨C, hC, hL⟩ := extend_drift (R := R) hcont (by
    intro z hz
    rw [hgen, mul_assoc, one_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (htail z hz) (exp_pos _).le)
  obtain ⟨b, hb, hl⟩ := mass_lower hn hc
  refine ⟨V, fun x => (hw.comp (biomass_smooth c)).contDiffAt,
    fun x => (mass_one hc x).trans (hV x), ⟨1, b, one_pos, hb, ?_⟩,
    ⟨C, 1, hC, one_pos, hL⟩, ⟨0, le_rfl, fun z => by simp [hzero]⟩⟩
  intro x
  rw [Real.rpow_one]
  exact (hl x).trans (hV x)

/- The mass variance, in units of the square of the mass. -/
private def intensity (d : EcologicalCoefficients n m) (c : Fin n → ℝ) (z : State n m) :=
  carre d (biomass c) z / biomass c (coords z.1) ^ 2

private theorem intensity_cont (hd : Regular d) (hc : ∀ i, 0 < c i) :
    Continuous (intensity d c) := by
  refine Continuous.div ?_
    (((biomass_smooth c).continuous.comp (continuous_coords.comp continuous_fst)).pow 2)
    (fun z => pow_ne_zero _ (one_pos.trans_le (mass_one hc z.1)).ne')
  refine continuous_prod_of_discrete_right.mpr fun k => ?_
  have hg (i) := (hd.noise i k).continuous
  simp only [carre, partial_mass]
  fun_prop

private theorem intensity_bound (d : EcologicalCoefficients n m) (hc : ∀ i, 0 < c i) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, intensity d c z ≤ B * control d z := by
  let σ := d.Γ.transpose * d.Γ
  refine ⟨1 + ∑ i, ∑ j, |σ i j|, by positivity, fun z => ?_⟩
  let M := biomass c (coords z.1)
  have hM : 0 < M := one_pos.trans_le (mass_one hc z.1)
  have h₀ : 0 ≤ control d z := by unfold control; positivity
  have hg (i) : d.g i z ^ 2 ≤ control d z :=
    (le_add_of_nonneg_left (abs_nonneg (d.f i z))).trans (term_le_control d z i)
  have eg (i j) : |d.g i z| * |d.g j z| ≤ control d z := by
    have e := sq_nonneg (|d.g i z| - |d.g j z|)
    rw [sub_sq, sq_abs, sq_abs] at e
    linarith [hg i, hg j]
  unfold intensity
  rw [div_le_iff₀ (pow_pos hM 2)]
  refine le_trans (b := (∑ i, ∑ j, |σ i j|) * control d z * M ^ 2) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) h₀) (sq_nonneg _))
  simp only [carre, partial_mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  simp only [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), abs_of_pos (hc _)]
  calc
    _ = |σ i j| * (|d.g i z| * |d.g j z|) *
        (c i * (z.1 i : ℝ) * (c j * (z.1 j : ℝ))) := by unfold σ; ring
    _ ≤ |σ i j| * control d z * (M * M) := by
      have := hc i
      have := hc j
      exact mul_le_mul (mul_le_mul_of_nonneg_left (eg i j) (abs_nonneg _))
        (mul_le_mul (mass_term hc z.1 i) (mass_term hc z.1 j) (by positivity) hM.le)
        (by positivity) (by positivity)
    _ = _ := by rw [sq]

private theorem power_formula (hd : Regular d) (hc : ∀ i, 0 < c i) (a : ℝ) (z : State n m) :
    let V := fun x => biomass c x ^ a
    let u := biomass c (coords z.1)
    d.generator (fun _ => V) z = a * V (coords z.1) *
      (flow d c z / u - intensity d c z / 2 + a / 2 * intensity d c z) ∧
    carre d V z = (a * V (coords z.1)) ^ 2 * intensity d c z := by
  intro V u
  have hu : 0 < u := one_pos.trans_le (mass_one hc z.1)
  let p := fun r : ℝ => r ^ a
  have hp : ContDiffAt ℝ 2 p u := Real.contDiffAt_rpow_const (n := 2) (Or.inl hu.ne')
  have hp' : deriv (deriv p) u = a * ((a - 1) * u ^ (a - 1 - 1)) := by
    rw [show deriv p = fun v : ℝ => a * v ^ (a - 1) from funext fun v => Real.deriv_rpow_const v a]
    exact ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hu.ne')).const_mul a).deriv
  constructor
  · have he := generator_comp hd (z := z) (biomass_smooth c).contDiffAt hp
    rw [generator_mass hd, hp', show deriv p u = _ from Real.deriv_rpow_const u a,
      Real.rpow_sub_one hu.ne' (a - 1), Real.rpow_sub_one hu.ne' a] at he
    refine he.trans ?_
    change _ = a * u ^ a * (flow d c z / u - (carre d (biomass c) z / u ^ 2) / 2 +
      a / 2 * (carre d (biomass c) z / u ^ 2))
    ring
  · have hder (i : Fin n) : fderiv ℝ V (coords z.1) (Pi.single i 1) =
        a * (u ^ a / u) * c i := by
      have h := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hu.ne')).comp_hasFDerivAt
        (coords z.1) ((biomass_smooth c).differentiable two_ne_zero _).hasFDerivAt
      change fderiv ℝ (p ∘ biomass c) _ _ = _
      rw [h.fderiv, smul_apply, smul_eq_mul, partial_mass, Real.rpow_sub_one hu.ne']
    change carre d V z = (a * u ^ a) ^ 2 * (carre d (biomass c) z / u ^ 2)
    simp only [carre, hder, partial_mass, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem dissipative_weight (hn : 0 < n) (hd : Regular d) (h : d.Dissipative) :
    ∃ U, IsLyapunov d U := by
  obtain ⟨c, hc, γ, η, R, hγ, hη, ht⟩ := h
  obtain ⟨B, hB, hnoise⟩ := intensity_bound d hc
  let a := γ / B
  have ha : 0 < a := div_pos hγ hB
  have haB : a * B = γ := div_mul_cancel₀ _ hB.ne'
  let V := fun x => biomass c x ^ a
  have hm (x) := one_pos.trans_le (mass_one hc x)
  have h1 (x) : 1 ≤ V (coords x) := Real.one_le_rpow (mass_one hc x) ha.le
  have hgen (z : State n m) := (power_formula hd hc a z).1
  have ht' (z : State n m) (hz : R ≤ ‖coords z.1‖) :
      flow d c z / biomass c (coords z.1) - intensity d c z / 2 + γ * control d z ≤ -η := by
    have he : carre d (biomass c) z = ∑ i, ∑ j, (d.Γ.transpose * d.Γ) i j * c i * c j *
        (z.1 i : ℝ) * (z.1 j : ℝ) * d.g i z * d.g j z := by
      simp only [carre, partial_mass]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [intensity, he, div_div, mul_comm (biomass c (coords z.1) ^ 2)]
    exact ht z hz
  have hcont : Continuous (fun z : State n m => d.generator (fun _ => V) z +
      (a * γ / 2) * V (coords z.1) * control d z) := by
    have hM : Continuous (fun z : State n m => biomass c (coords z.1)) :=
      (biomass_smooth c).continuous.comp (continuous_coords.comp continuous_fst)
    have hv := hM.rpow_const (p := a) fun z => Or.inl (hm z.1).ne'
    have hr := intensity_cont hd hc
    simp only [V, hgen]
    exact ((continuous_const.mul hv).mul ((((continuous_flow hd c).div hM
      (fun z => (hm z.1).ne')).sub (hr.div_const 2)).add (continuous_const.mul hr))).add
        ((continuous_const.mul hv).mul (continuous_control hd))
  obtain ⟨C, hC, hL⟩ := extend_drift (R := R) hcont (by
    intro z hz
    rw [show d.generator (fun _ => V) z = _ from hgen z]
    have hstep : a * intensity d c z ≤ γ * control d z := by
      rw [← haB, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hnoise z) ha.le
    have hle : flow d c z / biomass c (coords z.1) - intensity d c z / 2 +
        a / 2 * intensity d c z ≤ -(γ * control d z / 2) := by linarith [ht' z hz]
    refine (mul_le_mul_of_nonneg_left hle (mul_nonneg ha.le
      (zero_le_one.trans (h1 z.1)))).trans_eq ?_
    unfold V
    ring)
  obtain ⟨b, hb, hl⟩ := mass_lower hn hc
  refine ⟨V, fun x => ?_, h1, ⟨a, b ^ a, ha, Real.rpow_pos_of_pos hb _, ?_⟩,
    ⟨C, a * γ / 2, hC, by positivity, hL⟩, ⟨a ^ 2 * B, by positivity, fun z => ?_⟩⟩
  · exact (Real.contDiffAt_rpow_const (n := 2) (p := a) (Or.inl (hm x).ne')).comp _
      (biomass_smooth c).contDiffAt
  · intro x
    rw [← Real.mul_rpow hb.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (hl x) ha.le
  · refine (power_formula hd hc a z).2.trans_le ?_
    refine (mul_le_mul_of_nonneg_left (hnoise z) (sq_nonneg _)).trans_eq ?_
    unfold V
    ring

/- Under either tail condition some function satisfies the Lyapunov bounds. -/
public theorem exists_lyapunov (hn : 0 < n) (hd : Regular d) (h : d.TrappingPDMP ∨ d.Dissipative) :
    ∃ U, IsLyapunov d U := by
  exact h.elim (trapping_weight hn hd) (dissipative_weight hn hd)

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
