/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Basic
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Truncation
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The generator and the semigroup

Facts on the generator that need no process, the integrated generator equation for the transition
semigroup of a realized process and for tests that are constant far out, continuity of the laws in
time, and the bound from a proper function whose generator is bounded above.
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ}

/- The coordinate inclusion of the densities. -/
theorem isClosedEmbedding_coords : IsClosedEmbedding (coords (n := n)) :=
  Isometry.isClosedEmbedding fun _ _ => rfl

theorem continuous_coords : Continuous (coords (n := n)) :=
  isClosedEmbedding_coords.continuous

/- A function that is `C²` at the points of the orthant is continuous in the densities. -/
theorem continuous_comp_coords {V : (Fin n → ℝ) → ℝ}
    (hs : ∀ x : Fin n → ℝ≥0, ContDiffAt ℝ 2 V (coords x)) :
    Continuous fun x : Fin n → ℝ≥0 => V (coords x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hs x).continuousAt.comp continuous_coords.continuousAt

/- The states whose densities lie in a compact set form a compact set. -/
theorem isCompact_states {S : Set (Fin n → ℝ)} (hS : IsCompact S) :
    IsCompact {z : State n m | coords z.1 ∈ S} := by
  have h : {z : State n m | coords z.1 ∈ S} = (coords ⁻¹' S) ×ˢ (univ : Set (Fin m)) := by
    ext z
    simp
  rw [h]
  exact (isClosedEmbedding_coords.isCompact_preimage hS).prod isCompact_univ

theorem isCompact_box (R : ℝ) : IsCompact {z : State n m | ‖coords z.1‖ ≤ R} := by
  simpa using isCompact_states (m := m) (isCompact_closedBall (0 : Fin n → ℝ) R)

/- The generator with the coordinates of the density named. -/
theorem generator_eq (d : EcologicalCoefficients n m) (φ : Fin m → (Fin n → ℝ) → ℝ)
    (z : State n m) : d.generator φ z =
      (∑ i, (z.1 i : ℝ) * d.f i z * fderiv ℝ (φ z.2) (coords z.1) (Pi.single i 1)) +
        (∑ i, ∑ j, (z.1 i : ℝ) * (z.1 j : ℝ) * d.g i z * d.g j z * (d.Γ.transpose * d.Γ) i j *
          fderiv ℝ (fun y => fderiv ℝ (φ z.2) y (Pi.single i 1)) (coords z.1) (Pi.single j 1)) / 2 +
        ∑ l, d.q z.1 z.2 l * φ l (coords z.1) := rfl

/- The generator sees only the germs of the test at the current density. -/
theorem generator_congr {φ ψ : Fin m → (Fin n → ℝ) → ℝ} {z : State n m}
    (h : ∀ k, φ k =ᶠ[𝓝 (coords z.1)] ψ k) : d.generator φ z = d.generator ψ z := by
  have h₁ (v : Fin n → ℝ) : fderiv ℝ (fun y => fderiv ℝ (φ z.2) y v) (coords z.1) =
      fderiv ℝ (fun y => fderiv ℝ (ψ z.2) y v) (coords z.1) := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(h z.2).fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  simp only [generator_eq, h₁, (h z.2).fderiv_eq (𝕜 := ℝ), (h _).eq_of_nhds]

/- Partial derivatives of a `C²` function are `C¹`. -/
private theorem partial_contDiffAt {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (v : Fin n → ℝ) : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const

/- The generator is continuous on every test that is `C²` near the orthant. -/
theorem generator_continuous_of_smooth (hd : Regular d) {φ : Fin m → (Fin n → ℝ) → ℝ}
    (hφ : ∀ k (x : Fin n → ℝ≥0), ContDiffAt ℝ 2 (φ k) (coords x)) :
    Continuous (d.generator φ) := by
  refine continuous_prod_of_discrete_right.mpr fun k => ?_
  have h := continuous_coords (n := n)
  have h₀ (l : Fin m) := continuous_comp_coords (hφ l)
  have h₁ (v : Fin n → ℝ) : Continuous fun x : Fin n → ℝ≥0 => fderiv ℝ (φ k) (coords x) v :=
    continuous_iff_continuousAt.mpr fun x =>
      (partial_contDiffAt (hφ k x) v).continuousAt.comp h.continuousAt
  have h₂ (v w : Fin n → ℝ) : Continuous fun x : Fin n → ℝ≥0 =>
      fderiv ℝ (fun y => fderiv ℝ (φ k) y v) (coords x) w :=
    continuous_iff_continuousAt.mpr fun x =>
      (((partial_contDiffAt (hφ k x) v).continuousAt_fderiv one_ne_zero).comp
        h.continuousAt).clm_apply continuousAt_const
  have f (i : Fin n) := (hd.drift i k).continuous
  have g (i : Fin n) := (hd.noise i k).continuous
  have q (l : Fin m) := hd.rate_continuous k l
  change Continuous fun x : Fin n → ℝ≥0 =>
    (∑ i, (x i : ℝ) * d.f i (x, k) * fderiv ℝ (φ k) (coords x) (Pi.single i 1)) +
      (∑ i, ∑ j, (x i : ℝ) * (x j : ℝ) * d.g i (x, k) * d.g j (x, k) *
        (d.Γ.transpose * d.Γ) i j *
          fderiv ℝ (fun y => fderiv ℝ (φ k) y (Pi.single i 1)) (coords x) (Pi.single j 1)) / 2 +
        ∑ l, d.q x k l * φ l (coords x)
  have c (i : Fin n) : Continuous fun x : Fin n → ℝ≥0 => (x i : ℝ) :=
    NNReal.continuous_coe.comp (continuous_apply i)
  refine .add (.add (continuous_finsetSum _ fun i _ => ((c i).mul (f i)).mul (h₁ _)) (.div_const
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => .mul ?_ (h₂ _ _)) 2))
    (continuous_finsetSum _ fun l _ => (q l).mul (h₀ l))
  exact ((((c i).mul (c j)).mul (g i)).mul (g j)).mul continuous_const

theorem generator_continuous (hd : Regular d) {φ : Fin m → (Fin n → ℝ) → ℝ} (hφ : Admissible φ) :
    Continuous (d.generator φ) :=
  generator_continuous_of_smooth hd hφ.smooth

/- A common constant has zero generator, since the rates of each mode sum to zero. -/
theorem generator_const (hd : Regular d) (a : ℝ) (z : State n m) :
    d.generator (fun _ _ => a) z = 0 := by
  simp [generator_eq, ← Finset.sum_mul, hd.rows]

/- The generator of an admissible test vanishes far out, where the test is one constant. -/
theorem generator_compact (hd : Regular d) {φ : Fin m → (Fin n → ℝ) → ℝ} (hφ : Admissible φ) :
    HasCompactSupport (d.generator φ) := by
  obtain ⟨a, R, h⟩ := hφ.tail
  refine HasCompactSupport.intro (isCompact_box R) fun z hz => ?_
  rw [generator_congr (ψ := fun _ _ => a) fun k => h k z.1 (not_le.mp hz).le, generator_const hd]

/- Chain rule of the generator: the correction is the covariance form of the gradient. -/
theorem generator_comp (hd : Regular d) {V : (Fin n → ℝ) → ℝ} {ρ : ℝ → ℝ} {z : State n m}
    (hV : ContDiffAt ℝ 2 V (coords z.1)) (hρ : ContDiffAt ℝ 2 ρ (V (coords z.1))) :
    d.generator (fun _ x => ρ (V x)) z =
      deriv ρ (V (coords z.1)) * d.generator (fun _ => V) z +
        deriv (deriv ρ) (V (coords z.1)) / 2 * carre d V z := by
  have h₁ : ∀ᶠ y in 𝓝 (coords z.1), ∀ v : Fin n → ℝ, fderiv ℝ (fun x => ρ (V x)) y v =
      deriv ρ (V y) * fderiv ℝ V y v := by
    filter_upwards [hV.eventually (by simp), hV.continuousAt.eventually (hρ.eventually (by simp))]
      with y h₂ h₃ v
    have : HasFDerivAt (fun x => ρ (V x)) (deriv ρ (V y) • fderiv ℝ V y) y :=
      (h₃.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt y
        (h₂.differentiableAt two_ne_zero).hasFDerivAt
    rw [this.fderiv]
    simp
  have h₂ (v w : Fin n → ℝ) :
      fderiv ℝ (fun y => fderiv ℝ (fun x => ρ (V x)) y v) (coords z.1) w =
        deriv ρ (V (coords z.1)) * fderiv ℝ (fun y => fderiv ℝ V y v) (coords z.1) w +
          deriv (deriv ρ) (V (coords z.1)) * fderiv ℝ V (coords z.1) v *
            fderiv ℝ V (coords z.1) w := by
    have e : (fun y => fderiv ℝ (fun x => ρ (V x)) y v) =ᶠ[𝓝 (coords z.1)]
        fun y => deriv ρ (V y) * fderiv ℝ V y v := h₁.mono fun y hy => hy v
    have hs : ContDiffAt ℝ 1 (deriv ρ) (V (coords z.1)) := hρ.derivWithin (by decide)
    have h₃ : HasFDerivAt (fun x => deriv ρ (V x)) (deriv (deriv ρ) (V (coords z.1)) •
        fderiv ℝ V (coords z.1)) (coords z.1) :=
      (hs.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt (coords z.1)
        (hV.differentiableAt two_ne_zero).hasFDerivAt
    have h₄ := ((partial_contDiffAt hV v).differentiableAt one_ne_zero).hasFDerivAt
    rw [e.fderiv_eq, (h₃.fun_mul h₄).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have h₃ := h₁.self_of_nhds
  have h₄ (a : ℝ) : ∑ l, d.q z.1 z.2 l * a = 0 := by rw [← Finset.sum_mul, hd.rows, zero_mul]
  simp only [generator_eq, h₂, h₃, h₄, carre, add_zero, mul_add, Finset.sum_add_distrib,
    add_div, Finset.mul_sum, Finset.sum_div]
  rw [add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/- The generator is linear on mode-independent tests. -/
theorem generator_add (hd : Regular d) {V W : (Fin n → ℝ) → ℝ} {z : State n m}
    (hV : ContDiffAt ℝ 2 V (coords z.1)) (hW : ContDiffAt ℝ 2 W (coords z.1)) :
    d.generator (fun _ x => V x + W x) z =
      d.generator (fun _ => V) z + d.generator (fun _ => W) z := by
  have h₁ : ∀ᶠ y in 𝓝 (coords z.1), ∀ v : Fin n → ℝ, fderiv ℝ (fun x => V x + W x) y v =
      fderiv ℝ V y v + fderiv ℝ W y v := by
    filter_upwards [hV.eventually (by simp), hW.eventually (by simp)] with y h₂ h₃ v
    rw [fderiv_fun_add (h₂.differentiableAt two_ne_zero) (h₃.differentiableAt two_ne_zero)]
    rfl
  have h₂ (v w : Fin n → ℝ) :
      fderiv ℝ (fun y => fderiv ℝ (fun x => V x + W x) y v) (coords z.1) w =
        fderiv ℝ (fun y => fderiv ℝ V y v) (coords z.1) w +
          fderiv ℝ (fun y => fderiv ℝ W y v) (coords z.1) w := by
    have e : (fun y => fderiv ℝ (fun x => V x + W x) y v) =ᶠ[𝓝 (coords z.1)]
        fun y => fderiv ℝ V y v + fderiv ℝ W y v := h₁.mono fun y hy => hy v
    rw [e.fderiv_eq, fderiv_fun_add ((partial_contDiffAt hV v).differentiableAt one_ne_zero)
      ((partial_contDiffAt hW v).differentiableAt one_ne_zero)]
    rfl
  have h₃ := h₁.self_of_nhds
  have h₄ (a : ℝ) : ∑ l, d.q z.1 z.2 l * a = 0 := by rw [← Finset.sum_mul, hd.rows, zero_mul]
  simp only [generator_eq, h₂, h₃, h₄, add_zero, mul_add, Finset.sum_add_distrib, add_div]
  ring

theorem generator_const_mul (hd : Regular d) {V : (Fin n → ℝ) → ℝ} {z : State n m}
    (hV : ContDiffAt ℝ 2 V (coords z.1)) (a : ℝ) :
    d.generator (fun _ x => a * V x) z = a * d.generator (fun _ => V) z := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ => a * s) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have h₁ : deriv (fun s : ℝ => a * s) = fun _ => a := funext fun s => (h s).deriv
  rw [generator_comp hd (ρ := fun s => a * s) hV (contDiffAt_const.mul contDiffAt_id), h₁]
  simp

/- The covariance `ΓᵀΓ` makes the form of the gradient a sum of squares. -/
theorem carre_sum_sq (d : EcologicalCoefficients n m) (V : (Fin n → ℝ) → ℝ) (z : State n m) :
    carre d V z = ∑ j, (∑ i, d.Γ j i *
      ((z.1 i : ℝ) * d.g i z * fderiv ℝ V (coords z.1) (Pi.single i 1))) ^ 2 := by
  let v (i : Fin n) := (z.1 i : ℝ) * d.g i z * fderiv ℝ V (coords z.1) (Pi.single i 1)
  calc carre d V z = ∑ i, ∑ j, ∑ k, d.Γ k i * v i * (d.Γ k j * v j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, v]
        ring
    _ = ∑ i, ∑ k, ∑ j, d.Γ k i * v i * (d.Γ k j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [pow_two, Finset.sum_mul_sum]

theorem carre_nonneg (d : EcologicalCoefficients n m) (V : (Fin n → ℝ) → ℝ) (z : State n m) :
    0 ≤ carre d V z := by
  rw [carre_sum_sq]
  positivity

/- The ratios `xᵢ / (xᵢ + e)`, which come from the logarithms `log (xᵢ + e)`. -/
noncomputable def ratio (e : ℝ) (z : State n m) (i : Fin n) : ℝ := (z.1 i : ℝ) / (z.1 i + e)

theorem add_pos_coords {e : ℝ} (he : 0 < e) (x : Fin n → ℝ≥0) (i : Fin n) : 0 < coords x i + e :=
  add_pos_of_nonneg_of_pos (x i).coe_nonneg he

theorem ratio_mem {e : ℝ} (he : 0 < e) (z : State n m) (i : Fin n) :
    ratio e z i ∈ Icc (0 : ℝ) 1 := by
  have h := add_pos_coords he z.1 i
  have h₀ : (0 : ℝ) ≤ z.1 i := (z.1 i).coe_nonneg
  exact ⟨div_nonneg h₀ h.le, (div_le_one h).mpr (le_add_of_nonneg_right he.le)⟩

private theorem coord_contDiffAt (i : Fin n) (y : Fin n → ℝ) :
    ContDiffAt ℝ 2 (fun x : Fin n → ℝ => x i) y := by
  fun_prop

theorem log_coord_contDiffAt {e : ℝ} (he : 0 < e) (x : Fin n → ℝ≥0) (i : Fin n) :
    ContDiffAt ℝ 2 (fun y : Fin n → ℝ => Real.log (y i + e)) (coords x) :=
  ((coord_contDiffAt i _).add contDiffAt_const).log (add_pos_coords he x i).ne'

private theorem fderiv_coord (i : Fin n) (y v : Fin n → ℝ) :
    fderiv ℝ (fun x : Fin n → ℝ => x i) y v = v i := by
  rw [(hasFDerivAt_apply i y).fderiv]
  rfl

private theorem generator_coord (hd : Regular d) (i : Fin n) (z : State n m) :
    d.generator (fun _ x => x i) z = z.1 i * d.f i z := by
  have h : ∑ l, d.q z.1 z.2 l * coords z.1 i = 0 := by rw [← Finset.sum_mul, hd.rows, zero_mul]
  rw [generator_eq, h]
  simp [fderiv_coord, Pi.single_apply]

private theorem carre_coord (i : Fin n) (z : State n m) :
    carre d (fun x => x i) z =
      (z.1 i : ℝ) ^ 2 * d.g i z ^ 2 * (d.Γ.transpose * d.Γ) i i := by
  unfold carre
  simp only [fderiv_coord, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

theorem generator_log_coord (hd : Regular d) {e : ℝ} (he : 0 < e) (i : Fin n) (z : State n m) :
    d.generator (fun _ x => Real.log (x i + e)) z = ratio e z i * d.f i z -
      (d.Γ.transpose * d.Γ) i i * (ratio e z i * d.g i z) ^ 2 / 2 := by
  have hx := add_pos_coords he z.1 i
  have h₁ : deriv (fun s : ℝ => Real.log (s + e)) = fun s => (s + e)⁻¹ := by
    funext s
    rw [deriv_comp_add_const, Real.deriv_log]
  have h₂ : deriv (fun s : ℝ => (s + e)⁻¹) (coords z.1 i) = -((coords z.1 i + e) ^ 2)⁻¹ := by
    rw [deriv_comp_add_const (f := fun s : ℝ => s⁻¹), deriv_inv]
  rw [generator_comp hd (V := fun x => x i) (ρ := fun s => Real.log (s + e))
    (coord_contDiffAt i _) ((contDiffAt_id.add contDiffAt_const).log hx.ne'),
    h₁, h₂, generator_coord hd, carre_coord]
  unfold ratio
  change (coords z.1 i + e)⁻¹ * (coords z.1 i * d.f i z) + -((coords z.1 i + e) ^ 2)⁻¹ / 2 *
    (coords z.1 i ^ 2 * d.g i z ^ 2 * (d.Γ.transpose * d.Γ) i i) =
      coords z.1 i / (coords z.1 i + e) * d.f i z - (d.Γ.transpose * d.Γ) i i *
        (coords z.1 i / (coords z.1 i + e) * d.g i z) ^ 2 / 2
  field_simp
  ring

/- The growth rate of one species is at most a multiple of the control, for every ratio between zero
and one. -/
theorem abs_growth_le (d : EcologicalCoefficients n m) (z : State n m) (i : Fin n) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    |a * d.f i z - (d.Γ.transpose * d.Γ) i i * (a * d.g i z) ^ 2 / 2| ≤
      (1 + |(d.Γ.transpose * d.Γ) i i|) * control d z := by
  have h₁ : |a * d.f i z| ≤ |d.f i z| := by
    rw [abs_mul, abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2
  have h₂ : |(d.Γ.transpose * d.Γ) i i * (a * d.g i z) ^ 2 / 2| ≤
      |(d.Γ.transpose * d.Γ) i i| * d.g i z ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (a * d.g i z)), abs_two, mul_pow]
    have h₃ : a ^ 2 * d.g i z ^ 2 ≤ d.g i z ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha.1 ha.2)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg ((d.Γ.transpose * d.Γ) i i))
    have h₅ : 0 ≤ |(d.Γ.transpose * d.Γ) i i| * d.g i z ^ 2 := by positivity
    have h₆ : 0 ≤ |(d.Γ.transpose * d.Γ) i i| * (a ^ 2 * d.g i z ^ 2) := by positivity
    linarith
  have h₃ := term_le_control d z i
  have h₄ := abs_nonneg (d.f i z)
  have h₅ := abs_nonneg ((d.Γ.transpose * d.Γ) i i)
  have h₆ := sq_nonneg (d.g i z)
  have h₇ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  nlinarith [mul_nonneg h₅ h₄, mul_nonneg h₅ h₆, mul_le_mul_of_nonneg_left h₃ h₅]

theorem continuous_logGrowth (hd : Regular d) (i : Fin n) :
    Continuous (logGrowth d.f d.g (d.Γ.transpose * d.Γ) i) :=
  (hd.continuous_drift i).sub
    ((continuous_const.mul ((hd.continuous_noise i).pow 2)).div_const 2)

theorem abs_logGrowth_le (d : EcologicalCoefficients n m) (i : Fin n) (z : State n m) :
    |logGrowth d.f d.g (d.Γ.transpose * d.Γ) i z| ≤
      (1 + |(d.Γ.transpose * d.Γ) i i|) * control d z := by
  simpa [logGrowth] using abs_growth_le d z i (a := 1) ⟨zero_le_one, le_rfl⟩

/- A test that is `C²` with compact support in every mode is admissible, with constant value 0. -/
theorem admissible_of_compact {φ : Fin m → (Fin n → ℝ) → ℝ}
    (hφ : ∀ k, ContDiff ℝ 2 (φ k) ∧ HasCompactSupport (φ k)) : Admissible φ where
  smooth k _ := (hφ k).1.contDiffAt
  tail := by
    choose R hR using fun k => (hφ k).2.isCompact.isBounded.exists_norm_le
    obtain ⟨M, hM⟩ := Finite.exists_le R
    refine ⟨0, M + 1, fun k x hx => notMem_tsupport_iff_eventuallyEq.mp fun hs => ?_⟩
    linarith [hR k _ hs, hM k]

/- An admissible test is continuous on the state space. -/
theorem Admissible.continuous {φ : Fin m → (Fin n → ℝ) → ℝ} (hφ : Admissible φ) :
    Continuous fun y : State n m => φ y.2 (coords y.1) :=
  continuous_prod_of_discrete_right.mpr fun k => continuous_comp_coords (hφ.smooth k)

/- An admissible test is bounded on the state space. -/
theorem Admissible.bounded {φ : Fin m → (Fin n → ℝ) → ℝ} (hφ : Admissible φ) :
    ∃ C : ℝ, ∀ y : State n m, ‖φ y.2 (coords y.1)‖ ≤ C := by
  obtain ⟨a, R, h⟩ := hφ.tail
  obtain ⟨C, hC⟩ := (isCompact_box R).exists_bound_of_continuousOn hφ.continuous.continuousOn
  refine ⟨max C ‖a‖, fun y => ?_⟩
  by_cases hy : ‖coords y.1‖ ≤ R
  · exact (hC y hy).trans (le_max_left _ _)
  · rw [(h y.2 y.1 (not_le.mp hy).le).eq_of_nhds]
    exact le_max_right _ _

/- The generator of an admissible test is bounded. -/
theorem generator_bounded (hd : Regular d) {φ : Fin m → (Fin n → ℝ) → ℝ} (hφ : Admissible φ) :
    ∃ C : ℝ, ∀ z, ‖d.generator φ z‖ ≤ C :=
  (generator_continuous hd hφ).bounded_above_of_compact_support (generator_compact hd hφ)

/- Continuous functions with compact support are uniform limits of compactly supported `C²`
tests. -/
private theorem exists_test_near {f : State n m → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) : ∃ φ : Fin m → (Fin n → ℝ) → ℝ,
      (∀ k, ContDiff ℝ 2 (φ k) ∧ HasCompactSupport (φ k)) ∧
        ∀ y : State n m, |φ y.2 (coords y.1) - f y| ≤ ε := by
  let p (y : Fin n → ℝ) : Fin n → ℝ≥0 := fun i => (y i).toNNReal
  have hp (x : Fin n → ℝ≥0) : p (coords x) = x := funext fun i => Real.toNNReal_coe
  have hs (k : Fin m) : HasCompactSupport fun x : Fin n → ℝ≥0 => f (x, k) :=
    .intro (hc.isCompact.image continuous_fst) fun x hx => by
      by_contra hne
      exact hx ⟨(x, k), subset_tsupport f hne, rfl⟩
  have hu (k : Fin m) : UniformContinuous fun y => f (p y, k) :=
    ((hs k).uniformContinuous_of_continuous (hf.comp (.prodMk_left k))).comp
      (uniformContinuous_pi.mpr fun i => Real.lipschitzWith_toNNReal.uniformContinuous.comp
        (Pi.uniformContinuous_proj _ i))
  choose H hH hn using fun k => (hu k).exists_contDiff_dist_le hε
  obtain ⟨R, hR⟩ :=
    (hc.isCompact.image (continuous_coords.comp continuous_fst)).isBounded.exists_norm_le
  let χ : ContDiffBump (0 : Fin n → ℝ) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine ⟨fun k y => χ y * H k y, fun k => ⟨χ.contDiff.mul ((hH k).of_le (by simp)),
    χ.hasCompactSupport.mul_right⟩, fun y => ?_⟩
  have h := hn y.2 (coords y.1)
  rw [hp, Real.dist_eq] at h
  change |χ (coords y.1) * H y.2 (coords y.1) - f y| ≤ ε
  by_cases hy : ‖coords y.1‖ ≤ max R 1
  · rw [show χ (coords y.1) = 1 from χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy),
      one_mul]
    exact h.le
  · have hz : f y = 0 := by
      by_contra hne
      exact hy ((hR _ ⟨y, subset_tsupport f hne, rfl⟩).trans (le_max_left _ _))
    rw [hz, sub_zero] at h ⊢
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans h.le

/- From a fixed starting state the expectation of a compactly supported `C²` test is Lipschitz in
time. -/
private theorem test_lipschitz (hd : Regular d) (hK : Solves d K) {φ : Fin m → (Fin n → ℝ) → ℝ}
    (hφ : ∀ k, ContDiff ℝ 2 (φ k) ∧ HasCompactSupport (φ k)) (z : State n m) :
    ∃ C : ℝ≥0, LipschitzWith C fun t : ℝ≥0 => ∫ y, φ y.2 (coords y.1) ∂K t z := by
  have ha := admissible_of_compact hφ
  obtain ⟨C, hC⟩ := generator_bounded hd ha
  have h₁ (t : ℝ≥0) (y : State n m) :
      ‖(∫ w, φ w.2 (coords w.1) ∂K t y) - φ y.2 (coords y.1)‖ ≤ C * t := by
    rw [hK.dynkin φ hφ, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s _ => ?_).trans_eq
      (by simp)
    have := hK.markov s.toNNReal
    exact (norm_integral_le_of_norm_le_const (.of_forall hC)).trans_eq (by simp)
  have hi (t : ℝ≥0) (y : State n m) : Integrable (fun w => φ w.2 (coords w.1)) (K t y) := by
    have := hK.markov t
    obtain ⟨B, hB⟩ := ha.bounded
    exact .of_bound ha.continuous.aestronglyMeasurable B (.of_forall hB)
  have h₂ (s t : ℝ≥0) : ‖(∫ w, φ w.2 (coords w.1) ∂K (s + t) z) -
      ∫ w, φ w.2 (coords w.1) ∂K s z‖ ≤ C * t := by
    have := hK.markov s
    have hI := hi (s + t) z
    rw [hK.add] at hI ⊢
    rw [Kernel.integral_comp hI, ← integral_sub hI.integral_comp (hi s z)]
    exact (norm_integral_le_of_norm_le_const (.of_forall (h₁ t))).trans_eq (by simp)
  refine ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  wlog hab : b ≤ a generalizing a b
  · rw [dist_comm, dist_comm a]
    exact this b a (le_of_not_ge hab)
  have h := h₂ b (a - b)
  rw [add_tsub_cancel_of_le hab] at h
  rw [dist_eq_norm]
  refine h.trans ?_
  rw [NNReal.dist_eq, ← NNReal.coe_sub hab, abs_of_nonneg (a - b).coe_nonneg]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (a - b).coe_nonneg

/- Under `Regular` and `Solves`, without a realization by paths, expectations of continuous
functions with compact support are continuous in time, hence measurable and integrable on bounded
time intervals. -/
theorem continuous_integral_time (hd : Regular d) (hK : Solves d K) {f : State n m → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (z : State n m) :
    Continuous fun t : ℝ≥0 => ∫ y, f y ∂K t z := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨φ, hφ, hn⟩ := exists_test_near hf hc (half_pos hε)
  obtain ⟨C, hC⟩ := test_lipschitz hd hK hφ z
  refine ⟨_, hC.continuous, fun t => h ?_⟩
  have := hK.markov t
  have ha := admissible_of_compact hφ
  obtain ⟨B, hB⟩ := ha.bounded
  obtain ⟨D, hD⟩ := hf.bounded_above_of_compact_support hc
  rw [dist_eq_norm, ← integral_sub (.of_bound hf.aestronglyMeasurable D (.of_forall hD))
    (.of_bound ha.continuous.aestronglyMeasurable B (.of_forall hB))]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun y => ?_)).trans_lt
    (by simpa using hε)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hn y

/- Expectations of bounded continuous functions are continuous in time: no mass escapes over a
short time, because the laws are probabilities. -/
private theorem continuous_integral_time_of_bounded (hd : Regular d) (hK : Solves d K)
    {f : State n m → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) (z : State n m) :
    Continuous fun t : ℝ≥0 => ∫ y, f y ∂K t z := by
  let χ (N : ℕ) (y : State n m) : ℝ := max 0 (min 1 (N + 1 - ‖coords y.1‖))
  have hχ (N : ℕ) : Continuous (χ N) := continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_coords.comp continuous_fst).norm))
  have h₀ (N : ℕ) (y : State n m) : 0 ≤ χ N y := le_max_left _ _
  have h₁ (N : ℕ) (y : State n m) : χ N y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hn (N : ℕ) (y : State n m) : ‖χ N y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (h₀ N y)]
    exact h₁ N y
  have hc (N : ℕ) : HasCompactSupport (χ N) := .intro (isCompact_box (N + 1)) fun y hy => by
    have h : (N : ℝ) + 1 < ‖coords y.1‖ := not_le.mp hy
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hi (N : ℕ) (t : ℝ≥0) : Integrable (χ N) (K t z) := by
    have := hK.markov t
    exact .of_bound (hχ N).aestronglyMeasurable 1 (.of_forall (hn N))
  have hif (t : ℝ≥0) : Integrable f (K t z) := by
    have := hK.markov t
    exact .of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hlim (t : ℝ≥0) : Tendsto (fun N => ∫ y, χ N y ∂K t z) atTop (𝓝 1) := by
    have := hK.markov t
    have h := tendsto_integral_of_dominated_convergence (μ := K t z) (F := χ) (f := fun _ => 1)
      (fun _ => 1) (fun N => (hχ N).aestronglyMeasurable) (integrable_const 1)
      (fun N => .of_forall (hn N))
      (.of_forall fun y => tendsto_const_nhds.congr' <| (eventually_ge_atTop ⌈‖coords y.1‖⌉₊).mono
        fun N hN => by
          have := Nat.ceil_le.mp hN
          simp only [χ]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one])
    simpa using h
  have hbd (N : ℕ) (t : ℝ≥0) : |(∫ y, f y ∂K t z) - ∫ y, f y * χ N y ∂K t z| ≤
      C * (1 - ∫ y, χ N y ∂K t z) := by
    have := hK.markov t
    have hp (y : State n m) : |f y - f y * χ N y| ≤ C * (1 - χ N y) := by
      have h := sub_nonneg.mpr (h₁ N y)
      rw [show f y - f y * χ N y = f y * (1 - χ N y) by ring, abs_mul, abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hC y) h
    have hj : Integrable (fun y => f y * χ N y) (K t z) :=
      (hif t).mul_bdd (hχ N).aestronglyMeasurable (.of_forall (hn N))
    rw [← integral_sub (hif t) hj]
    refine abs_integral_le_integral_abs.trans ((integral_mono ((hif t).sub hj).abs
      (((integrable_const 1).sub (hi N t)).const_mul C) hp).trans_eq ?_)
    simp only [Pi.sub_apply]
    rw [integral_const_mul, integral_sub (integrable_const 1) (hi N t), integral_const,
      probReal_univ, one_smul]
  refine continuous_of_locally_uniform_approx_of_continuousAt fun t u hu => ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.mp hu
  have ht : Tendsto (fun N => C * (1 - ∫ y, χ N y ∂K t z)) atTop (𝓝 0) := by
    simpa using ((hlim t).const_sub 1).const_mul C
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hcN := continuous_integral_time hd hK (hχ N) (hc N) z
  refine ⟨{s | C * (1 - ∫ y, χ N y ∂K s z) < ε},
    (continuous_const.mul (continuous_const.sub hcN)).continuousAt.eventually (gt_mem_nhds hN),
    fun s => ∫ y, f y * χ N y ∂K s z,
    (continuous_integral_time hd hK (hf.mul (hχ N)) (hc N).mul_left z).continuousAt,
    fun s hs => h ?_⟩
  rw [Real.dist_eq]
  exact (hbd N s).trans_lt hs

/- The mass that the laws from one state give to an open set is lower semicontinuous in time. -/
theorem lowerSemicontinuous_time (hd : Regular d) (hK : Solves d K) (z : State n m)
    {O : Set (State n m)} (hO : IsOpen O) : LowerSemicontinuous fun t : ℝ≥0 => K t z O := by
  let μ (t : ℝ≥0) : ProbabilityMeasure (State n m) :=
    ⟨K t z, (hK.markov t).isProbabilityMeasure z⟩
  have hμ : Continuous μ := ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    fun f => continuous_integral_time_of_bounded hd hK f.continuous f.norm_coe_le_norm z
  exact lowerSemicontinuous_iff_le_liminf.mpr fun t =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ.continuousAt hO

/- A path through `O` at time `s`: a lower bound on `O` for the remaining time. -/
theorem mul_le_comp (hK : Solves d K) (s t : ℝ≥0) (x : State n m) {O A : Set (State n m)}
    (hO : MeasurableSet O) (hA : MeasurableSet A) {b : ℝ≥0∞} (h : ∀ y ∈ O, b ≤ K t y A) :
    K s x O * b ≤ K (s + t) x A := by
  rw [hK.add, Kernel.comp_apply' _ _ _ hA]
  calc K s x O * b = ∫⁻ _ in O, b ∂K s x := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in O, K t y A ∂K s x := setLIntegral_mono' hO h
    _ ≤ ∫⁻ y, K t y A ∂K s x := setLIntegral_le_lintegral _ _

/- A real process whose paths are almost surely right continuous is jointly measurable, up to null
sets, in the time and the path: read it at the next point of a grid. -/
private theorem aestronglyMeasurable_uncurry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {ν : Measure ℝ} [SFinite ν] {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hr : ∀ᵐ ω ∂μ, ∀ t, ContinuousWithinAt (X · ω) (Ici t) t) :
    AEStronglyMeasurable (fun p : ℝ × Ω => X p.1.toNNReal p.2) (ν.prod μ) := by
  let τ (N : ℕ) (s : ℝ≥0) : ℝ≥0 := (⌊((N : ℝ≥0) + 1) * s⌋₊ + 1) / (N + 1)
  have hτ (s : ℝ≥0) : Tendsto (τ · s) atTop (𝓝[Ici s] s) := by
    have h₁ (N : ℕ) : s ≤ τ N s := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (Nat.lt_floor_add_one _).le
    have h₂ (N : ℕ) : τ N s ≤ s + 1 / ((N : ℝ≥0) + 1) := by
      rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel (by positivity), mul_comm s]
      exact add_le_add_left (Nat.floor_le bot_le) 1
    have h₃ : Tendsto (fun N : ℕ => s + 1 / ((N : ℝ≥0) + 1)) atTop (𝓝 s) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add s
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      h₃ h₁ h₂, .of_forall h₁⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N p => X (τ N p.1.toNNReal) p.2) (fun N => ?_) ?_
  · have h : Measurable fun q : ℕ × Ω => X (((q.1 : ℝ≥0) + 1) / (N + 1)) q.2 :=
      measurable_from_prod_countable_right fun j => hm (((j : ℝ≥0) + 1) / (N + 1))
    exact (h.comp ((Nat.measurable_floor.comp (measurable_const.mul
      (measurable_real_toNNReal.comp measurable_fst))).prodMk measurable_snd)).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hr] with p hp
    exact (hp p.1.toNNReal).tendsto.comp (hτ _)

/- Expectations of a realized process solve the integrated generator equation. -/
theorem solves_of_realizes {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : State n m → Measure Ω} {Z : ℝ≥0 → Ω → State n m} (hd : Regular d)
    (h : d.Realizes ℱ P Z K) : Solves d K := by
  obtain ⟨hmk, hzero, hadd, hZ, hx⟩ := h
  refine ⟨hmk, hzero, hadd, fun φ hφ t z => ?_⟩
  obtain ⟨hP, hmap, hpath, hmart⟩ := hx z
  have hZm (s : ℝ≥0) : Measurable (Z s) := ((hZ s).mono (ℱ.le s)).measurable
  have ha := admissible_of_compact hφ
  have hc := generator_continuous hd ha
  obtain ⟨C, hC⟩ := generator_bounded hd ha
  obtain ⟨B, hB⟩ := ha.bounded
  have hj : AEStronglyMeasurable (fun p : ℝ × Ω => d.generator φ (Z p.1.toNNReal p.2))
      ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P z)) := by
    refine aestronglyMeasurable_uncurry (X := fun s ω => d.generator φ (Z s ω))
      (fun s => hc.measurable.comp (hZm s)) ?_
    filter_upwards [hpath] with ω hω s
    exact hc.continuousAt.comp_continuousWithinAt
      (hω.2.1.continuousAt.continuousWithinAt.prodMk (hω.2.2.1 s))
  have hI : Integrable (Function.uncurry fun (s : ℝ) ω => d.generator φ (Z s.toNNReal ω))
      ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P z)) :=
    .of_bound hj C (.of_forall fun p => hC _)
  have he (s : ℝ≥0) {f : State n m → ℝ} (hf : Continuous f) :
      (∫ y, f y ∂K s z) = ∫ ω, f (Z s ω) ∂P z := by
    rw [← hmap s, integral_map (hZm s).aemeasurable hf.aestronglyMeasurable]
  have hi (s : ℝ≥0) : Integrable (fun ω => φ (Z s ω).2 (coords (Z s ω).1)) (P z) :=
    .of_bound (ha.continuous.measurable.comp (hZm s)).aestronglyMeasurable B
      (.of_forall fun ω => hB _)
  have hm := (hmart φ hφ).setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  have h₀ : (∫ ω, φ (Z 0 ω).2 (coords (Z 0 ω).1) ∂P z) = φ z.2 (coords z.1) := by
    rw [← he 0 ha.continuous, hzero, Kernel.id_apply, integral_dirac]
  have h₁ : (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), d.generator φ (Z s.toNNReal ω)) ∂P z) =
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, d.generator φ y ∂K s.toNNReal z := by
    simp only [he _ hc, intervalIntegral.integral_of_le t.coe_nonneg]
    exact (integral_integral_swap hI).symm
  have h₂ : Integrable (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), d.generator φ (Z s.toNNReal ω))
      (P z) := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact hI.integral_prod_right
  simp only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same, sub_self,
    integral_zero] at hm
  have h₃ : Integrable (fun ω => φ (Z t ω).2 (coords (Z t ω).1) - φ (Z 0 ω).2 (coords (Z 0 ω).1))
      (P z) := (hi t).sub (hi 0)
  have h₄ := (integral_sub h₃ h₂).symm.trans hm.symm
  rw [integral_sub (hi t) (hi 0), h₀, h₁, ← he t ha.continuous] at h₄
  linarith

/- Subtracting one constant in all modes does not change the generator. -/
private theorem generator_sub_const (hd : Regular d) (φ : Fin m → (Fin n → ℝ) → ℝ) (a : ℝ)
    (z : State n m) : d.generator (fun k x => φ k x - a) z = d.generator φ z := by
  simp only [generator_eq, fderiv_sub_const, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hd.rows, zero_mul, sub_zero]

/- Near the orthant an admissible test is its tail value plus a compactly supported test. -/
private theorem exists_compact {φ : Fin m → (Fin n → ℝ) → ℝ} (hφ : Admissible φ) :
    ∃ (a : ℝ) (ψ : Fin m → (Fin n → ℝ) → ℝ),
      (∀ k, ContDiff ℝ 2 (ψ k) ∧ HasCompactSupport (ψ k)) ∧
        ∀ k (x : Fin n → ℝ≥0), ψ k =ᶠ[𝓝 (coords x)] fun y => φ k y - a := by
  obtain ⟨a, R, h⟩ := hφ.tail
  let W : Set (Fin n → ℝ) := {y | ∀ k, ContDiffAt ℝ 2 (φ k) y}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun y hy =>
    eventually_all.mpr fun k => (hy k).eventually (by simp)
  let C : Set (Fin n → ℝ) := range coords ∩ Metric.closedBall 0 R
  have hC : IsCompact C :=
    (isCompact_closedBall 0 R).inter_left isClosedEmbedding_coords.isClosed_range
  have hCW : C ⊆ W := by
    rintro _ ⟨⟨x, rfl⟩, -⟩ k
    exact hφ.smooth k x
  obtain ⟨V, hV, hCV, hVW, hc⟩ := exists_open_between_and_isCompact_closure hC hW hCW
  obtain ⟨L, hL, hCL, hLV⟩ := exists_compact_between hC hV hCV
  obtain ⟨χ, hχ, _, hs, ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2) hV hL.isClosed hLV
  have hz (y : Fin n → ℝ) (hy : y ∉ closure V) : χ y = 0 := by
    by_contra hne
    exact hy (subset_closure (hs ▸ (show y ∈ Function.support χ from hne)))
  refine ⟨a, fun k y => χ y * (φ k y - a), fun k => ⟨contDiff_iff_contDiffAt.mpr fun y => ?_,
    .intro hc fun y hy => by simp [hz y hy]⟩, fun k x => ?_⟩
  · by_cases hy : y ∈ W
    · exact hχ.contDiffAt.mul ((hy k).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show y ∈ (closure V)ᶜ from fun hc => hy (hVW hc))] with w hw
      simp [hz w hw]
  · rcases le_total R ‖coords x‖ with hR | hR
    · filter_upwards [h k x hR] with y hy
      simp [hy]
    · filter_upwards [mem_interior_iff_mem_nhds.mp (hCL ⟨mem_range_self x, by simpa using hR⟩)]
        with y hy
      simp [(ho y).mp hy]

/- The integrated generator equation for admissible tests. -/
theorem dynkin_admissible (hd : Regular d) (hK : Solves d K) {φ : Fin m → (Fin n → ℝ) → ℝ}
    (hφ : Admissible φ) (t : ℝ≥0) (z : State n m) :
    (∫ y, φ y.2 (coords y.1) ∂K t z) = φ z.2 (coords z.1) +
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, d.generator φ y ∂K s.toNNReal z := by
  obtain ⟨a, ψ, hψ, h⟩ := exists_compact hφ
  have := hK.markov t
  obtain ⟨B, hB⟩ := hφ.bounded
  have hi : Integrable (fun y : State n m => φ y.2 (coords y.1)) (K t z) :=
    .of_bound hφ.continuous.aestronglyMeasurable B (.of_forall hB)
  have hg (y : State n m) : d.generator ψ y = d.generator φ y :=
    (generator_congr fun k => h k y.1).trans (generator_sub_const hd φ a y)
  have he := hK.dynkin ψ hψ t z
  simp only [(h _ _).eq_of_nhds, hg] at he
  rw [integral_sub hi (integrable_const a), integral_const, probReal_univ, one_smul] at he
  linarith

/- A Lyapunov function exceeds every level far out. -/
theorem IsLyapunov.proper (hU : IsLyapunov d U) (R : ℝ) :
    ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < U (coords x) := by
  obtain ⟨a, b, ha, hb, h⟩ := hU.growth
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop ha).const_mul_atTop hb).eventually_gt_atTop R)
  exact ⟨r, fun x hx => (hr _ hx).trans_le (h x)⟩

/- A truncated proper function is an admissible test. -/
theorem trunc_admissible {R : ℝ} (hR : 0 < R) {V : (Fin n → ℝ) → ℝ}
    (hs : ∀ x : Fin n → ℝ≥0, ContDiffAt ℝ 2 V (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < V (coords x)) :
    Admissible fun (_ : Fin m) x => trunc R (V x) where
  smooth _ x := (trunc_smooth R).contDiffAt.comp _ (hs x)
  tail := by
    obtain ⟨r, hr⟩ := hp (2 * R)
    refine ⟨trunc R (2 * R), r, fun _ x hx => ?_⟩
    filter_upwards [(hs x).continuousAt.eventually (lt_mem_nhds (hr x hx))] with y hy
    exact trunc_of_ge hR hy.le

/- One level of the Lyapunov bound, for the truncated function. -/
private theorem trunc_bound (hd : Regular d) (hK : Solves d K) {V : (Fin n → ℝ) → ℝ}
    (hs : ∀ x : Fin n → ℝ≥0, ContDiffAt ℝ 2 V (coords x)) (h₀ : ∀ x : Fin n → ℝ≥0, 0 ≤ V (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < V (coords x))
    {k : State n m → ℝ} (hk : Continuous k) (hk₀ : ∀ z, 0 ≤ k z) {A : ℝ} (hA : 0 ≤ A)
    (hL : ∀ z, d.generator (fun _ => V) z ≤ A - k z) (t : ℝ≥0) (z : State n m)
    {R : ℝ} (hR : 0 < R) :
    (Measurable fun s : ℝ≥0 =>
      ∫⁻ y, ENNReal.ofReal (truncSlope (V (coords y.1) / R) * k y) ∂K s z) ∧
    (∫⁻ y, ENNReal.ofReal (trunc R (V (coords y.1))) ∂K t z) + (∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
      ∫⁻ y, ENNReal.ofReal (truncSlope (V (coords y.1) / R) * k y) ∂K s.toNNReal z) ≤
        ENNReal.ofReal (V (coords z.1) + A * t) := by
  let w (y : State n m) : ℝ := truncSlope (V (coords y.1) / R) * k y
  have ha : Admissible fun (_ : Fin m) x => trunc R (V x) := trunc_admissible hR hs hp
  have hV : Continuous fun y : State n m => V (coords y.1) :=
    (continuous_comp_coords hs).comp continuous_fst
  have hw : Continuous w := ((continuous_truncSlope_div R).comp hV).mul hk
  have hw₀ (y : State n m) : 0 ≤ w y := mul_nonneg (truncSlope_nonneg _) (hk₀ y)
  have hwc : HasCompactSupport w := by
    obtain ⟨r, hr⟩ := hp (2 * R)
    refine .intro (isCompact_box r) fun y hy => ?_
    have h := (le_div_iff₀ hR).mpr (hr y.1 (not_le.mp hy).le).le
    simp only [w, truncSlope_of_ge h, zero_mul]
  obtain ⟨C, hC⟩ := hw.bounded_above_of_compact_support hwc
  have hi (s : ℝ≥0) : Integrable w (K s z) := by
    have := hK.markov s
    exact .of_bound hw.aestronglyMeasurable C (.of_forall hC)
  have hL' (y : State n m) : d.generator (fun _ x => trunc R (V x)) y ≤ A - w y := by
    rw [generator_comp hd (hs y.1) (trunc_smooth R).contDiffAt]
    have h₁ := mul_le_mul_of_nonneg_left (hL y) (truncSlope_nonneg (V (coords y.1) / R))
    have h₂ := mul_nonneg hA (sub_nonneg.mpr (truncSlope_le_one (V (coords y.1) / R)))
    have h₃ := mul_nonneg (neg_nonneg.mpr (deriv_deriv_trunc_nonpos hR (V (coords y.1))))
      (carre_nonneg d V y)
    rw [show deriv (trunc R) (V (coords y.1)) = truncSlope (V (coords y.1) / R) by rw [deriv_trunc]]
    simp only [w]
    linarith
  let G (s : ℝ≥0) : ℝ := ∫ y, d.generator (fun _ x => trunc R (V x)) y ∂K s z
  let H (s : ℝ≥0) : ℝ := ∫ y, w y ∂K s z
  have hG : Continuous G := continuous_integral_time hd hK (generator_continuous hd ha)
    (generator_compact hd ha) z
  have hH : Continuous H := continuous_integral_time hd hK hw hwc z
  have hGH (s : ℝ≥0) : G s ≤ A - H s := by
    have := hK.markov s
    obtain ⟨D, hD⟩ := generator_bounded hd ha
    have h := integral_mono (μ := K s z)
      (.of_bound (generator_continuous hd ha).aestronglyMeasurable D (.of_forall hD))
      ((integrable_const A).sub (hi s)) hL'
    refine h.trans_eq ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const A) (hi s), integral_const, probReal_univ, one_smul]
  have hH₀ (s : ℝ≥0) : 0 ≤ H s := integral_nonneg hw₀
  have he (s : ℝ≥0) : (∫⁻ y, ENNReal.ofReal (w y) ∂K s z) = ENNReal.ofReal (H s) :=
    (ofReal_integral_eq_lintegral_ofReal (hi s) (.of_forall hw₀)).symm
  have hc : Continuous fun s : ℝ => H s.toNNReal := hH.comp continuous_real_toNNReal
  refine ⟨?_, ?_⟩
  · change Measurable fun s : ℝ≥0 => ∫⁻ y, ENNReal.ofReal (w y) ∂K s z
    simp only [he]
    exact hH.measurable.ennreal_ofReal
  · change (∫⁻ y, ENNReal.ofReal (trunc R (V (coords y.1))) ∂K t z) + (∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
      ∫⁻ y, ENNReal.ofReal (w y) ∂K s.toNNReal z) ≤ _
    have := hK.markov t
    obtain ⟨D, hD⟩ := ha.bounded
    have hρ₀ (y : State n m) : 0 ≤ trunc R (V (coords y.1)) := trunc_nonneg R (h₀ y.1)
    simp only [he]
    rw [← ofReal_integral_eq_lintegral_ofReal (.of_bound ha.continuous.aestronglyMeasurable D
      (.of_forall hD)) (.of_forall hρ₀), ← ofReal_integral_eq_lintegral_ofReal
        hc.integrableOn_Ioc (.of_forall fun s => hH₀ _), ← ENNReal.ofReal_add
        (integral_nonneg hρ₀) (integral_nonneg fun s => hH₀ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dynkin_admissible hd hK ha, ← intervalIntegral.integral_of_le t.coe_nonneg]
    have h₁ : (∫ s in (0 : ℝ)..(t : ℝ), G s.toNNReal) ≤
        ∫ s in (0 : ℝ)..(t : ℝ), (A - H s.toNNReal) :=
      intervalIntegral.integral_mono_on t.coe_nonneg
        ((hG.comp continuous_real_toNNReal).intervalIntegrable _ _)
        ((continuous_const.sub hc).intervalIntegrable _ _) fun s _ => hGH _
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h₁
    linarith [trunc_le (R := R) (h₀ z.1)]

/- Lower limits of sequences in `[0, ∞]` are superadditive. -/
private theorem liminf_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun N => u N + v N) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]
  rw [ENNReal.iSup_add_iSup_of_monotone
    (fun a b h => le_iInf₂ fun i hi => iInf₂_le i (h.trans hi))
    (fun a b h => le_iInf₂ fun i hi => iInf₂_le i (h.trans hi))]
  exact iSup_mono fun N => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (iInf₂_le i hi)

/- A proper nonnegative function whose generator is at most `A - k` bounds its own expectation and
the expected time integral of `k`. -/
theorem lyapunov_bound (hd : Regular d) (hK : Solves d K) {V : (Fin n → ℝ) → ℝ}
    (hs : ∀ x : Fin n → ℝ≥0, ContDiffAt ℝ 2 V (coords x)) (h₀ : ∀ x : Fin n → ℝ≥0, 0 ≤ V (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < V (coords x))
    {k : State n m → ℝ} (hk : Continuous k) (hk₀ : ∀ z, 0 ≤ k z) {A : ℝ} (hA : 0 ≤ A)
    (hL : ∀ z, d.generator (fun _ => V) z ≤ A - k z) (t : ℝ≥0) (z : State n m) :
    (∫⁻ y, ENNReal.ofReal (V (coords y.1)) ∂K t z) +
      (∫⁻ s in Ioc (0 : ℝ) (t : ℝ), ∫⁻ y, ENNReal.ofReal (k y) ∂K s.toNNReal z) ≤
        ENNReal.ofReal (V (coords z.1) + A * t) := by
  let R (N : ℕ) : ℝ := N + 1
  have hR (N : ℕ) : 0 < R N := N.cast_add_one_pos
  have h (N : ℕ) := trunc_bound hd hK hs h₀ hp hk hk₀ hA hL t z (hR N)
  have hV : Continuous fun y : State n m => V (coords y.1) :=
    (continuous_comp_coords hs).comp continuous_fst
  have hN (y : State n m) : ∀ᶠ N : ℕ in atTop, V (coords y.1) ≤ R N :=
    (eventually_ge_atTop _).mono fun N hN => (Nat.ceil_le.mp hN).trans (by simp [R])
  have h₁ : (∫⁻ y, ENNReal.ofReal (V (coords y.1)) ∂K t z) ≤
      liminf (fun N => ∫⁻ y, ENNReal.ofReal (trunc (R N) (V (coords y.1))) ∂K t z) atTop := by
    refine (lintegral_mono fun y => ?_).trans (lintegral_liminf_le fun N =>
      ((trunc_smooth (R N)).continuous.comp hV).measurable.ennreal_ofReal)
    exact le_liminf_of_le (by isBoundedDefault)
      ((hN y).mono fun N h => by rw [trunc_of_le (hR N) h])
  have h₂ (s : ℝ≥0) : (∫⁻ y, ENNReal.ofReal (k y) ∂K s z) ≤ liminf (fun N =>
      ∫⁻ y, ENNReal.ofReal (truncSlope (V (coords y.1) / R N) * k y) ∂K s z) atTop := by
    refine (lintegral_mono fun y => ?_).trans (lintegral_liminf_le fun N =>
      (((continuous_truncSlope_div (R N)).comp hV).mul hk).measurable.ennreal_ofReal)
    exact le_liminf_of_le (by isBoundedDefault)
      ((hN y).mono fun N h => by rw [truncSlope_of_le ((div_le_one (hR N)).mpr h), one_mul])
  have h₃ := (lintegral_mono (μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
    fun s : ℝ => h₂ s.toNNReal).trans (lintegral_liminf_le fun N =>
      (h N).1.comp measurable_real_toNNReal)
  refine (add_le_add h₁ h₃).trans ((liminf_add_liminf_le _ _).trans ?_)
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨N, hN⟩ := hb.exists
    exact hN.trans (h N).2

/- So the expectation of such a function grows at most linearly in time. -/
theorem lyapunov_mean (hd : Regular d) (hK : Solves d K) {V : (Fin n → ℝ) → ℝ}
    (hs : ∀ x : Fin n → ℝ≥0, ContDiffAt ℝ 2 V (coords x)) (h₀ : ∀ x : Fin n → ℝ≥0, 0 ≤ V (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < V (coords x))
    {A : ℝ} (hA : 0 ≤ A) (hL : ∀ z, d.generator (fun _ => V) z ≤ A) (t : ℝ≥0) (z : State n m) :
    Integrable (fun y : State n m => V (coords y.1)) (K t z) ∧
      (∫ y, V (coords y.1) ∂K t z) ≤ V (coords z.1) + A * t := by
  have hV : Continuous fun y : State n m => V (coords y.1) :=
    (continuous_comp_coords hs).comp continuous_fst
  have hn : 0 ≤ᵐ[K t z] fun y => V (coords y.1) := .of_forall fun y => h₀ y.1
  have h := le_self_add.trans (lyapunov_bound hd hK hs h₀ hp (k := fun _ => 0) continuous_const
    (fun _ => le_rfl) hA (fun y => by simpa using hL y) t z)
  have hi : Integrable (fun y : State n m => V (coords y.1)) (K t z) :=
    ⟨hV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (h₀ z.1) (mul_nonneg hA t.coe_nonneg))).mp h⟩

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
