/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Kerr metric in Boyer–Lindquist coordinates

Points of `ℝ⁴` are written `x : Fin 4 → ℝ`. A metric in coordinates is a function
`g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ` giving its components `g x i j`; partial derivatives
are `∂ₖ f x = fderiv ℝ f x (Pi.single k 1)`.
-/

open Set Filter Topology Asymptotics Matrix
open scoped ContDiff

namespace WantedExt.Physics

open Real

@[expose] public section

/-- The Christoffel symbols `Γⁱⱼₖ = ½ gⁱˡ (∂ⱼ gₗₖ + ∂ₖ gₗⱼ - ∂ₗ gⱼₖ)` of a metric `g` given in
coordinates on `ℝⁿ`, with `gⁱˡ` the entries of the inverse matrix `(g x)⁻¹`. -/
noncomputable def coordChristoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ i l *
    (fderiv ℝ (fun y => g y l k) x (Pi.single j 1) + fderiv ℝ (fun y => g y l j) x (Pi.single k 1)
      - fderiv ℝ (fun y => g y j k) x (Pi.single l 1))

/-- The Riemann tensor `Rⁱⱼₖₗ = ∂ₖ Γⁱₗⱼ - ∂ₗ Γⁱₖⱼ + Γⁱₖₘ Γᵐₗⱼ - Γⁱₗₘ Γᵐₖⱼ` of a metric `g` given in
coordinates on `ℝⁿ`. -/
noncomputable def coordRiemann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  fderiv ℝ (fun y => coordChristoffel g y i l j) x (Pi.single k 1) -
    fderiv ℝ (fun y => coordChristoffel g y i k j) x (Pi.single l 1) +
    ∑ m, (coordChristoffel g x i k m * coordChristoffel g x m l j -
      coordChristoffel g x i l m * coordChristoffel g x m k j)

/-- The Kretschmann scalar `K = R_{ijkl} R^{ijkl} = g_{ip} g^{jq} g^{kr} g^{ls} R^i_{jkl} R^p_{qrs}`
of a metric `g` given in coordinates on `ℝⁿ`. -/
noncomputable def coordKretschmann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s,
    g x i p * (g x)⁻¹ j q * (g x)⁻¹ k r * (g x)⁻¹ l s * coordRiemann g x i j k l *
      coordRiemann g x p q r s

/-- The Kerr function `Σ = r ^ 2 + a ^ 2 * cos θ ^ 2`. -/
noncomputable def kerrSigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

/-- The Kerr function `Δ = r ^ 2 - 2 * M * r + a ^ 2`. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The Boyer–Lindquist chart of the Kerr metric: the open set of `x = (t, r, θ, φ)` with
`θ ∈ (0, π)`, `Σ ≠ 0` and `Δ ≠ 0`. The coordinate `φ` is taken in `ℝ`; the metric does not depend
on it, so it descends to `φ ∈ ℝ/2πℤ`. -/
def kerrChart (M a : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x 2 ∈ Ioo 0 π ∧ kerrSigma a (x 1) (x 2) ≠ 0 ∧ kerrDelta M a (x 1) ≠ 0}

/-- The components of the Kerr metric with mass `M` and rotation parameter `a` in Boyer–Lindquist
coordinates `x = (t, r, θ, φ)`, in units `G = c = 1` and signature `(-, +, +, +)`:
`g = -(1 - 2Mr/Σ) dt² - (4Mar sin²θ/Σ) dt dφ + (Σ/Δ) dr² + Σ dθ²
  + (r² + a² + 2Ma²r sin²θ/Σ) sin²θ dφ²`. -/
noncomputable def kerrMetric (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let S := kerrSigma a r θ
  let D := kerrDelta M a r
  !![-(1 - 2 * M * r / S), 0, 0, -(2 * M * a * r * sin θ ^ 2 / S);
     0, S / D, 0, 0;
     0, 0, S, 0;
     -(2 * M * a * r * sin θ ^ 2 / S), 0, 0, (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * sin θ ^ 2 / S) *
       sin θ ^ 2]

/-- The components of the Kerr metric in ingoing Kerr coordinates `y = (v, r, θ, φ̃)`:
`g = -(1 - 2Mr/Σ) (dv - a sin²θ dφ̃)² + 2 (dv - a sin²θ dφ̃) (dr - a sin²θ dφ̃)
  + Σ (dθ² + sin²θ dφ̃²)`. It is related to `kerrMetric` by `dv = dt + (r² + a²)/Δ dr` and
`dφ̃ = dφ + a/Δ dr`, and has no `1/Δ`. -/
noncomputable def kerrMetricIngoing (M a : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := y 1
  let θ := y 2
  let S := kerrSigma a r θ
  !![-(1 - 2 * M * r / S), 1, 0, -(2 * M * a * r * sin θ ^ 2 / S);
     1, 0, 0, -(a * sin θ ^ 2);
     0, 0, S, 0;
     -(2 * M * a * r * sin θ ^ 2 / S), -(a * sin θ ^ 2), 0,
       S * sin θ ^ 2 + a ^ 2 * sin θ ^ 4 + 2 * M * a ^ 2 * r * sin θ ^ 4 / S]

end

/-! ### Basic properties of `kerrSigma`, `kerrDelta`, `kerrChart`, and directional derivatives -/

private lemma vec4_apply_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_apply_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_apply_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_apply_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private lemma kerrSigma_nonneg (a r θ : ℝ) : 0 ≤ kerrSigma a r θ := by
  unfold kerrSigma; positivity

private lemma kerrSigma_pos_of_ne_zero {a r θ : ℝ} (h : kerrSigma a r θ ≠ 0) :
    0 < kerrSigma a r θ :=
  lt_of_le_of_ne (kerrSigma_nonneg a r θ) h.symm

private lemma isOpen_kerrChart (M a : ℝ) : IsOpen (kerrChart M a) := by
  have h1 : IsOpen {x : Fin 4 → ℝ | x 2 ∈ Ioo 0 π} :=
    isOpen_Ioo.preimage (continuous_apply 2)
  have h2 : IsOpen {x : Fin 4 → ℝ | kerrSigma a (x 1) (x 2) ≠ 0} :=
    isOpen_ne.preimage (by unfold kerrSigma; fun_prop)
  have h3 : IsOpen {x : Fin 4 → ℝ | kerrDelta M a (x 1) ≠ 0} :=
    isOpen_ne.preimage (by unfold kerrDelta; fun_prop)
  exact h1.inter (h2.inter h3)

private lemma isOpen_ingoingDomain (a : ℝ) :
    IsOpen {y : Fin 4 → ℝ | y 2 ∈ Ioo 0 π ∧ kerrSigma a (y 1) (y 2) ≠ 0} := by
  have h1 : IsOpen {y : Fin 4 → ℝ | y 2 ∈ Ioo 0 π} :=
    isOpen_Ioo.preimage (continuous_apply 2)
  have h2 : IsOpen {y : Fin 4 → ℝ | kerrSigma a (y 1) (y 2) ≠ 0} :=
    isOpen_ne.preimage (by unfold kerrSigma; fun_prop)
  exact h1.inter h2

private lemma fderiv_single_eq_of_hasDerivAt {F : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (k : Fin 4) {v : ℝ} (hF : DifferentiableAt ℝ F x)
    (hd : HasDerivAt (fun s : ℝ => F (x + s • Pi.single k 1)) v 0) :
    fderiv ℝ F x (Pi.single k 1) = v := by
  have hline : HasDerivAt (fun s : ℝ => x + s • Pi.single k (1 : ℝ)) (Pi.single k 1) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add x
    simpa using h1
  have hcomp : HasDerivAt (fun s : ℝ => F (x + s • Pi.single k 1))
      (fderiv ℝ F x (Pi.single k 1)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hcomp.unique hd

private lemma fderiv_single_eq_zero_of_const {F : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (k : Fin 4) (hconst : ∀ s : ℝ, F (x + s • Pi.single k 1) = F x) :
    fderiv ℝ F x (Pi.single k 1) = 0 := by
  by_cases hF : DifferentiableAt ℝ F x
  · refine fderiv_single_eq_of_hasDerivAt k hF ?_
    have hfn : (fun s : ℝ => F (x + s • Pi.single k 1)) = fun _ => F x := funext hconst
    rw [hfn]
    exact hasDerivAt_const 0 (F x)
  · simp [fderiv_zero_of_not_differentiableAt hF]

private lemma contDiffOn_kerrMetric (M a : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => kerrMetric M a x i j) (kerrChart M a) := by
  have hS : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) (kerrChart M a) := by
    unfold kerrSigma; fun_prop
  have hD : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ => kerrDelta M a (x 1)) (kerrChart M a) := by
    unfold kerrDelta; fun_prop
  have hSne : ∀ x ∈ kerrChart M a, kerrSigma a (x 1) (x 2) ≠ 0 := fun _ hx => hx.2.1
  have hDne : ∀ x ∈ kerrChart M a, kerrDelta M a (x 1) ≠ 0 := fun _ hx => hx.2.2
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ => x 1) (kerrChart M a) := by fun_prop
  have hsin : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ => sin (x 2)) (kerrChart M a) := by fun_prop
  fin_cases i <;> fin_cases j <;>
    simp only [kerrMetric, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one]
  · exact ((contDiffOn_const.sub (((contDiffOn_const.mul hx1).div hS hSne)))).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((((contDiffOn_const.mul hx1).mul (hsin.pow 2)).div hS hSne)).neg
  · exact contDiffOn_const
  · exact hS.div hD hDne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hS
  · exact contDiffOn_const
  · exact ((((contDiffOn_const.mul hx1).mul (hsin.pow 2)).div hS hSne)).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((((hx1.pow 2).add contDiffOn_const).add
      (((contDiffOn_const.mul hx1).mul (hsin.pow 2)).div hS hSne)).mul (hsin.pow 2))

private lemma contDiffOn_kerrMetricIngoing (M a : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => kerrMetricIngoing M a y i j)
      {y | y 2 ∈ Ioo 0 π ∧ kerrSigma a (y 1) (y 2) ≠ 0} := by
  let U := {y : Fin 4 → ℝ | y 2 ∈ Ioo 0 π ∧ kerrSigma a (y 1) (y 2) ≠ 0}
  have hS : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => kerrSigma a (y 1) (y 2)) U := by
    unfold kerrSigma; fun_prop
  have hSne : ∀ y ∈ U, kerrSigma a (y 1) (y 2) ≠ 0 := fun _ hy => hy.2
  have hy1 : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => y 1) U := by fun_prop
  have hsin : ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => sin (y 2)) U := by fun_prop
  fin_cases i <;> fin_cases j <;>
    simp only [kerrMetricIngoing, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one]
  · exact ((contDiffOn_const.sub (((contDiffOn_const.mul hy1).div hS hSne)))).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((((contDiffOn_const.mul hy1).mul (hsin.pow 2)).div hS hSne)).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (contDiffOn_const.mul (hsin.pow 2)).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hS
  · exact contDiffOn_const
  · exact ((((contDiffOn_const.mul hy1).mul (hsin.pow 2)).div hS hSne)).neg
  · exact (contDiffOn_const.mul (hsin.pow 2)).neg
  · exact contDiffOn_const
  · exact (((hS.mul (hsin.pow 2)).add (contDiffOn_const.mul (hsin.pow 4))).add
      (((contDiffOn_const.mul hy1).mul (hsin.pow 4)).div hS hSne))

/-! ### Ingoing Kerr Lorentzian signature and pullback to Boyer–Lindquist -/

private lemma kerrMetricIngoing_pullback (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    {y : Fin 4 → ℝ} (hy1 : y 1 = x 1) (hy2 : y 2 = x 2) :
    let D := kerrDelta M a (x 1)
    let Jac : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, (x 1 ^ 2 + a ^ 2) / D, 0, 0;
         0, 1, 0, 0;
         0, 0, 1, 0;
         0, a / D, 0, 1]
    Jacᵀ * kerrMetricIngoing M a y * Jac = kerrMetric M a x := by
  intro D Jac
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.2.1
  have hD : D ≠ 0 := hx.2.2
  have hD' : kerrDelta M a (x 1) ≠ 0 := hx.2.2
  have hcos2 : cos (x 2) ^ 2 = 1 - sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jac, kerrMetricIngoing, kerrMetric, hy1, hy2, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals
    field_simp [hS, hD, hD']
    try dsimp only [D]
    simp only [kerrSigma, kerrDelta, hcos2]
    ring

private lemma isLorentzian_kerrMetricIngoing (M a : ℝ) {y : Fin 4 → ℝ}
    (hθ : y 2 ∈ Ioo 0 π) (hS : kerrSigma a (y 1) (y 2) ≠ 0) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧
      Pᵀ * kerrMetricIngoing M a y * P = diagonal ![-1, 1, 1, 1] := by
  let r := y 1
  let θ := y 2
  let S := kerrSigma a r θ
  have hS_pos : 0 < S := kerrSigma_pos_of_ne_zero hS
  have hsin_pos : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let α : ℝ := -(1 - 2 * M * r / S)
  let s : ℝ := sin θ
  let rS : ℝ := √S
  have hrS_pos : 0 < rS := Real.sqrt_pos.mpr hS_pos
  -- P = L * Q where L removes the a sin²θ shear and Q diagonalizes !![α, 1; 1, 0] ⊕ diag(S, S s²)
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 1, 0, a * s ^ 2 / (rS * s);
       -(α + 1) / 2, (1 - α) / 2, 0, a * s ^ 2 / (rS * s);
       0, 0, 1 / rS, 0;
       0, 0, 0, 1 / (rS * s)]
  -- Explicit inverse P⁻¹ showing IsUnit P
  let Pinv : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(1 - α) / 2, -1, 0, a * s ^ 2 * (1 + α) / 2;
       (α + 1) / 2, 1, 0, -a * s ^ 2 * (3 + α) / 2;
       0, 0, rS, 0;
       0, 0, 0, rS * s]
  have hs_ne : s ≠ 0 := hsin_pos.ne'
  have hsin_ne : sin (y 2) ≠ 0 := hsin_pos.ne'
  have hP_mul : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals
      field_simp [hrS_pos.ne', hs_ne]
      first | done | ring
  have hPinv_mul : Pinv * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals
      field_simp [hrS_pos.ne', hs_ne]
      first | done | ring
  refine ⟨P, ⟨⟨P, Pinv, hP_mul, hPinv_mul⟩, rfl⟩, ?_⟩
  have hrS_sq : rS ^ 2 = kerrSigma a (y 1) (y 2) := Real.sq_sqrt hS_pos.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, kerrMetricIngoing, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals
    try simp only [α, s, S, r, θ]
    field_simp [hS, hrS_pos.ne', hsin_ne]
    try simp only [hrS_sq]
    first | done | ring

private lemma isLorentzian_kerrMetric (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧
      Pᵀ * kerrMetric M a x * P = diagonal ![-1, 1, 1, 1] := by
  obtain ⟨P₀, hP₀_unit, hP₀_eq⟩ := isLorentzian_kerrMetricIngoing M a hx.1 hx.2.1
  let D := kerrDelta M a (x 1)
  let Jac : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, (x 1 ^ 2 + a ^ 2) / D, 0, 0;
       0, 1, 0, 0;
       0, 0, 1, 0;
       0, a / D, 0, 1]
  let JacInv : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, -((x 1 ^ 2 + a ^ 2) / D), 0, 0;
       0, 1, 0, 0;
       0, 0, 1, 0;
       0, -(a / D), 0, 1]
  have hJ1 : Jac * JacInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Jac, JacInv, Matrix.mul_apply, Fin.sum_univ_four]
  have hJ2 : JacInv * Jac = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Jac, JacInv, Matrix.mul_apply, Fin.sum_univ_four]
  have hJac_unit : IsUnit Jac := ⟨⟨Jac, JacInv, hJ1, hJ2⟩, rfl⟩
  have hJacInv_unit : IsUnit JacInv := ⟨⟨JacInv, Jac, hJ2, hJ1⟩, rfl⟩
  have hpull : Jacᵀ * kerrMetricIngoing M a x * Jac = kerrMetric M a x :=
    kerrMetricIngoing_pullback M a hx rfl rfl
  refine ⟨JacInv * P₀, hJacInv_unit.mul hP₀_unit, ?_⟩
  calc
    (JacInv * P₀)ᵀ * kerrMetric M a x * (JacInv * P₀)
        = P₀ᵀ * (JacInvᵀ * (Jacᵀ * kerrMetricIngoing M a x * Jac) * JacInv) * P₀ := by
          rw [← hpull, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = P₀ᵀ * ((Jac * JacInv)ᵀ * kerrMetricIngoing M a x * (Jac * JacInv)) * P₀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = P₀ᵀ * kerrMetricIngoing M a x * P₀ := by
          rw [hJ1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = diagonal ![-1, 1, 1, 1] := hP₀_eq

/-! ### Explicit inverse of `kerrMetric` on `kerrChart` -/

private noncomputable def kerrMetricInv (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let S := kerrSigma a r θ
  let D := kerrDelta M a r
  let g00 := -(1 - 2 * M * r / S)
  let g03 := -(2 * M * a * r * sin θ ^ 2 / S)
  let g33 := (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * sin θ ^ 2 / S) * sin θ ^ 2
  !![-g33 / (D * sin θ ^ 2), 0, 0, g03 / (D * sin θ ^ 2);
     0, D / S, 0, 0;
     0, 0, 1 / S, 0;
     g03 / (D * sin θ ^ 2), 0, 0, -g00 / (D * sin θ ^ 2)]

private lemma kerrMetric_mul_inv (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a) :
    kerrMetric M a x * kerrMetricInv M a x = 1 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.2.1
  have hD : kerrDelta M a (x 1) ≠ 0 := hx.2.2
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  have htrig := Real.sin_sq_add_cos_sq (x 2)
  have hsin2 : sin (x 2) ^ 2 = 1 - cos (x 2) ^ 2 := by linarith [htrig]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrMetric, kerrMetricInv, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals
    field_simp [hS, hD, hsin]
    first | done | (simp only [kerrSigma, kerrDelta, hsin2]; ring)

private lemma kerrMetric_inv_eq (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a) :
    (kerrMetric M a x)⁻¹ = kerrMetricInv M a x :=
  Matrix.inv_eq_right_inv (kerrMetric_mul_inv M a hx)

/-! ### Factorization of `coordKretschmann` -/

private lemma coordKretschmann_eq_sum_down_up {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    coordKretschmann g x =
      ∑ i, ∑ j, ∑ k, ∑ l,
        coordRiemann g x i j k l *
          (∑ p, g x i p *
            (∑ q, ∑ r, ∑ s, (g x)⁻¹ j q * (g x)⁻¹ k r * (g x)⁻¹ l s *
              coordRiemann g x p q r s)) := by
  unfold coordKretschmann
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-! ### Schwarzschild (`a = 0`) Christoffel, Riemann, and Kretschmann scalar -/

private noncomputable def schwGamma (M : ℝ) (x : Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  let r := x 1
  let θ := x 2
  match i, j, k with
  | 0, 0, 1 | 0, 1, 0 => M / (r * (r - 2 * M))
  | 1, 0, 0 => M * (r - 2 * M) / r ^ 3
  | 1, 1, 1 => -M / (r * (r - 2 * M))
  | 1, 2, 2 => -(r - 2 * M)
  | 1, 3, 3 => -(r - 2 * M) * sin θ ^ 2
  | 2, 1, 2 | 2, 2, 1 => 1 / r
  | 2, 3, 3 => -sin θ * cos θ
  | 3, 1, 3 | 3, 3, 1 => 1 / r
  | 3, 2, 3 | 3, 3, 2 => cos θ / sin θ
  | _, _, _ => 0

/-- Helper for `∂_r g` of the Kerr metric at arbitrary `x ∈ kerrChart M a`. -/
private noncomputable def kerrDrG (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let S := kerrSigma a r θ
  let D := kerrDelta M a r
  let s2 := sin θ ^ 2
  let c2 := cos θ ^ 2
  !![2 * M * (a ^ 2 * c2 - r ^ 2) / S ^ 2, 0, 0,
       -2 * M * a * s2 * (a ^ 2 * c2 - r ^ 2) / S ^ 2;
     0, (2 * r * D - S * (2 * r - 2 * M)) / D ^ 2, 0, 0;
     0, 0, 2 * r, 0;
     -2 * M * a * s2 * (a ^ 2 * c2 - r ^ 2) / S ^ 2, 0, 0,
       (2 * r + 2 * M * a ^ 2 * s2 * (a ^ 2 * c2 - r ^ 2) / S ^ 2) * s2]

/-- Helper for `(∂_θ g) / (cos θ * sin θ)` of the Kerr metric at arbitrary `x ∈ kerrChart M a`. -/
private noncomputable def kerrHMat (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let S := kerrSigma a r θ
  let D := kerrDelta M a r
  let s2 := sin θ ^ 2
  !![4 * M * r * a ^ 2 / S ^ 2, 0, 0,
       -4 * M * a * r * (r ^ 2 + a ^ 2) / S ^ 2;
     0, -2 * a ^ 2 / D, 0, 0;
     0, 0, -2 * a ^ 2, 0;
     -4 * M * a * r * (r ^ 2 + a ^ 2) / S ^ 2, 0, 0,
       2 * (r ^ 2 + a ^ 2) + 4 * M * a ^ 2 * r * s2 * (2 * S + a ^ 2 * s2) / S ^ 2]

private lemma kerr_fderiv_metric_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    (l k : Fin 4) :
    fderiv ℝ (fun y => kerrMetric M a y l k) x (Pi.single 1 1) = kerrDrG M a x l k := by
  have hDiff : DifferentiableAt ℝ (fun y => kerrMetric M a y l k) x :=
    ((contDiffOn_kerrMetric M a l k).differentiableOn (by simp)).differentiableAt
      ((isOpen_kerrChart M a).mem_nhds hx)
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.2.1
  have hD : kerrDelta M a (x 1) ≠ 0 := hx.2.2
  have hline1 : ∀ s : ℝ, x + s • Pi.single 1 (1 : ℝ) = ![x 0, x 1 + s, x 2, x 3] := by
    intro s; ext u; fin_cases u <;> simp
  refine fderiv_single_eq_of_hasDerivAt 1 hDiff ?_
  simp_rw [hline1]
  have hr : HasDerivAt (fun s : ℝ => x 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hSd : HasDerivAt (fun s : ℝ => kerrSigma a (x 1 + s) (x 2)) (2 * x 1) 0 := by
    unfold kerrSigma
    convert (hr.pow 2).add_const (a ^ 2 * cos (x 2) ^ 2) using 1
    simp
  have hDd : HasDerivAt (fun s : ℝ => kerrDelta M a (x 1 + s)) (2 * x 1 - 2 * M) 0 := by
    unfold kerrDelta
    convert ((hr.pow 2).sub (hr.const_mul (2 * M))).add_const (a ^ 2) using 1
    simp
  have hS0 : kerrSigma a (x 1 + 0) (x 2) ≠ 0 := by simpa using hS
  have hD0 : kerrDelta M a (x 1 + 0) ≠ 0 := by simpa using hD
  rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [kerrMetric, kerrDrG, Matrix.of_apply, vec4_apply_0, vec4_apply_1, vec4_apply_2,
      vec4_apply_3]
  · have hq := (((hr.const_mul (2 * M)).div hSd hS0).const_sub 1).neg
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp only [Pi.neg_apply, Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hS]; simp only [kerrSigma]; ring
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · have hq := (((hr.const_mul (2 * M * a)).mul_const (sin (x 2) ^ 2)).div hSd hS0).neg
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hS]; simp only [kerrSigma]; ring
  · exact hasDerivAt_const 0 _
  · have hq := hSd.div hDd hD0
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · exact hSd
  · exact hasDerivAt_const 0 _
  · have hq := (((hr.const_mul (2 * M * a)).mul_const (sin (x 2) ^ 2)).div hSd hS0).neg
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hS]; simp only [kerrSigma]; ring
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · have hq := (((hr.pow 2).add_const (a ^ 2)).add
      (((hr.const_mul (2 * M * a ^ 2)).mul_const (sin (x 2) ^ 2)).div hSd hS0)).mul_const
      (sin (x 2) ^ 2)
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hS]; simp only [kerrSigma]; ring

private lemma kerr_fderiv_metric_theta (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    (l k : Fin 4) :
    fderiv ℝ (fun y => kerrMetric M a y l k) x (Pi.single 2 1) =
      cos (x 2) * sin (x 2) * kerrHMat M a x l k := by
  have hDiff : DifferentiableAt ℝ (fun y => kerrMetric M a y l k) x :=
    ((contDiffOn_kerrMetric M a l k).differentiableOn (by simp)).differentiableAt
      ((isOpen_kerrChart M a).mem_nhds hx)
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.2.1
  have hD : kerrDelta M a (x 1) ≠ 0 := hx.2.2
  have hsin2_eq : sin (x 2) ^ 2 = 1 - cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hline2 : ∀ s : ℝ, x + s • Pi.single 2 (1 : ℝ) = ![x 0, x 1, x 2 + s, x 3] := by
    intro s; ext u; fin_cases u <;> simp
  refine fderiv_single_eq_of_hasDerivAt 2 hDiff ?_
  simp_rw [hline2]
  have hθ : HasDerivAt (fun s : ℝ => x 2 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
  have hsin2 : HasDerivAt (fun s : ℝ => sin (x 2 + s) ^ 2) (2 * sin (x 2) * cos (x 2)) 0 := by
    convert (hθ.sin).pow 2 using 1; simp
  have hSd : HasDerivAt (fun s : ℝ => kerrSigma a (x 1) (x 2 + s))
      (-2 * a ^ 2 * cos (x 2) * sin (x 2)) 0 := by
    unfold kerrSigma
    convert (((hθ.cos).pow 2).const_mul (a ^ 2)).const_add (x 1 ^ 2) using 1
    simp; ring
  have hS0 : kerrSigma a (x 1) (x 2 + 0) ≠ 0 := by simpa using hS
  rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [kerrMetric, kerrHMat, Matrix.of_apply, vec4_apply_0, vec4_apply_1, vec4_apply_2,
      vec4_apply_3, mul_zero]
  · have hq := (((hasDerivAt_const (0 : ℝ) (2 * M * x 1)).div hSd hS0).const_sub 1).neg
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp only [Pi.neg_apply, Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hS]; ring
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · have hq := ((hsin2.const_mul (2 * M * a * x 1)).div hSd hS0).neg
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hS]; simp only [kerrSigma, hsin2_eq]; ring
  · exact hasDerivAt_const 0 _
  · have hq := hSd.div_const (kerrDelta M a (x 1))
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by rfl)).congr_deriv ?_
    ring
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · refine hSd.congr_deriv ?_; ring
  · exact hasDerivAt_const 0 _
  · have hq := ((hsin2.const_mul (2 * M * a * x 1)).div hSd hS0).neg
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hS]; simp only [kerrSigma, hsin2_eq]; ring
  · exact hasDerivAt_const 0 _
  · exact hasDerivAt_const 0 _
  · have hq := (((hsin2.const_mul (2 * M * a ^ 2 * x 1)).div hSd hS0).const_add
      (x 1 ^ 2 + a ^ 2)).mul hsin2
    refine (hq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp only [Pi.div_apply, Pi.mul_apply])).congr_deriv
      ?_
    simp only [Pi.div_apply, add_zero]; field_simp [hS]; ring

private lemma schw_fderiv_metric (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (l k j : Fin 4) :
    let r := x 1
    let θ := x 2
    fderiv ℝ (fun y => kerrMetric M 0 y l k) x (Pi.single j 1) =
      match j, l, k with
      | 1, 0, 0 => -2 * M / r ^ 2
      | 1, 1, 1 => -2 * M / (r - 2 * M) ^ 2
      | 1, 2, 2 => 2 * r
      | 1, 3, 3 => 2 * r * sin θ ^ 2
      | 2, 3, 3 => 2 * r ^ 2 * sin θ * cos θ
      | _, _, _ => 0 := by
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1; simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS; exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  fin_cases j
  · exact fderiv_single_eq_zero_of_const 0 fun s => by simp [kerrMetric]
  · change fderiv ℝ (fun y => kerrMetric M 0 y l k) x (Pi.single 1 1) = _
    rw [kerr_fderiv_metric_r M 0 hx l k]
    fin_cases l <;> fin_cases k <;> simp [kerrDrG, kerrSigma, kerrDelta]
    all_goals field_simp [hr, hrm]; first | done | ring
  · change fderiv ℝ (fun y => kerrMetric M 0 y l k) x (Pi.single 2 1) = _
    rw [kerr_fderiv_metric_theta M 0 hx l k]
    fin_cases l <;> fin_cases k <;> simp [kerrHMat, kerrSigma, kerrDelta]
    ring
  · exact fderiv_single_eq_zero_of_const 3 fun s => by simp [kerrMetric]

private lemma schw_christoffel_eq (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (i j k : Fin 4) :
    coordChristoffel (kerrMetric M 0) x i j k = schwGamma M x i j k := by
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1; simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS; exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  unfold coordChristoffel
  rw [kerrMetric_inv_eq M 0 hx, Fin.sum_univ_four]
  simp only [schw_fderiv_metric M hx]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [kerrMetricInv, schwGamma, kerrSigma, kerrDelta]
  all_goals
    field_simp [hr, hrm, hsin]
    first | done | ring

private lemma schw_fderiv_gamma (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (i j k m : Fin 4) :
    let r := x 1
    let θ := x 2
    fderiv ℝ (fun y => coordChristoffel (kerrMetric M 0) y i j k) x (Pi.single m 1) =
      match m, i, j, k with
      | 1, 0, 0, 1 | 1, 0, 1, 0 => -2 * M * (r - M) / (r ^ 2 * (r - 2 * M) ^ 2)
      | 1, 1, 0, 0 => M * (6 * M - 2 * r) / r ^ 4
      | 1, 1, 1, 1 => 2 * M * (r - M) / (r ^ 2 * (r - 2 * M) ^ 2)
      | 1, 1, 2, 2 => -1
      | 1, 1, 3, 3 => -sin θ ^ 2
      | 1, 2, 1, 2 | 1, 2, 2, 1 => -1 / r ^ 2
      | 1, 3, 1, 3 | 1, 3, 3, 1 => -1 / r ^ 2
      | 2, 1, 3, 3 => -2 * (r - 2 * M) * sin θ * cos θ
      | 2, 2, 3, 3 => sin θ ^ 2 - cos θ ^ 2
      | 2, 3, 2, 3 | 2, 3, 3, 2 => -1 / sin θ ^ 2
      | _, _, _, _ => 0 := by
  have hev : (fun y => coordChristoffel (kerrMetric M 0) y i j k) =ᶠ[𝓝 x]
      (fun y => schwGamma M y i j k) :=
    Filter.eventually_of_mem ((isOpen_kerrChart M 0).mem_nhds hx)
      fun y hy => schw_christoffel_eq M hy i j k
  rw [hev.fderiv_eq]
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1
    simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS
    exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  have hDiff : DifferentiableAt ℝ (fun y => schwGamma M y i j k) x := by
    unfold schwGamma
    split <;> fun_prop (disch := simp [hr, hrm])
  have hline1 : ∀ s : ℝ, x + s • Pi.single 1 (1 : ℝ) = ![x 0, x 1 + s, x 2, x 3] := by
    intro s; ext u; fin_cases u <;> simp
  have hline2 : ∀ s : ℝ, x + s • Pi.single 2 (1 : ℝ) = ![x 0, x 1, x 2 + s, x 3] := by
    intro s; ext u; fin_cases u <;> simp
  rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · exact fderiv_single_eq_zero_of_const 0 fun s => by
      unfold schwGamma; split <;> simp
  · refine fderiv_single_eq_of_hasDerivAt 1 hDiff ?_
    simp_rw [hline1]
    have h1 : HasDerivAt (fun s : ℝ => x 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    unfold schwGamma
    split
    · have hd := (hasDerivAt_const (0 : ℝ) M).div (h1.mul (h1.sub_const (2 * M)))
        (by simpa using mul_ne_zero hr hrm)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply, Pi.mul_apply])).congr_deriv ?_
      simp only [Pi.mul_apply, add_zero]; field_simp [hr, hrm]; ring
    · have hd := (hasDerivAt_const (0 : ℝ) M).div (h1.mul (h1.sub_const (2 * M)))
        (by simpa using mul_ne_zero hr hrm)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply, Pi.mul_apply])).congr_deriv ?_
      simp only [Pi.mul_apply, add_zero]; field_simp [hr, hrm]; ring
    · have hd := ((h1.sub_const (2 * M)).const_mul M).div (h1.pow 3)
        (by simpa using pow_ne_zero 3 hr)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
      simp only [Pi.pow_apply, add_zero]; field_simp [hr]; ring
    · have hd := (hasDerivAt_const (0 : ℝ) (-M)).div (h1.mul (h1.sub_const (2 * M)))
        (by simpa using mul_ne_zero hr hrm)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply, Pi.mul_apply])).congr_deriv ?_
      simp only [Pi.mul_apply, add_zero]; field_simp [hr, hrm]; ring
    · have hd := (h1.sub_const (2 * M)).const_mul (-1)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by
          simp only [vec4_apply_1]; ring)).congr_deriv ?_
      simp
    · have hd := ((h1.sub_const (2 * M)).const_mul (-1)).mul_const (sin (x 2) ^ 2)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by
          simp only [vec4_apply_1, vec4_apply_2]; ring)).congr_deriv ?_
      simp
    · have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (by simpa using hr)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
      simp only [add_zero]; field_simp [hr]; ring
    · have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (by simpa using hr)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
      simp only [add_zero]; field_simp [hr]; ring
    · simpa using hasDerivAt_const (0 : ℝ) (-(sin (x 2) * cos (x 2)))
    · have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (by simpa using hr)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
      simp only [add_zero]; field_simp [hr]; ring
    · have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (by simpa using hr)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
      simp only [add_zero]; field_simp [hr]; ring
    · simpa using hasDerivAt_const (0 : ℝ) (cos (x 2) / sin (x 2))
    · simpa using hasDerivAt_const (0 : ℝ) (cos (x 2) / sin (x 2))
    · split <;> first | exact hasDerivAt_const 0 0 | contradiction
  · refine fderiv_single_eq_of_hasDerivAt 2 hDiff ?_
    simp_rw [hline2]
    have h2 : HasDerivAt (fun s : ℝ => x 2 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    unfold schwGamma
    split
    · simpa using hasDerivAt_const (0 : ℝ) (M / (x 1 * (x 1 - 2 * M)))
    · simpa using hasDerivAt_const (0 : ℝ) (M / (x 1 * (x 1 - 2 * M)))
    · simpa using hasDerivAt_const (0 : ℝ) (M * (x 1 - 2 * M) / x 1 ^ 3)
    · simpa using hasDerivAt_const (0 : ℝ) (-M / (x 1 * (x 1 - 2 * M)))
    · simpa using hasDerivAt_const (0 : ℝ) (-(x 1 - 2 * M))
    · refine ((((h2.sin).pow 2).const_mul (-(x 1 - 2 * M))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp)).congr_deriv ?_; simp; ring
    · simpa using hasDerivAt_const (0 : ℝ) (1 / x 1)
    · simpa using hasDerivAt_const (0 : ℝ) (1 / x 1)
    · refine (((h2.sin).neg.mul h2.cos).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp)).congr_deriv ?_; simp; ring
    · simpa using hasDerivAt_const (0 : ℝ) (1 / x 1)
    · simpa using hasDerivAt_const (0 : ℝ) (1 / x 1)
    · have hd := h2.cos.div h2.sin (by simpa using hsin)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
      simp only [add_zero]
      have htrig := Real.sin_sq_add_cos_sq (x 2)
      field_simp [hsin]
      linear_combination -htrig
    · have hd := h2.cos.div h2.sin (by simpa using hsin)
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
      simp only [add_zero]
      have htrig := Real.sin_sq_add_cos_sq (x 2)
      field_simp [hsin]
      linear_combination -htrig
    · split <;> first | exact hasDerivAt_const 0 0 | contradiction
  · exact fderiv_single_eq_zero_of_const 3 fun s => by
      unfold schwGamma; split <;> simp

private noncomputable def schwRiemann (M : ℝ) (x : Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  let r := x 1
  let θ := x 2
  let rm := r - 2 * M
  match i.val, j.val, k.val, l.val with
  | 0, 1, 0, 1 => 2 * M / (r ^ 2 * rm)
  | 0, 1, 1, 0 => -2 * M / (r ^ 2 * rm)
  | 0, 2, 0, 2 => -M / r
  | 0, 2, 2, 0 => M / r
  | 0, 3, 0, 3 => -M * sin θ ^ 2 / r
  | 0, 3, 3, 0 => M * sin θ ^ 2 / r
  | 1, 0, 0, 1 => 2 * M * rm / r ^ 4
  | 1, 0, 1, 0 => -2 * M * rm / r ^ 4
  | 1, 2, 1, 2 => -M / r
  | 1, 2, 2, 1 => M / r
  | 1, 3, 1, 3 => -M * sin θ ^ 2 / r
  | 1, 3, 3, 1 => M * sin θ ^ 2 / r
  | 2, 0, 0, 2 => -M * rm / r ^ 4
  | 2, 0, 2, 0 => M * rm / r ^ 4
  | 2, 1, 1, 2 => M / (r ^ 2 * rm)
  | 2, 1, 2, 1 => -M / (r ^ 2 * rm)
  | 2, 3, 2, 3 => 2 * M * sin θ ^ 2 / r
  | 2, 3, 3, 2 => -2 * M * sin θ ^ 2 / r
  | 3, 0, 0, 3 => -M * rm / r ^ 4
  | 3, 0, 3, 0 => M * rm / r ^ 4
  | 3, 1, 1, 3 => M / (r ^ 2 * rm)
  | 3, 1, 3, 1 => -M / (r ^ 2 * rm)
  | 3, 2, 2, 3 => -2 * M / r
  | 3, 2, 3, 2 => 2 * M / r
  | _, _, _, _ => 0

set_option maxHeartbeats 800000 in
-- 64-case coordinate Riemann tensor verification requires extra heartbeats
private lemma schw_riemann_eq_0 (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (j k l : Fin 4) :
    coordRiemann (kerrMetric M 0) x 0 j k l = schwRiemann M x 0 j k l := by
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1; simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS; exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  have hrm' : -(M * 2) + x 1 ≠ 0 := by intro h0; apply hrm; linarith
  have hi : (-(M * 2) + x 1)⁻¹ * (-(M * 2) + x 1) = 1 := inv_mul_cancel₀ hrm'
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
      schwGamma, schwRiemann]
  all_goals field_simp [hr, hrm, hsin]
  all_goals first | ring1 | (apply mul_right_cancel₀ hrm'; grind)

set_option maxHeartbeats 1600000 in
-- 64-case coordinate Riemann tensor verification requires extra heartbeats
private lemma schw_riemann_eq_1 (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (j k l : Fin 4) :
    coordRiemann (kerrMetric M 0) x 1 j k l = schwRiemann M x 1 j k l := by
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1; simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS; exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  have hrm' : -(M * 2) + x 1 ≠ 0 := by intro h0; apply hrm; linarith
  have hrm'' : x 1 - M * 2 ≠ 0 := by intro h0; apply hrm; linarith
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hrm', hrm'', hsin]
    all_goals ring1
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hrm', hrm'', hsin]
    all_goals ring1
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hrm', hrm'', hsin]
    all_goals ring1

set_option maxHeartbeats 1600000 in
-- 64-case coordinate Riemann tensor verification requires extra heartbeats
private lemma schw_riemann_eq_2 (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (j k l : Fin 4) :
    coordRiemann (kerrMetric M 0) x 2 j k l = schwRiemann M x 2 j k l := by
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1; simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS; exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  have hcos2 : cos (x 2) ^ 2 = 1 - sin (x 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 2)]
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hsin]
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hsin]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hsin]
    all_goals try simp only [hcos2]
    all_goals ring

set_option maxHeartbeats 1600000 in
-- 64-case coordinate Riemann tensor verification requires extra heartbeats
private lemma schw_riemann_eq_3 (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (j k l : Fin 4) :
    coordRiemann (kerrMetric M 0) x 3 j k l = schwRiemann M x 3 j k l := by
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1; simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS; exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  have hcos2 : cos (x 2) ^ 2 = 1 - sin (x 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 2)]
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hsin]
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hsin]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals field_simp [hr, hrm, hsin]
    all_goals try simp only [hcos2]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [coordRiemann, schw_fderiv_gamma M hx, schw_christoffel_eq M hx, Fin.sum_univ_four,
        schwGamma, schwRiemann]
    all_goals ring

private lemma schw_riemann_eq (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0)
    (i j k l : Fin 4) :
    coordRiemann (kerrMetric M 0) x i j k l = schwRiemann M x i j k l := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact schw_riemann_eq_0 M hx j k l
  · exact schw_riemann_eq_1 M hx j k l
  · exact schw_riemann_eq_2 M hx j k l
  · exact schw_riemann_eq_3 M hx j k l

set_option maxHeartbeats 1600000 in
-- Summing 4^4 Schwarzschild Kretschmann terms requires extra heartbeats
private lemma schw_kretschmann_eq (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M 0) :
    coordKretschmann (kerrMetric M 0) x = 48 * M ^ 2 / x 1 ^ 6 := by
  have hr : x 1 ≠ 0 := by
    have hS := hx.2.1; simp only [kerrSigma, zero_pow two_ne_zero, zero_mul, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff] at hS; exact hS
  have hrm : x 1 - 2 * M ≠ 0 := by
    have hD := hx.2.2; simp only [kerrDelta, zero_pow two_ne_zero, add_zero] at hD
    intro h0; apply hD; linear_combination x 1 * h0
  have hsin : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  -- Since g and g⁻¹ are diagonal for a = 0, collapse the 8-fold sum to a 4-fold sum
  have hdiag_g : ∀ i p : Fin 4, i ≠ p → kerrMetric M 0 x i p = 0 := by
    intro i p hip
    fin_cases i <;> fin_cases p <;> simp_all [kerrMetric]
  have hdiag_gi : ∀ i p : Fin 4, i ≠ p → (kerrMetric M 0 x)⁻¹ i p = 0 := by
    intro i p hip
    rw [kerrMetric_inv_eq M 0 hx]
    fin_cases i <;> fin_cases p <;> simp_all [kerrMetricInv]
  have hK_diag : coordKretschmann (kerrMetric M 0) x =
      ∑ i, ∑ j, ∑ k, ∑ l,
        kerrMetric M 0 x i i * (kerrMetric M 0 x)⁻¹ j j *
          (kerrMetric M 0 x)⁻¹ k k * (kerrMetric M 0 x)⁻¹ l l *
          schwRiemann M x i j k l ^ 2 := by
    rw [coordKretschmann_eq_sum_down_up]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single i (fun p _ hp => by rw [hdiag_g i p hp.symm, zero_mul]) (by simp),
      Finset.sum_eq_single j (fun q _ hq => by
        simp [hdiag_gi j q hq.symm]) (by simp),
      Finset.sum_eq_single k (fun r _ hr' => by
        simp [hdiag_gi k r hr'.symm]) (by simp),
      Finset.sum_eq_single l (fun s _ hs => by
        simp [hdiag_gi l s hs.symm]) (by simp),
      schw_riemann_eq M hx]
    ring
  rw [hK_diag, kerrMetric_inv_eq M 0 hx]
  let term : Fin 4 → ℝ := fun i =>
    ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      kerrMetric M 0 x i i * kerrMetricInv M 0 x j j *
        kerrMetricInv M 0 x k k * kerrMetricInv M 0 x l l *
        schwRiemann M x i j k l ^ 2
  change ∑ i : Fin 4, term i = 48 * M ^ 2 / x 1 ^ 6
  rw [Fin.sum_univ_four]
  have h0 : term 0 = 12 * M ^ 2 / x 1 ^ 6 := by
    simp [term, Fin.sum_univ_four, schwRiemann]
    simp only [kerrMetric, kerrMetricInv, kerrSigma, kerrDelta, Matrix.of_apply,
      vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3,
      zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
    field_simp [hr, hrm, hsin]; ring
  have h1 : term 1 = 12 * M ^ 2 / x 1 ^ 6 := by
    simp [term, Fin.sum_univ_four, schwRiemann]
    simp only [kerrMetric, kerrMetricInv, kerrSigma, kerrDelta, Matrix.of_apply,
      vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3,
      zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
    field_simp [hr, hrm, hsin]; ring
  have h2 : term 2 = 12 * M ^ 2 / x 1 ^ 6 := by
    simp [term, Fin.sum_univ_four, schwRiemann]
    simp only [kerrMetric, kerrMetricInv, kerrSigma, kerrDelta, Matrix.of_apply,
      vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3,
      zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
    field_simp [hr, hrm, hsin]; ring
  have h3 : term 3 = 12 * M ^ 2 / x 1 ^ 6 := by
    simp [term, Fin.sum_univ_four, schwRiemann]
    simp only [kerrMetric, kerrMetricInv, kerrSigma, kerrDelta, Matrix.of_apply,
      vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3,
      zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
    field_simp [hr, hrm, hsin]; ring
  rw [h0, h1, h2, h3]; ring

/-! ### Kerr equatorial (`θ = π / 2`) Kretschmann scalar `48 M² / r⁶` -/

private noncomputable def kerrEqGamma (M a r : ℝ) (i j k : Fin 4) : ℝ :=
  let D := kerrDelta M a r
  match i, j, k with
  | 0, 0, 1 | 0, 1, 0 => M * (r ^ 2 + a ^ 2) / (r ^ 2 * D)
  | 0, 1, 3 | 0, 3, 1 => -M * a * (3 * r ^ 2 + a ^ 2) / (r ^ 2 * D)
  | 1, 0, 0 => M * D / r ^ 4
  | 1, 0, 3 | 1, 3, 0 => -M * a * D / r ^ 4
  | 1, 1, 1 => (a ^ 2 - M * r) / (r * D)
  | 1, 2, 2 => -D / r
  | 1, 3, 3 => -D * (r ^ 3 - M * a ^ 2) / r ^ 4
  | 2, 1, 2 | 2, 2, 1 => 1 / r
  | 3, 0, 1 | 3, 1, 0 => M * a / (r ^ 2 * D)
  | 3, 1, 3 | 3, 3, 1 => (r ^ 3 - 2 * M * r ^ 2 - M * a ^ 2) / (r ^ 2 * D)
  | _, _, _ => 0

private noncomputable def kerrEqH (M a r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let D := kerrDelta M a r
  !![4 * M * a ^ 2 / r ^ 3, 0, 0, -4 * M * a * (r ^ 2 + a ^ 2) / r ^ 3;
     0, -2 * a ^ 2 / D, 0, 0;
     0, 0, -2 * a ^ 2, 0;
     -4 * M * a * (r ^ 2 + a ^ 2) / r ^ 3, 0, 0,
       2 * (r ^ 2 + a ^ 2) + 4 * M * a ^ 2 * (2 * r ^ 2 + a ^ 2) / r ^ 3]

private lemma kerr_christoffel_eq (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    (i j k : Fin 4) :
    coordChristoffel (kerrMetric M a) x i j k =
      (1 / 2) * ∑ l : Fin 4, kerrMetricInv M a x i l *
        ((if j = 1 then kerrDrG M a x l k
          else if j = 2 then cos (x 2) * sin (x 2) * kerrHMat M a x l k else 0) +
         (if k = 1 then kerrDrG M a x l j
          else if k = 2 then cos (x 2) * sin (x 2) * kerrHMat M a x l j else 0) -
         (if l = 1 then kerrDrG M a x j k
          else if l = 2 then cos (x 2) * sin (x 2) * kerrHMat M a x j k else 0)) := by
  unfold coordChristoffel
  rw [kerrMetric_inv_eq M a hx]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hd : ∀ (p q m : Fin 4),
      fderiv ℝ (fun y => kerrMetric M a y p q) x (Pi.single m 1) =
        if m = 1 then kerrDrG M a x p q
        else if m = 2 then cos (x 2) * sin (x 2) * kerrHMat M a x p q else 0 := by
    intro p q m
    fin_cases m
    · exact fderiv_single_eq_zero_of_const 0 fun s => by simp [kerrMetric]
    · exact kerr_fderiv_metric_r M a hx p q
    · exact kerr_fderiv_metric_theta M a hx p q
    · exact fderiv_single_eq_zero_of_const 3 fun s => by simp [kerrMetric]
  rw [hd l k j, hd l j k, hd j k l]

private lemma kerr_differentiableAt_inv (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    (p q : Fin 4) :
    DifferentiableAt ℝ (fun y => kerrMetricInv M a y p q) x := by
  have hS0 : x 1 ^ 2 + a ^ 2 * cos (x 2) ^ 2 ≠ 0 := by simpa [kerrSigma] using hx.2.1
  have hD0 : x 1 ^ 2 - 2 * M * x 1 + a ^ 2 ≠ 0 := by simpa [kerrDelta] using hx.2.2
  have hsin0 : sin (x 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  have hden : (x 1 ^ 2 - 2 * M * x 1 + a ^ 2) * sin (x 2) ^ 2 ≠ 0 :=
    mul_ne_zero hD0 (pow_ne_zero 2 hsin0)
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    simp only [kerrMetricInv, kerrSigma, kerrDelta, Matrix.of_apply,
      vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3] <;>
    fun_prop (disch := simp [hS0, hden])

private lemma kerr_differentiableAt_dr (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    (p q : Fin 4) :
    DifferentiableAt ℝ (fun y => kerrDrG M a y p q) x := by
  have hS2 : (x 1 ^ 2 + a ^ 2 * cos (x 2) ^ 2) ^ 2 ≠ 0 := by
    simpa [kerrSigma] using pow_ne_zero 2 hx.2.1
  have hD2 : (x 1 ^ 2 - 2 * M * x 1 + a ^ 2) ^ 2 ≠ 0 := by
    simpa [kerrDelta] using pow_ne_zero 2 hx.2.2
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    simp only [kerrDrG, kerrSigma, kerrDelta, Matrix.of_apply,
      vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3] <;>
    fun_prop (disch := simp [hS2, hD2])

private lemma kerr_differentiableAt_H (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    (p q : Fin 4) :
    DifferentiableAt ℝ (fun y => kerrHMat M a y p q) x := by
  have hS2 : (x 1 ^ 2 + a ^ 2 * cos (x 2) ^ 2) ^ 2 ≠ 0 := by
    simpa [kerrSigma] using pow_ne_zero 2 hx.2.1
  have hD0 : x 1 ^ 2 - 2 * M * x 1 + a ^ 2 ≠ 0 := by
    simpa [kerrDelta] using hx.2.2
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    simp only [kerrHMat, kerrSigma, kerrDelta, Matrix.of_apply,
      vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3] <;>
    fun_prop (disch := simp [hS2, hD0])

private lemma kerr_differentiableAt_gamma (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a)
    (i j k : Fin 4) :
    DifferentiableAt ℝ (fun y => coordChristoffel (kerrMetric M a) y i j k) x := by
  let Γ_expr : (Fin 4 → ℝ) → ℝ := fun y =>
    (1 / 2) * ∑ l : Fin 4, kerrMetricInv M a y i l *
      ((if j = 1 then kerrDrG M a y l k
        else if j = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y l k else 0) +
       (if k = 1 then kerrDrG M a y l j
        else if k = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y l j else 0) -
       (if l = 1 then kerrDrG M a y j k
        else if l = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y j k else 0))
  have hev : (fun y => coordChristoffel (kerrMetric M a) y i j k) =ᶠ[𝓝 x] Γ_expr :=
    Filter.eventually_of_mem ((isOpen_kerrChart M a).mem_nhds hx)
      fun y hy => kerr_christoffel_eq M a hy i j k
  rw [hev.differentiableAt_iff]
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun l _ => ?_) _
  have hterm : ∀ (m p q : Fin 4),
      DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
        if m = 1 then kerrDrG M a y p q
        else if m = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y p q else 0) x := by
    intro m p q
    split_ifs
    · exact kerr_differentiableAt_dr M a hx p q
    · have hc : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => cos (y 2) * sin (y 2)) x := by fun_prop
      exact hc.mul (kerr_differentiableAt_H M a hx p q)
    · exact differentiableAt_const 0
  exact (kerr_differentiableAt_inv M a hx i l).mul
    (((hterm j l k).add (hterm k l j)).sub (hterm l j k))

private lemma kerr_christoffel_eq_at_equator (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (i j k : Fin 4) :
    coordChristoffel (kerrMetric M a) ![t, r, π / 2, φ] i j k = kerrEqGamma M a r i j k := by
  have hx : ![t, r, π / 2, φ] ∈ kerrChart M a := by
    refine ⟨⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩, ?_, by simpa using hD⟩
    simp [kerrSigma, hr]
  rw [kerr_christoffel_eq M a hx, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [kerrMetricInv, kerrDrG, kerrEqGamma, kerrSigma, kerrDelta,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at hD ⊢
  all_goals
    field_simp [hr, hD]
    first | done | ring

/-- Derivative of `coordChristoffel` in `θ` at the equator `θ = π / 2`. -/
private lemma kerr_fderiv_gamma_theta_equator (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (i j k : Fin 4) :
    fderiv ℝ (fun y => coordChristoffel (kerrMetric M a) y i j k)
        ![t, r, π / 2, φ] (Pi.single 2 1) =
      -(1 / 2) * ∑ l : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] i l *
        ((if j = 2 then kerrEqH M a r l k else 0) +
         (if k = 2 then kerrEqH M a r l j else 0) -
         (if l = 2 then kerrEqH M a r j k else 0)) := by
  let x₀ : Fin 4 → ℝ := ![t, r, π / 2, φ]
  have hx₀ : x₀ ∈ kerrChart M a := by
    refine ⟨⟨by simp [x₀, Real.pi_pos], by simp [x₀, Real.pi_pos]⟩, ?_, by simpa [x₀] using hD⟩
    simp [x₀, kerrSigma, hr]
  let Γ_expr : (Fin 4 → ℝ) → ℝ := fun y =>
    (1 / 2) * ∑ l : Fin 4, kerrMetricInv M a y i l *
      ((if j = 1 then kerrDrG M a y l k
        else if j = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y l k else 0) +
       (if k = 1 then kerrDrG M a y l j
        else if k = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y l j else 0) -
       (if l = 1 then kerrDrG M a y j k
        else if l = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y j k else 0))
  have hev : (fun y => coordChristoffel (kerrMetric M a) y i j k) =ᶠ[𝓝 x₀] Γ_expr :=
    Filter.eventually_of_mem ((isOpen_kerrChart M a).mem_nhds hx₀)
      fun y hy => kerr_christoffel_eq M a hy i j k
  have hDiff_Γ : DifferentiableAt ℝ Γ_expr x₀ :=
    (hev.differentiableAt_iff).mp (kerr_differentiableAt_gamma M a hx₀ i j k)
  rw [hev.fderiv_eq]
  refine fderiv_single_eq_of_hasDerivAt 2 hDiff_Γ ?_
  have heven_deriv : ∀ (F : ℝ → ℝ), DifferentiableAt ℝ F 0 → (∀ s, F (-s) = F s) →
      HasDerivAt F 0 0 := by
    intro F hF heven
    have h1 : HasDerivAt F (deriv F 0) 0 := hF.hasDerivAt
    have h2 : HasDerivAt (fun s => F (-s)) (-deriv F 0) 0 := by
      have hc := h1.comp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
      simpa [Function.comp_def] using hc
    have hEq : (fun s => F (-s)) = F := funext heven
    rw [hEq] at h2
    have h0 : deriv F 0 = 0 := by linarith [h1.unique h2]
    rwa [h0] at h1
  have hline : ∀ s : ℝ, x₀ + s • Pi.single 2 (1 : ℝ) = ![t, r, π / 2 + s, φ] := by
    intro s; ext m; fin_cases m <;> simp [x₀]
  have hline_diff : DifferentiableAt ℝ (fun s : ℝ => x₀ + s • Pi.single 2 (1 : ℝ)) 0 := by fun_prop
  have hinv_d : ∀ p q : Fin 4,
      HasDerivAt (fun s : ℝ => kerrMetricInv M a (x₀ + s • Pi.single 2 (1 : ℝ)) p q) 0 0 := by
    intro p q
    have h0 : x₀ + (0 : ℝ) • Pi.single 2 (1 : ℝ) = x₀ := by simp
    have hcomp : DifferentiableAt ℝ
        (fun s : ℝ => kerrMetricInv M a (x₀ + s • Pi.single 2 (1 : ℝ)) p q) 0 := by
      have hd := kerr_differentiableAt_inv M a hx₀ p q
      rw [← h0] at hd
      exact hd.comp 0 hline_diff
    refine heven_deriv _ hcomp fun s => ?_
    simp only [hline, kerrMetricInv, kerrSigma, vec4_apply_1, vec4_apply_2,
      Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_neg, Real.cos_neg, zero_mul, one_mul, zero_sub, neg_sq]
  have hdr_d : ∀ p q : Fin 4,
      HasDerivAt (fun s : ℝ => kerrDrG M a (x₀ + s • Pi.single 2 (1 : ℝ)) p q) 0 0 := by
    intro p q
    have h0 : x₀ + (0 : ℝ) • Pi.single 2 (1 : ℝ) = x₀ := by simp
    have hcomp : DifferentiableAt ℝ
        (fun s : ℝ => kerrDrG M a (x₀ + s • Pi.single 2 (1 : ℝ)) p q) 0 := by
      have hd := kerr_differentiableAt_dr M a hx₀ p q
      rw [← h0] at hd
      exact hd.comp 0 hline_diff
    refine heven_deriv _ hcomp fun s => ?_
    simp only [hline, kerrDrG, kerrSigma, vec4_apply_1, vec4_apply_2,
      Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_neg, Real.cos_neg, zero_mul, one_mul, zero_sub, neg_sq]
  have hcs_d : HasDerivAt (fun s : ℝ => cos (π / 2 + s) * sin (π / 2 + s)) (-1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => π / 2 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (π / 2)
    convert (h1.cos).mul h1.sin using 1
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hH_eq : ∀ p q : Fin 4, kerrHMat M a x₀ p q = kerrEqH M a r p q := by
    intro p q
    fin_cases p <;> fin_cases q <;>
      simp [kerrHMat, kerrEqH, x₀, kerrSigma, kerrDelta, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr]
  have hterm_d : ∀ (m p q : Fin 4),
      HasDerivAt (fun s : ℝ =>
        let y := x₀ + s • Pi.single 2 (1 : ℝ)
        if m = 1 then kerrDrG M a y p q
        else if m = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y p q else 0)
        (if m = 2 then -kerrEqH M a r p q else 0) 0 := by
    intro m p q
    by_cases hm1 : m = 1
    · subst hm1
      simpa using hdr_d p q
    · by_cases hm2 : m = 2
      · subst hm2
        have h0 : x₀ + (0 : ℝ) • Pi.single 2 (1 : ℝ) = x₀ := by simp
        have hH_diff : DifferentiableAt ℝ
            (fun s : ℝ => kerrHMat M a (x₀ + s • Pi.single 2 (1 : ℝ)) p q) 0 := by
          have hd := kerr_differentiableAt_H M a hx₀ p q
          rw [← h0] at hd
          exact hd.comp 0 hline_diff
        have hmul := hcs_d.mul hH_diff.hasDerivAt
        have hfn : (fun s : ℝ =>
            let y := x₀ + s • Pi.single 2 (1 : ℝ)
            if (2 : Fin 4) = 1 then kerrDrG M a y p q
            else if (2 : Fin 4) = 2 then cos (y 2) * sin (y 2) * kerrHMat M a y p q else 0) =
            fun s => (cos (π / 2 + s) * sin (π / 2 + s)) *
              kerrHMat M a (x₀ + s • Pi.single 2 (1 : ℝ)) p q := by
          funext s
          simp only [show ((2 : Fin 4) = 1) = False by decide, ↓reduceIte, hline, vec4_apply_2]
        rw [hfn]
        simp only [↓reduceIte]
        refine hmul.congr_deriv ?_
        simp only [add_zero, Real.cos_pi_div_two, zero_mul, zero_smul, hH_eq p q]; ring
      · simp only [hm1, hm2, ↓reduceIte]
        exact hasDerivAt_const 0 0
  have hsum_d : HasDerivAt (fun s : ℝ => Γ_expr (x₀ + s • Pi.single 2 (1 : ℝ)))
      ((1 / 2) * ∑ l : Fin 4,
        (0 * ((if j = 1 then kerrDrG M a x₀ l k else if j = 2 then 0 else 0) +
              (if k = 1 then kerrDrG M a x₀ l j else if k = 2 then 0 else 0) -
              (if l = 1 then kerrDrG M a x₀ j k else if l = 2 then 0 else 0)) +
         kerrMetricInv M a x₀ i l *
          ((if j = 2 then -kerrEqH M a r l k else 0) +
           (if k = 2 then -kerrEqH M a r l j else 0) -
           (if l = 2 then -kerrEqH M a r j k else 0)))) 0 := by
    refine HasDerivAt.const_mul (1 / 2) ?_
    refine HasDerivAt.fun_sum fun l _ => ?_
    have hmul := (hinv_d i l).mul (((hterm_d j l k).add (hterm_d k l j)).sub (hterm_d l j k))
    convert hmul using 1
    simp only [zero_smul, add_zero, x₀, zero_mul]
  refine hsum_d.congr_deriv ?_
  simp only [zero_mul, zero_add]
  rw [Finset.mul_sum, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- Derivative of `coordChristoffel` in `r` at the equator `θ = π / 2`. -/
private noncomputable def kerrEqDrGamma (M a r : ℝ) (i j k : Fin 4) : ℝ :=
  let D := kerrDelta M a r
  let D' := 2 * r - 2 * M
  match i, j, k with
  | 0, 0, 1 | 0, 1, 0 =>
      (2 * M * r * (r ^ 2 * D) - M * (r ^ 2 + a ^ 2) * (2 * r * D + r ^ 2 * D')) / (r ^ 2 * D) ^ 2
  | 0, 1, 3 | 0, 3, 1 =>
      (-6 * M * a * r * (r ^ 2 * D) + M * a * (3 * r ^ 2 + a ^ 2) * (2 * r * D + r ^ 2 * D')) /
        (r ^ 2 * D) ^ 2
  | 1, 0, 0 => (M * D' * r ^ 4 - M * D * (4 * r ^ 3)) / r ^ 8
  | 1, 0, 3 | 1, 3, 0 => (-M * a * D' * r ^ 4 + M * a * D * (4 * r ^ 3)) / r ^ 8
  | 1, 1, 1 => (-M * (r * D) - (a ^ 2 - M * r) * (D + r * D')) / (r * D) ^ 2
  | 1, 2, 2 => (-D' * r + D) / r ^ 2
  | 1, 3, 3 =>
      (-(D' * (r ^ 3 - M * a ^ 2) + D * (3 * r ^ 2)) * r ^ 4 +
        D * (r ^ 3 - M * a ^ 2) * (4 * r ^ 3)) / r ^ 8
  | 2, 1, 2 | 2, 2, 1 => -1 / r ^ 2
  | 3, 0, 1 | 3, 1, 0 => -M * a * (2 * r * D + r ^ 2 * D') / (r ^ 2 * D) ^ 2
  | 3, 1, 3 | 3, 3, 1 =>
      ((3 * r ^ 2 - 4 * M * r) * (r ^ 2 * D) -
        (r ^ 3 - 2 * M * r ^ 2 - M * a ^ 2) * (2 * r * D + r ^ 2 * D')) / (r ^ 2 * D) ^ 2
  | _, _, _ => 0

private lemma kerr_fderiv_gamma_r_equator (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (i j k : Fin 4) :
    fderiv ℝ (fun y => coordChristoffel (kerrMetric M a) y i j k)
        ![t, r, π / 2, φ] (Pi.single 1 1) =
      kerrEqDrGamma M a r i j k := by
  let x₀ : Fin 4 → ℝ := ![t, r, π / 2, φ]
  have hx₀ : x₀ ∈ kerrChart M a := by
    refine ⟨⟨by simp [x₀, Real.pi_pos], by simp [x₀, Real.pi_pos]⟩, ?_, by simpa [x₀] using hD⟩
    simp [x₀, kerrSigma, hr]
  have hDiff_Γ : DifferentiableAt ℝ (fun y => coordChristoffel (kerrMetric M a) y i j k) x₀ :=
    kerr_differentiableAt_gamma M a hx₀ i j k
  refine fderiv_single_eq_of_hasDerivAt 1 hDiff_Γ ?_
  -- Near s = 0, x₀ + s • Pi.single 1 1 = ![t, r + s, π / 2, φ] lies in kerrChart M a
  have hline : ∀ s : ℝ, x₀ + s • Pi.single 1 (1 : ℝ) = ![t, r + s, π / 2, φ] := by
    intro s; ext m; fin_cases m <;> simp [x₀]
  have hev_s :
      (fun s : ℝ => coordChristoffel (kerrMetric M a) (x₀ + s • Pi.single 1 1) i j k) =ᶠ[𝓝 0]
      (fun s : ℝ => kerrEqGamma M a (r + s) i j k) := by
    have hopen : IsOpen {s : ℝ | r + s ≠ 0 ∧ kerrDelta M a (r + s) ≠ 0} :=
      (isOpen_ne.preimage (by fun_prop)).inter
        (isOpen_ne.preimage (by unfold kerrDelta; fun_prop))
    filter_upwards [hopen.mem_nhds ⟨by simpa using hr, by simpa using hD⟩] with s hs
    rw [hline s]
    exact kerr_christoffel_eq_at_equator M a t (r + s) φ hs.1 hs.2 i j k
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev_s
  have h1 : HasDerivAt (fun s : ℝ => r + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add r
  have hDd : HasDerivAt (fun s : ℝ => kerrDelta M a (r + s)) (2 * r - 2 * M) 0 := by
    unfold kerrDelta
    convert ((h1.pow 2).sub (h1.const_mul (2 * M))).add_const (a ^ 2) using 1
    simp
  have hr0 : r + 0 ≠ 0 := by simpa using hr
  have hD0 : kerrDelta M a (r + 0) ≠ 0 := by simpa using hD
  unfold kerrEqGamma kerrEqDrGamma
  split
  · have hd := (((h1.pow 2).add_const (a ^ 2)).const_mul M).div ((h1.pow 2).mul hDd)
      (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, add_zero]; ring
  · have hd := (((h1.pow 2).add_const (a ^ 2)).const_mul M).div ((h1.pow 2).mul hDd)
      (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, add_zero]; ring
  · have hd := ((((h1.pow 2).const_mul 3).add_const (a ^ 2)).const_mul (-M * a)).div
      ((h1.pow 2).mul hDd) (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, add_zero]; ring
  · have hd := ((((h1.pow 2).const_mul 3).add_const (a ^ 2)).const_mul (-M * a)).div
      ((h1.pow 2).mul hDd) (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, add_zero]; ring
  · have hd := (hDd.const_mul M).div (h1.pow 4) (pow_ne_zero 4 hr0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.pow_apply, add_zero]; ring
  · have hd := (hDd.const_mul (-M * a)).div (h1.pow 4) (pow_ne_zero 4 hr0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.pow_apply, add_zero]; ring
  · have hd := (hDd.const_mul (-M * a)).div (h1.pow 4) (pow_ne_zero 4 hr0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.pow_apply, add_zero]; ring
  · have hd := ((h1.const_mul M).const_sub (a ^ 2)).div (h1.mul hDd) (mul_ne_zero hr0 hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, add_zero]; ring
  · have hd := hDd.neg.div h1 hr0
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.neg_apply])).congr_deriv ?_
    simp only [Pi.neg_apply, add_zero]; ring
  · have hd := (hDd.neg.mul ((h1.pow 3).sub_const (M * a ^ 2))).div (h1.pow 4)
      (pow_ne_zero 4 hr0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, add_zero]; ring
  · have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 hr0
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hr]; ring
  · have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 hr0
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Pi.div_apply])).congr_deriv ?_
    simp only [add_zero]; field_simp [hr]; ring
  · have hd := (hasDerivAt_const (0 : ℝ) (M * a)).div ((h1.pow 2).mul hDd)
      (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, add_zero]; ring
  · have hd := (hasDerivAt_const (0 : ℝ) (M * a)).div ((h1.pow 2).mul hDd)
      (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, add_zero]; ring
  · have hd := (((h1.pow 3).sub ((h1.pow 2).const_mul (2 * M))).sub_const (M * a ^ 2)).div
      ((h1.pow 2).mul hDd) (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, add_zero]; ring
  · have hd := (((h1.pow 3).sub ((h1.pow 2).const_mul (2 * M))).sub_const (M * a ^ 2)).div
      ((h1.pow 2).mul hDd) (mul_ne_zero (pow_ne_zero 2 hr0) hD0)
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by
        simp [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply])).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, add_zero]; ring
  · exact hasDerivAt_const 0 0

private noncomputable def kerrEqRiemannPos (M a r : ℝ) (i j k l : Fin 4) : ℝ :=
  let D := kerrDelta M a r
  match i.val, j.val, k.val, l.val with
  | 0, 0, 0, 3 => 2 * M ^ 2 * a / r ^ 4
  | 0, 1, 0, 1 => (2 * M * r ^ 2 + 3 * M * a ^ 2) / (r ^ 3 * D)
  | 0, 1, 1, 3 => (3 * M * a * r ^ 2 + 3 * M * a ^ 3) / (r ^ 3 * D)
  | 0, 2, 0, 2 => (-M * r ^ 2 - 3 * M * a ^ 2) / r ^ 3
  | 0, 2, 2, 3 => (-3 * M * a * r ^ 2 - 3 * M * a ^ 3) / r ^ 3
  | 0, 3, 0, 3 => (-M * r ^ 3 - M * a ^ 2 * r - 2 * M ^ 2 * a ^ 2) / r ^ 4
  | 1, 0, 0, 1 => (2 * M * r ^ 2 + 3 * M * a ^ 2 - 4 * M ^ 2 * r) / r ^ 5
  | 1, 0, 1, 3 => (3 * M * a * r ^ 2 + 3 * M * a ^ 3 - 4 * M ^ 2 * a * r) / r ^ 5
  | 1, 2, 1, 2 => -M / r
  | 1, 3, 0, 1 => (-3 * M * a * r ^ 2 - 3 * M * a ^ 3 + 4 * M ^ 2 * a * r) / r ^ 5
  | 1, 3, 1, 3 => (-M * r ^ 4 - 4 * M * a ^ 2 * r ^ 2 - 3 * M * a ^ 4 + 4 * M ^ 2 * a ^ 2 * r) /
      r ^ 5
  | 2, 0, 0, 2 => (-M * r ^ 2 - 3 * M * a ^ 2 + 2 * M ^ 2 * r) / r ^ 5
  | 2, 0, 2, 3 => (-3 * M * a * r ^ 2 - 3 * M * a ^ 3 + 2 * M ^ 2 * a * r) / r ^ 5
  | 2, 1, 1, 2 => M / (r * D)
  | 2, 3, 0, 2 => (3 * M * a * r ^ 2 + 3 * M * a ^ 3 - 2 * M ^ 2 * a * r) / r ^ 5
  | 2, 3, 2, 3 => (2 * M * r ^ 4 + 5 * M * a ^ 2 * r ^ 2 + 3 * M * a ^ 4 - 2 * M ^ 2 * a ^ 2 * r) /
      r ^ 5
  | 3, 0, 0, 3 => (-M * r + 2 * M ^ 2) / r ^ 4
  | 3, 1, 0, 1 => 3 * M * a / (r ^ 3 * D)
  | 3, 1, 1, 3 => (M * r ^ 2 + 3 * M * a ^ 2) / (r ^ 3 * D)
  | 3, 2, 0, 2 => -3 * M * a / r ^ 3
  | 3, 2, 2, 3 => (-2 * M * r ^ 2 - 3 * M * a ^ 2) / r ^ 3
  | 3, 3, 0, 3 => -2 * M ^ 2 * a / r ^ 4
  | _, _, _, _ => 0

private noncomputable def kerrEqRiemann (M a r : ℝ) (i j k l : Fin 4) : ℝ :=
  if k.val < l.val then kerrEqRiemannPos M a r i j k l
  else if l.val < k.val then -kerrEqRiemannPos M a r i j l k
  else 0

private lemma kerr_equator_riemann_eq_aux (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (i j k l : Fin 4) :
    coordRiemann (kerrMetric M a) ![t, r, π / 2, φ] i j k l =
      (if k = 1 then kerrEqDrGamma M a r i l j
       else if k = 2 then
         -(1 / 2) * ∑ v : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] i v *
           ((if l = 2 then kerrEqH M a r v j else 0) +
            (if j = 2 then kerrEqH M a r v l else 0) -
            (if v = 2 then kerrEqH M a r l j else 0))
       else 0) -
      (if l = 1 then kerrEqDrGamma M a r i k j
       else if l = 2 then
         -(1 / 2) * ∑ v : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] i v *
           ((if k = 2 then kerrEqH M a r v j else 0) +
            (if j = 2 then kerrEqH M a r v k else 0) -
            (if v = 2 then kerrEqH M a r k j else 0))
       else 0) +
      ∑ m : Fin 4,
        (kerrEqGamma M a r i k m * kerrEqGamma M a r m l j -
         kerrEqGamma M a r i l m * kerrEqGamma M a r m k j) := by
  let x₀ : Fin 4 → ℝ := ![t, r, π / 2, φ]
  have hd_gamma : ∀ (p q u m : Fin 4),
      fderiv ℝ (fun y => coordChristoffel (kerrMetric M a) y p q u) x₀ (Pi.single m 1) =
        if m = 1 then kerrEqDrGamma M a r p q u
        else if m = 2 then
          -(1 / 2) * ∑ v : Fin 4, kerrMetricInv M a x₀ p v *
            ((if q = 2 then kerrEqH M a r v u else 0) +
             (if u = 2 then kerrEqH M a r v q else 0) -
             (if v = 2 then kerrEqH M a r q u else 0))
        else 0 := by
    intro p q u m
    fin_cases m
    · exact fderiv_single_eq_zero_of_const 0 fun s => by
        have hEq : x₀ + s • Pi.single 0 (1 : ℝ) = ![t + s, r, π / 2, φ] := by
          ext w; fin_cases w <;> simp [x₀]
        rw [hEq, kerr_christoffel_eq_at_equator M a (t + s) r φ hr hD,
          kerr_christoffel_eq_at_equator M a t r φ hr hD]
    · exact kerr_fderiv_gamma_r_equator M a t r φ hr hD p q u
    · exact kerr_fderiv_gamma_theta_equator M a t r φ hr hD p q u
    · exact fderiv_single_eq_zero_of_const 3 fun s => by
        have hEq : x₀ + s • Pi.single 3 (1 : ℝ) = ![t, r, π / 2, φ + s] := by
          ext w; fin_cases w <;> simp [x₀]
        rw [hEq, kerr_christoffel_eq_at_equator M a t r (φ + s) hr hD,
          kerr_christoffel_eq_at_equator M a t r φ hr hD]
  unfold coordRiemann
  change fderiv ℝ (fun y => coordChristoffel (kerrMetric M a) y i l j) x₀ (Pi.single k 1) -
      fderiv ℝ (fun y => coordChristoffel (kerrMetric M a) y i k j) x₀ (Pi.single l 1) +
      ∑ m : Fin 4,
        (coordChristoffel (kerrMetric M a) x₀ i k m *
          coordChristoffel (kerrMetric M a) x₀ m l j -
         coordChristoffel (kerrMetric M a) x₀ i l m *
          coordChristoffel (kerrMetric M a) x₀ m k j) = _
  rw [hd_gamma i l j k, hd_gamma i k j l]
  simp only [x₀, kerr_christoffel_eq_at_equator M a t r φ hr hD]

set_option maxHeartbeats 1600000 in
-- 64-case equatorial Kerr Riemann tensor verification requires extra heartbeats
private lemma kerr_equator_riemann_eq_0 (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (j k l : Fin 4) :
    coordRiemann (kerrMetric M a) ![t, r, π / 2, φ] 0 j k l = kerrEqRiemann M a r 0 j k l := by
  rw [kerr_equator_riemann_eq_aux M a t r φ hr hD]
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals ring

set_option maxHeartbeats 1600000 in
-- 64-case equatorial Kerr Riemann tensor verification requires extra heartbeats
private lemma kerr_equator_riemann_eq_1 (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (j k l : Fin 4) :
    coordRiemann (kerrMetric M a) ![t, r, π / 2, φ] 1 j k l = kerrEqRiemann M a r 1 j k l := by
  rw [kerr_equator_riemann_eq_aux M a t r φ hr hD]
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring

set_option maxHeartbeats 1600000 in
-- 64-case equatorial Kerr Riemann tensor verification requires extra heartbeats
private lemma kerr_equator_riemann_eq_2 (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (j k l : Fin 4) :
    coordRiemann (kerrMetric M a) ![t, r, π / 2, φ] 2 j k l = kerrEqRiemann M a r 2 j k l := by
  rw [kerr_equator_riemann_eq_aux M a t r φ hr hD]
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring

set_option maxHeartbeats 1600000 in
-- 64-case equatorial Kerr Riemann tensor verification requires extra heartbeats
private lemma kerr_equator_riemann_eq_3 (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (j k l : Fin 4) :
    coordRiemann (kerrMetric M a) ![t, r, π / 2, φ] 3 j k l = kerrEqRiemann M a r 3 j k l := by
  rw [kerr_equator_riemann_eq_aux M a t r φ hr hD]
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals simp only [kerrDelta]
    all_goals ring
  · rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, kerrMetricInv, kerrEqGamma, kerrEqDrGamma, kerrEqH,
        kerrEqRiemann, kerrEqRiemannPos, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two]
    all_goals field_simp [hr, hD]
    all_goals ring

private lemma kerr_equator_riemann_eq (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (i j k l : Fin 4) :
    coordRiemann (kerrMetric M a) ![t, r, π / 2, φ] i j k l = kerrEqRiemann M a r i j k l := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact kerr_equator_riemann_eq_0 M a t r φ hr hD j k l
  · exact kerr_equator_riemann_eq_1 M a t r φ hr hD j k l
  · exact kerr_equator_riemann_eq_2 M a t r φ hr hD j k l
  · exact kerr_equator_riemann_eq_3 M a t r φ hr hD j k l

private noncomputable def kerrEqInner (M a t r φ : ℝ) (i j k l : Fin 4) : ℝ :=
  let x₀ : Fin 4 → ℝ := ![t, r, π / 2, φ]
  ∑ p : Fin 4, kerrMetric M a x₀ i p *
    ∑ q : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
      kerrMetricInv M a x₀ j q * kerrMetricInv M a x₀ k u * kerrMetricInv M a x₀ l v *
        kerrEqRiemann M a r p q u v

private lemma kerrEqInner_expand (M a t r φ : ℝ) (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0)
    (i j k l : Fin 4) :
    kerrEqInner M a t r φ i j k l =
      let g00 := -(1 - 2 * M / r)
      let g03 := -(2 * M * a / r)
      let g11 := r ^ 2 / kerrDelta M a r
      let g22 := r ^ 2
      let g33 := r ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r
      let D := kerrDelta M a r
      let gi00 := -(g33 / D)
      let gi03 := -(2 * M * a / r) / D
      let gi11 := D / r ^ 2
      let gi22 := 1 / r ^ 2
      let gi33 := (1 - 2 * M / r) / D
      let sumV := fun (p q u : Fin 4) =>
        match l with
        | 0 => gi00 * kerrEqRiemann M a r p q u 0 + gi03 * kerrEqRiemann M a r p q u 3
        | 1 => gi11 * kerrEqRiemann M a r p q u 1
        | 2 => gi22 * kerrEqRiemann M a r p q u 2
        | 3 => gi03 * kerrEqRiemann M a r p q u 0 + gi33 * kerrEqRiemann M a r p q u 3
      let sumU := fun (p q : Fin 4) =>
        match k with
        | 0 => gi00 * sumV p q 0 + gi03 * sumV p q 3
        | 1 => gi11 * sumV p q 1
        | 2 => gi22 * sumV p q 2
        | 3 => gi03 * sumV p q 0 + gi33 * sumV p q 3
      let sumQ := fun (p : Fin 4) =>
        match j with
        | 0 => gi00 * sumU p 0 + gi03 * sumU p 3
        | 1 => gi11 * sumU p 1
        | 2 => gi22 * sumU p 2
        | 3 => gi03 * sumU p 0 + gi33 * sumU p 3
      match i with
      | 0 => g00 * sumQ 0 + g03 * sumQ 3
      | 1 => g11 * sumQ 1
      | 2 => g22 * sumQ 2
      | 3 => g03 * sumQ 0 + g33 * sumQ 3 := by
  have hg : ∀ a' b' : Fin 4, kerrMetric M a ![t, r, π / 2, φ] a' b' =
      match a', b' with
      | 0, 0 => -(1 - 2 * M / r)
      | 0, 3 | 3, 0 => -(2 * M * a / r)
      | 1, 1 => r ^ 2 / kerrDelta M a r
      | 2, 2 => r ^ 2
      | 3, 3 => r ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r
      | _, _ => 0 := by
    intro a' b'
    rcases fin4_cases a' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b' with rfl | rfl | rfl | rfl <;>
      (simp only [kerrMetric, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Matrix.of_apply, vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3,
        zero_pow two_ne_zero, one_pow, mul_zero, mul_one, add_zero]
       first | done | field_simp [hr, hD])
  have hgi : ∀ a' b' : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] a' b' =
      let D := kerrDelta M a r
      match a', b' with
      | 0, 0 => -((r ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r) / D)
      | 0, 3 | 3, 0 => -(2 * M * a / r) / D
      | 1, 1 => D / r ^ 2
      | 2, 2 => 1 / r ^ 2
      | 3, 3 => (1 - 2 * M / r) / D
      | _, _ => 0 := by
    intro a' b'
    rcases fin4_cases a' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b' with rfl | rfl | rfl | rfl <;>
      (simp only [kerrMetricInv, kerrSigma, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Matrix.of_apply, vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3,
        zero_pow two_ne_zero, one_pow, mul_zero, mul_one, add_zero]
       first | done | field_simp [hr, hD])
  unfold kerrEqInner
  dsimp only
  have hfac : ∀ p : Fin 4,
      (∑ q : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
        kerrMetricInv M a ![t, r, π / 2, φ] j q * kerrMetricInv M a ![t, r, π / 2, φ] k u *
          kerrMetricInv M a ![t, r, π / 2, φ] l v * kerrEqRiemann M a r p q u v) =
      ∑ q : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] j q *
        (∑ u : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] k u *
          (∑ v : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] l v *
            kerrEqRiemann M a r p q u v)) := by
    intro p
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  simp only [hfac]
  have hv : ∀ (l' p q u : Fin 4),
      ∑ v : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] l' v * kerrEqRiemann M a r p q u v =
        match l' with
        | 0 => -((r ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r) / kerrDelta M a r) *
            kerrEqRiemann M a r p q u 0 +
            (-(2 * M * a / r) / kerrDelta M a r) * kerrEqRiemann M a r p q u 3
        | 1 => (kerrDelta M a r / r ^ 2) * kerrEqRiemann M a r p q u 1
        | 2 => (1 / r ^ 2) * kerrEqRiemann M a r p q u 2
        | 3 => (-(2 * M * a / r) / kerrDelta M a r) * kerrEqRiemann M a r p q u 0 +
            ((1 - 2 * M / r) / kerrDelta M a r) * kerrEqRiemann M a r p q u 3 := by
    intro l' p q u
    rw [Fin.sum_univ_four]
    rcases fin4_cases l' with rfl | rfl | rfl | rfl <;> (simp only [hgi]; ring)
  have hu : ∀ (k' : Fin 4) (F : Fin 4 → ℝ),
      ∑ u : Fin 4, kerrMetricInv M a ![t, r, π / 2, φ] k' u * F u =
        match k' with
        | 0 => -((r ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r) / kerrDelta M a r) * F 0 +
            (-(2 * M * a / r) / kerrDelta M a r) * F 3
        | 1 => (kerrDelta M a r / r ^ 2) * F 1
        | 2 => (1 / r ^ 2) * F 2
        | 3 => (-(2 * M * a / r) / kerrDelta M a r) * F 0 +
            ((1 - 2 * M / r) / kerrDelta M a r) * F 3 := by
    intro k' F
    rw [Fin.sum_univ_four]
    rcases fin4_cases k' with rfl | rfl | rfl | rfl <;> (simp only [hgi]; ring)
  have hp : ∀ (i' : Fin 4) (F : Fin 4 → ℝ),
      ∑ p : Fin 4, kerrMetric M a ![t, r, π / 2, φ] i' p * F p =
        match i' with
        | 0 => -(1 - 2 * M / r) * F 0 + -(2 * M * a / r) * F 3
        | 1 => (r ^ 2 / kerrDelta M a r) * F 1
        | 2 => r ^ 2 * F 2
        | 3 => -(2 * M * a / r) * F 0 + (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 / r) * F 3 := by
    intro i' F
    rw [Fin.sum_univ_four]
    rcases fin4_cases i' with rfl | rfl | rfl | rfl <;> (simp only [hg]; ring)
  simp_rw [hv, hu, hp]

set_option maxHeartbeats 800000 in
-- Summing equatorial Kerr Kretschmann terms requires extra heartbeats
private lemma kerr_equator_kretschmann_term (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) (i : Fin 4) :
    ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      kerrEqRiemann M a r i j k l * kerrEqInner M a t r φ i j k l = 12 * M ^ 2 / r ^ 6 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · simp [Fin.sum_univ_four, kerrEqRiemann, kerrEqRiemannPos]
    simp only [kerrEqInner_expand M a t r φ hr hD]
    simp [kerrEqRiemann, kerrEqRiemannPos]
    field_simp [hr, hD]; simp only [kerrDelta]; ring
  · simp [Fin.sum_univ_four, kerrEqRiemann, kerrEqRiemannPos]
    simp only [kerrEqInner_expand M a t r φ hr hD]
    simp [kerrEqRiemann, kerrEqRiemannPos]
    field_simp [hr, hD]; simp only [kerrDelta]; ring
  · simp [Fin.sum_univ_four, kerrEqRiemann, kerrEqRiemannPos]
    simp only [kerrEqInner_expand M a t r φ hr hD]
    simp [kerrEqRiemann, kerrEqRiemannPos]
    field_simp [hr, hD]; simp only [kerrDelta]; ring
  · simp [Fin.sum_univ_four, kerrEqRiemann, kerrEqRiemannPos]
    simp only [kerrEqInner_expand M a t r φ hr hD]
    simp [kerrEqRiemann, kerrEqRiemannPos]
    field_simp [hr, hD]; simp only [kerrDelta]; ring

set_option maxHeartbeats 400000 in
-- Combining the four equatorial Kretschmann terms requires extra heartbeats
private lemma kerr_equator_kretschmann_eq (M a t r φ : ℝ)
    (hr : r ≠ 0) (hD : kerrDelta M a r ≠ 0) :
    coordKretschmann (kerrMetric M a) ![t, r, π / 2, φ] = 48 * M ^ 2 / r ^ 6 := by
  let x₀ : Fin 4 → ℝ := ![t, r, π / 2, φ]
  have hx₀ : x₀ ∈ kerrChart M a := by
    refine ⟨⟨by simp [x₀, Real.pi_pos], by simp [x₀, Real.pi_pos]⟩, ?_, by simpa [x₀] using hD⟩
    simp [x₀, kerrSigma, hr]
  change coordKretschmann (kerrMetric M a) x₀ = 48 * M ^ 2 / r ^ 6
  rw [coordKretschmann_eq_sum_down_up, kerrMetric_inv_eq M a hx₀]
  have hR : ∀ i j k l, coordRiemann (kerrMetric M a) x₀ i j k l = kerrEqRiemann M a r i j k l :=
    kerr_equator_riemann_eq M a t r φ hr hD
  simp only [hR]
  dsimp only [x₀]
  change ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    kerrEqRiemann M a r i j k l * kerrEqInner M a t r φ i j k l = 48 * M ^ 2 / r ^ 6
  rw [Fin.sum_univ_four, kerr_equator_kretschmann_term M a t r φ hr hD 0,
    kerr_equator_kretschmann_term M a t r φ hr hD 1,
    kerr_equator_kretschmann_term M a t r φ hr hD 2,
    kerr_equator_kretschmann_term M a t r φ hr hD 3]
  ring

private lemma tendsto_48_div_r6 {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r : ℝ => 48 * M ^ 2 / r ^ 6) (𝓝[≠] 0) atTop := by
  have hc : 0 < 48 * M ^ 2 := by positivity
  rw [Filter.tendsto_atTop]
  intro B
  let R : ℝ := (max 1 (B / (48 * M ^ 2))) ^ (-(1 / 6 : ℝ))
  have hR_pos : 0 < R := by positivity
  have hmem : Set.Ioo (-R) R ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, hR_pos⟩)
  filter_upwards [hmem, self_mem_nhdsWithin] with r hr_mem hr_ne
  have hr6_pos : 0 < r ^ 6 := by
    have : r ^ 6 = (r ^ 3) ^ 2 := by ring
    rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero 3 hr_ne)
  have habs_lt : |r| < R := abs_lt.mpr hr_mem
  have hr6_le : r ^ 6 ≤ R ^ 6 := by
    have h1 : |r| ^ 6 ≤ R ^ 6 := pow_le_pow_left₀ (abs_nonneg r) habs_lt.le 6
    have h2 : |r| ^ 6 = r ^ 6 := by
      have : |r| ^ 6 = (|r| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    rwa [h2] at h1
  have hR6 : R ^ 6 = (max 1 (B / (48 * M ^ 2)))⁻¹ := by
    have hm_pos : 0 < max 1 (B / (48 * M ^ 2)) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [show R ^ 6 = R ^ (6 : ℝ) from (Real.rpow_natCast R 6).symm,
      ← Real.rpow_mul hm_pos.le]
    norm_num
    exact Real.rpow_neg_one _
  have hinv_le : max 1 (B / (48 * M ^ 2)) ≤ (r ^ 6)⁻¹ := by
    rw [← inv_inv (max 1 (B / (48 * M ^ 2))), ← hR6]
    exact inv_anti₀ hr6_pos hr6_le
  have hB_le : B / (48 * M ^ 2) ≤ (r ^ 6)⁻¹ := (le_max_right _ _).trans hinv_le
  rw [div_eq_mul_inv]
  have hmul := mul_le_mul_of_nonneg_left hB_le hc.le
  rwa [mul_div_cancel₀ _ hc.ne'] at hmul

/-! ### Main Theorem -/

/-- **The Kerr metric in Boyer–Lindquist coordinates.** Units `G = c = 1`, signature
`(-, +, +, +)`. Let `M > 0` and `a ∈ ℝ`, put `Σ = r² + a² cos² θ` (`kerrSigma`) and
`Δ = r² - 2Mr + a²` (`kerrDelta`), and let `g = kerrMetric M a` be the components
`g = -(1 - 2Mr/Σ) dt² - (4Mar sin²θ/Σ) dt dφ + (Σ/Δ) dr² + Σ dθ²
  + (r² + a² + 2Ma²r sin²θ/Σ) sin²θ dφ²` on the chart `kerrChart M a` of `(t, r, θ, φ)` with
`θ ∈ (0, π)`, `Σ ≠ 0`, `Δ ≠ 0`. Its angular momentum is `J = a M`. Then:

* the chart is open, and on it `g` is a smooth Lorentzian metric of signature `(-, +, +, +)`: at
  each point some invertible `P` has `Pᵀ g P = diag(-1, 1, 1, 1)`;
* `∂_t` and `∂_φ` are Killing fields: the components of `g` do not depend on `t` or `φ` (so the
  translations in `t` and `φ` are isometries, and `φ` may be taken in `ℝ/2πℤ`), and for these
  constant vector fields the Killing equation reduces to `∂_t gᵢⱼ = ∂_φ gᵢⱼ = 0`;
* `M` is the mass and `J = a M` the angular momentum: as `r → ∞` at fixed `θ`,
  `g_tt = -1 + 2M/r + O(1/r²)` and `g_tφ = -2J sin²θ/r + O(1/r²)`;
* `a > 0` means rotation in the direction of increasing `φ`: for `r > 0` the frame-dragging angular
  velocity `ω = -g_tφ / g_φφ` has the sign of `a`;
* `a ↦ -a` together with `φ ↦ -φ` leaves `g` unchanged;
* for `a ≠ 0` and `θ ∈ (0, π)`, `Σ = 0` exactly at `r = 0`, `θ = π/2`, and this ring is a
  curvature singularity: the Kretschmann scalar of `g` tends to `+∞` as `r → 0` (through
  `r ≠ 0`) in the equatorial plane `θ = π/2`; for `a = 0`, `Σ = r²`, vanishing at `r = 0` for
  every `θ`;
* for `a ≠ 0`, `Δ = 0` exactly at `r = M ± √(M² - a²)` when `|a| ≤ M`, and never when `|a| > M`;
  for `a = 0`, `Δ = r (r - 2M)`;
* the zeros of `Δ` (for every `a`, including `r = 2M` when `a = 0`) are coordinate singularities:
  the ingoing Kerr form `kerrMetricIngoing M a` is smooth and Lorentzian at every point with
  `θ ∈ (0, π)` and `Σ ≠ 0`, including where `Δ = 0`, and on the chart its pullback under
  `dv = dt + (r² + a²)/Δ dr`, `dφ̃ = dφ + a/Δ dr` (Jacobian `Jac`, at any point with the same `r`
  and `θ`, as the ingoing components depend only on `r` and `θ`) is `g`;
* for `a = 0`, the Kretschmann scalar of `g` is `48 M² / r⁶` on the chart, and it diverges as
  `r → 0`: `r = 0` is the Schwarzschild curvature singularity.

The coordinate-singularity clause states the regularity of the ingoing form cited by Teukolsky;
horizons and extremality are treated separately. The ring-singularity clause uses the standard
Kerr Kretschmann scalar, which equals `48 M² / r⁶` on the equator `θ = π/2`.

Sources: R. P. Kerr, "Gravitational field of a spinning mass as an example of algebraically
special metrics", Phys. Rev. Lett. 11 (1963), 237–238; R. H. Boyer and R. W. Lindquist, "Maximal
analytic extension of the Kerr metric", J. Math. Phys. 8 (1967), 265–281; S. A. Teukolsky,
"The Kerr metric", Class. Quantum Grav. 32 (2015), 124006, arXiv:1410.2130v2, §2, Eqs. (2.1)
and (2.7) and the paragraph after (2.7); D. Tong, *General Relativity*, Cambridge Part III lecture
notes (2019), §6.1.2, Eq. (6.3), and §6.3.2. -/
public theorem kerrMetric_boyerLindquist {M : ℝ} (hM : 0 < M) (a : ℝ) :
    let g := kerrMetric M a
    let J := a * M
    let η : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]
    let IsLorentzian : Matrix (Fin 4) (Fin 4) ℝ → Prop := fun A =>
      ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧ Pᵀ * A * P = η
    -- the chart is open; `g` is a smooth Lorentzian metric on it
    IsOpen (kerrChart M a) ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (kerrChart M a)) ∧
    (∀ x ∈ kerrChart M a, IsLorentzian (g x)) ∧
    -- `∂_t` and `∂_φ` are Killing fields
    (∀ x : Fin 4 → ℝ, ∀ s : ℝ,
      g (x + s • Pi.single 0 1) = g x ∧ g (x + s • Pi.single 3 1) = g x) ∧
    (∀ x ∈ kerrChart M a, ∀ i j,
      fderiv ℝ (fun y => g y i j) x (Pi.single 0 1) = 0 ∧
        fderiv ℝ (fun y => g y i j) x (Pi.single 3 1) = 0) ∧
    -- mass `M` and angular momentum `J = a M`
    (∀ t θ φ : ℝ,
      (fun r : ℝ => g ![t, r, θ, φ] 0 0 - (-1 + 2 * M / r)) =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹) ∧
      (fun r : ℝ => g ![t, r, θ, φ] 0 3 - (-(2 * J * sin θ ^ 2 / r))) =O[atTop]
        (fun r : ℝ => (r ^ 2)⁻¹)) ∧
    -- `a > 0` is rotation towards increasing `φ`
    (∀ x ∈ kerrChart M a, 0 < x 1 →
      (0 < a → 0 < -(g x 0 3 / g x 3 3)) ∧ (a < 0 → -(g x 0 3 / g x 3 3) < 0)) ∧
    -- `a ↦ -a` with `φ ↦ -φ` is a symmetry
    (∀ x : Fin 4 → ℝ,
      (diagonal ![1, 1, 1, -1])ᵀ * kerrMetric M (-a) (Function.update x 3 (-x 3)) *
        diagonal ![1, 1, 1, -1] = g x) ∧
    -- zeros of `Σ`: for `a ≠ 0`, the ring `r = 0`, `θ = π/2`, a curvature singularity
    (a ≠ 0 → ∀ r θ : ℝ, θ ∈ Ioo 0 π → (kerrSigma a r θ = 0 ↔ r = 0 ∧ θ = π / 2)) ∧
    (a ≠ 0 → ∀ t φ : ℝ,
      Tendsto (fun r : ℝ => coordKretschmann g ![t, r, π / 2, φ]) (𝓝[≠] 0) atTop) ∧
    (a = 0 → ∀ r θ : ℝ, kerrSigma a r θ = r ^ 2 ∧ (kerrSigma a r θ = 0 ↔ r = 0)) ∧
    -- zeros of `Δ`
    (a ≠ 0 → |a| ≤ M → ∀ r : ℝ,
      kerrDelta M a r = 0 ↔ r = M + √(M ^ 2 - a ^ 2) ∨ r = M - √(M ^ 2 - a ^ 2)) ∧
    (a ≠ 0 → M < |a| → ∀ r : ℝ, kerrDelta M a r ≠ 0) ∧
    (a = 0 → ∀ r : ℝ, kerrDelta M a r = r * (r - 2 * M)) ∧
    -- the zeros of `Δ` are coordinate singularities
    (∀ i j, ContDiffOn ℝ ∞ (fun y => kerrMetricIngoing M a y i j)
      {y | y 2 ∈ Ioo 0 π ∧ kerrSigma a (y 1) (y 2) ≠ 0}) ∧
    (∀ y : Fin 4 → ℝ, y 2 ∈ Ioo 0 π → kerrSigma a (y 1) (y 2) ≠ 0 →
      IsLorentzian (kerrMetricIngoing M a y)) ∧
    (∀ x ∈ kerrChart M a, ∀ y : Fin 4 → ℝ, y 1 = x 1 → y 2 = x 2 →
      let D := kerrDelta M a (x 1)
      let Jac : Matrix (Fin 4) (Fin 4) ℝ :=
        !![1, (x 1 ^ 2 + a ^ 2) / D, 0, 0;
           0, 1, 0, 0;
           0, 0, 1, 0;
           0, a / D, 0, 1]
      Jacᵀ * kerrMetricIngoing M a y * Jac = g x) ∧
    -- for `a = 0`, the Kretschmann scalar and the curvature singularity at `r = 0`
    (a = 0 → (∀ x ∈ kerrChart M a, coordKretschmann g x = 48 * M ^ 2 / x 1 ^ 6) ∧
      ∀ t θ φ : ℝ, θ ∈ Ioo 0 π →
        Tendsto (fun r : ℝ => coordKretschmann g ![t, r, θ, φ]) (𝓝[≠] 0) atTop) := by
  intro g J η IsLorentzian
  refine ⟨isOpen_kerrChart M a, contDiffOn_kerrMetric M a,
    fun x hx => isLorentzian_kerrMetric M a hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    contDiffOn_kerrMetricIngoing M a,
    fun y hθ hS => isLorentzian_kerrMetricIngoing M a hθ hS,
    fun x hx y hy1 hy2 => kerrMetricIngoing_pullback M a hx hy1 hy2, ?_⟩
  · -- Killing translations
    intro x s
    exact ⟨by simp [g, kerrMetric], by simp [g, kerrMetric]⟩
  · -- Killing derivatives
    intro x _ i j
    exact ⟨fderiv_single_eq_zero_of_const 0 fun s => by simp [g, kerrMetric],
      fderiv_single_eq_zero_of_const 3 fun s => by simp [g, kerrMetric]⟩
  · -- Asymptotics of g_tt and g_tφ
    intro t θ φ
    constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨2 * M * a ^ 2 * cos θ ^ 2, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr
      have hS_pos : 0 < kerrSigma a r θ := by
        unfold kerrSigma; nlinarith [sq_nonneg (a * cos θ)]
      have hdiff : g ![t, r, θ, φ] 0 0 - (-1 + 2 * M / r) =
          -(2 * M * a ^ 2 * cos θ ^ 2) / (r * kerrSigma a r θ) := by
        simp only [g, kerrMetric, kerrSigma, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hS_pos ⊢
        field_simp [hr_pos.ne', hS_pos.ne']; ring
      rw [hdiff, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2 * M * a ^ 2 * cos θ ^ 2),
        abs_of_pos (mul_pos hr_pos hS_pos), Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr_pos)), div_le_iff₀ (mul_pos hr_pos hS_pos)]
      have hS_ge : r ^ 2 ≤ kerrSigma a r θ := by
        unfold kerrSigma; linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (cos θ))]
      have h1 : 1 ≤ r * kerrSigma a r θ / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
        nlinarith [sq_pos_of_pos hr_pos]
      have h2 : 2 * M * a ^ 2 * cos θ ^ 2 ≤
          2 * M * a ^ 2 * cos θ ^ 2 * (r * kerrSigma a r θ / r ^ 2) :=
        le_mul_of_one_le_right (by positivity) h1
      calc
        2 * M * a ^ 2 * cos θ ^ 2
            ≤ 2 * M * a ^ 2 * cos θ ^ 2 * (r * kerrSigma a r θ / r ^ 2) := h2
        _ = 2 * M * a ^ 2 * cos θ ^ 2 * (r ^ 2)⁻¹ * (r * kerrSigma a r θ) := by
            rw [div_eq_mul_inv]; ring
    · rw [Asymptotics.isBigO_iff]
      refine ⟨2 * |J| * a ^ 2 * cos θ ^ 2 * sin θ ^ 2, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr
      have hS_pos : 0 < kerrSigma a r θ := by
        unfold kerrSigma; nlinarith [sq_nonneg (a * cos θ)]
      have hdiff : g ![t, r, θ, φ] 0 3 - (-(2 * J * sin θ ^ 2 / r)) =
          2 * J * a ^ 2 * cos θ ^ 2 * sin θ ^ 2 / (r * kerrSigma a r θ) := by
        simp only [g, J, kerrMetric, Matrix.of_apply,
          vec4_apply_0, vec4_apply_1, vec4_apply_2, vec4_apply_3]
        field_simp [hr_pos.ne', hS_pos.ne']
        simp only [kerrSigma]
        ring
      rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hr_pos hS_pos),
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr_pos)),
        div_le_iff₀ (mul_pos hr_pos hS_pos)]
      have habs : |2 * J * a ^ 2 * cos θ ^ 2 * sin θ ^ 2| =
          2 * |J| * a ^ 2 * cos θ ^ 2 * sin θ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg a),
          abs_of_nonneg (sq_nonneg (cos θ)), abs_of_nonneg (sq_nonneg (sin θ))]
      rw [habs]
      have hS_ge : r ^ 2 ≤ kerrSigma a r θ := by
        unfold kerrSigma; linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (cos θ))]
      have h1 : 1 ≤ r * kerrSigma a r θ / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
        nlinarith [sq_pos_of_pos hr_pos]
      have h2 := le_mul_of_one_le_right
        (by positivity : 0 ≤ 2 * |J| * a ^ 2 * cos θ ^ 2 * sin θ ^ 2) h1
      calc
        2 * |J| * a ^ 2 * cos θ ^ 2 * sin θ ^ 2
            ≤ 2 * |J| * a ^ 2 * cos θ ^ 2 * sin θ ^ 2 * (r * kerrSigma a r θ / r ^ 2) := h2
        _ = 2 * |J| * a ^ 2 * cos θ ^ 2 * sin θ ^ 2 * (r ^ 2)⁻¹ * (r * kerrSigma a r θ) := by
            rw [div_eq_mul_inv]; ring
  · -- Frame-dragging sign
    intro x hx hr
    have hS_pos : 0 < kerrSigma a (x 1) (x 2) := kerrSigma_pos_of_ne_zero hx.2.1
    have hsin_pos : 0 < sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
    have hg33_pos : 0 < g x 3 3 := by
      simp only [g, kerrMetric, Matrix.of_apply, vec4_apply_3]
      positivity
    have hneg03 : -(g x 0 3) = 2 * M * a * x 1 * sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
      simp [g, kerrMetric]
    constructor
    · intro ha
      rw [← neg_div, hneg03]
      positivity
    · intro ha
      rw [← neg_div, hneg03]
      refine div_neg_of_neg_of_pos ?_ hg33_pos
      refine div_neg_of_neg_of_pos ?_ hS_pos
      have hpos : 0 < 2 * M * x 1 * sin (x 2) ^ 2 := by positivity
      nlinarith
  · -- a ↦ -a, φ ↦ -φ symmetry
    intro x
    ext i j
    simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      (simp only [g, kerrMetric, kerrSigma, kerrDelta, Matrix.of_apply, vec4_apply_0, vec4_apply_1,
        vec4_apply_2, vec4_apply_3, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
       ring)
  · -- Zeros of Σ for a ≠ 0
    intro ha r θ hθ
    constructor
    · intro hS
      unfold kerrSigma at hS
      have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg (a * cos θ)]
      have hcos0 : cos θ = 0 := by
        have h1 : a ^ 2 * cos θ ^ 2 = 0 := by nlinarith [sq_nonneg r, sq_nonneg (a * cos θ)]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha))
      refine ⟨hr0, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩
        linarith
      · have hpos : 0 < cos (π - θ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.2, Real.pi_pos], by linarith⟩
        rw [Real.cos_pi_sub] at hpos
        linarith
    · rintro ⟨rfl, rfl⟩
      simp [kerrSigma, Real.cos_pi_div_two]
  · -- Kerr equatorial Kretschmann divergence for a ≠ 0
    intro ha t φ
    have hD0 : kerrDelta M a 0 ≠ 0 := by
      simp [kerrDelta, pow_ne_zero 2 ha]
    have hopen : IsOpen {r : ℝ | kerrDelta M a r ≠ 0} :=
      isOpen_ne.preimage (by unfold kerrDelta; fun_prop)
    have hev : (fun r : ℝ => 48 * M ^ 2 / r ^ 6) =ᶠ[𝓝[≠] 0]
        (fun r : ℝ => coordKretschmann g ![t, r, π / 2, φ]) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hD0), self_mem_nhdsWithin] with r hDr hr
      exact (kerr_equator_kretschmann_eq M a t r φ hr hDr).symm
    exact (tendsto_48_div_r6 hM).congr' hev
  · -- Zeros of Σ for a = 0
    rintro rfl r θ
    simp [kerrSigma]
  · -- Zeros of Δ for a ≠ 0, |a| ≤ M
    intro _ haM r
    have hdisc : 0 ≤ M ^ 2 - a ^ 2 := by
      have : a ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hM]; exact haM)
      linarith
    have hsq : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hdisc
    have hfac : kerrDelta M a r =
        (r - (M + √(M ^ 2 - a ^ 2))) * (r - (M - √(M ^ 2 - a ^ 2))) := by
      unfold kerrDelta; linear_combination hsq
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · -- No zeros of Δ for a ≠ 0, M < |a|
    intro _ hMa r
    have hlt : M ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hM]; exact hMa)
    have hpos : 0 < kerrDelta M a r := by
      unfold kerrDelta; nlinarith [sq_nonneg (r - M)]
    exact hpos.ne'
  · -- Δ for a = 0
    rintro rfl r
    unfold kerrDelta; ring
  · -- Schwarzschild Kretschmann scalar and divergence at r → 0
    rintro rfl
    refine ⟨fun x hx => schw_kretschmann_eq M hx, fun t θ φ hθ => ?_⟩
    have hopen : IsOpen {r : ℝ | r - 2 * M ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    have hev : (fun r : ℝ => 48 * M ^ 2 / r ^ 6) =ᶠ[𝓝[≠] 0]
        (fun r : ℝ => coordKretschmann g ![t, r, θ, φ]) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp; linarith)),
        self_mem_nhdsWithin] with r hrm hr
      have hx : ![t, r, θ, φ] ∈ kerrChart M 0 := by
        refine ⟨hθ, ?_, ?_⟩
        · simp only [kerrSigma, vec4_apply_1, zero_pow two_ne_zero, zero_mul, add_zero]
          exact pow_ne_zero 2 hr
        · simp only [kerrDelta, vec4_apply_1, zero_pow two_ne_zero, add_zero]
          have : r ^ 2 - 2 * M * r = r * (r - 2 * M) := by ring
          rw [this]; exact mul_ne_zero hr hrm
      exact (schw_kretschmann_eq M hx).symm
    exact (tendsto_48_div_r6 hM).congr' hev

end WantedExt.Physics
