/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bulk and shear moduli from Young's modulus and Poisson's ratio

This module proves `isotropic_elastic_moduli`: for an isotropic linear elastic solid with Young's
modulus $Y > 0$ and Poisson's ratio $-1 < \sigma < 1/2$, the bulk modulus
$K = Y / (3(1 - 2\sigma))$ and shear modulus $\mu = Y / (2(1 + \sigma))$ are positive, govern
hydrostatic compression ($\operatorname{tr}(\varepsilon) = -P/K$), pure shear ($g = \mu\theta$),
and uniaxial strain ($s_2 = s_3 = \frac{\sigma}{1-\sigma} s_1$), uniquely parametrize all pairs
$(K, \mu) \in (0, \infty)^2$ via $Y = 9K\mu/(3K+\mu)$ and $\sigma = (3K-2\mu)/(2(3K+\mu))$, and
diverge as $\sigma \to (1/2)^-$ and $\sigma \to (-1)^+$, respectively.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 38-1 and 38-2, Eqs. (38.6)–(38.20), and
Section 39-2.
-/

open Filter Topology Matrix

namespace WantedExt.Physics

private lemma hydrostatic_matrix_eq (P : ℝ) :
    (-P) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) * diagonal (fun _ : Fin 3 => -P) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma shear_rotation_orth :
    let c : ℝ := (Real.sqrt 2)⁻¹
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![c, -c, 0; c, c, 0; 0, 0, 1]
    Qᵀ * Q = 1 := by
  intro c Q
  have hc2 : c * c = 1 / 2 := by
    simp only [c, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hc2]

private lemma shear_matrix_diag (g : ℝ) :
    let c : ℝ := (Real.sqrt 2)⁻¹
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![c, -c, 0; c, c, 0; 0, 0, 1]
    Q * diagonal ![g, -g, 0] * Qᵀ = !![0, g, 0; g, 0, 0; 0, 0, 0] := by
  intro c Q
  have hc2 : c * c = 1 / 2 := by
    simp only [c, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcg : c * g * c + c * g * c = g := by linear_combination 2 * g * hc2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three, hcg]

private lemma tendsto_bulk_atTop {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun τ : ℝ => Y / (3 * (1 - 2 * τ))) (𝓝[<] (1 / 2)) atTop := by
  have h0 : Tendsto (fun τ : ℝ => 3 * (1 - 2 * τ)) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun τ : ℝ => 3 * (1 - 2 * τ)) := by fun_prop
      have hlim := hc.tendsto (1 / 2)
      norm_num at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      change 0 < 3 * (1 - 2 * τ)
      have : τ < 1 / 2 := hτ
      linarith
  have hinv : Tendsto (fun τ : ℝ => (3 * (1 - 2 * τ))⁻¹) (𝓝[<] (1 / 2)) atTop :=
    tendsto_inv_nhdsGT_zero.comp h0
  simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hY

private lemma tendsto_shear_atTop {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun τ : ℝ => Y / (2 * (1 + τ))) (𝓝[>] (-1)) atTop := by
  have h0 : Tendsto (fun τ : ℝ => 2 * (1 + τ)) (𝓝[>] (-1)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun τ : ℝ => 2 * (1 + τ)) := by fun_prop
      have hlim := hc.tendsto (-1)
      norm_num at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      change 0 < 2 * (1 + τ)
      have : -1 < τ := hτ
      linarith
  have hinv : Tendsto (fun τ : ℝ => (2 * (1 + τ))⁻¹) (𝓝[>] (-1)) atTop :=
    tendsto_inv_nhdsGT_zero.comp h0
  simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hY

private lemma moduli_inverse_formulas {Y σ K μ : ℝ} (h1m2σ : 0 < 1 - 2 * σ) (h1pσ : 0 < 1 + σ)
    (hK : K = Y / (3 * (1 - 2 * σ))) (hμ : μ = Y / (2 * (1 + σ))) (h3Kμ : 0 < 3 * K + μ) :
    Y = 9 * K * μ / (3 * K + μ) ∧ σ = (3 * K - 2 * μ) / (2 * (3 * K + μ)) := by
  have hKeq : 3 * K * (1 - 2 * σ) = Y := by
    rw [hK]
    have h := div_mul_cancel₀ Y (by linarith : 3 * (1 - 2 * σ) ≠ 0)
    linarith
  have hμeq : 2 * μ * (1 + σ) = Y := by
    rw [hμ]
    have h := div_mul_cancel₀ Y (by linarith : 2 * (1 + σ) ≠ 0)
    linarith
  constructor
  · rw [eq_div_iff h3Kμ.ne']
    linear_combination -μ * hKeq - 3 * K * hμeq
  · rw [eq_div_iff (by linarith : 2 * (3 * K + μ) ≠ 0)]
    linear_combination hμeq - hKeq

/-- For an isotropic linear elastic solid with Young's modulus `Y > 0` and Poisson's ratio
`-1 < σ < 1/2`, let `strain` send a (symmetric, tension-positive) stress matrix to its strain
matrix, with the principal axes of strain equal to those of stress: for every orthogonal `Q`
(`Qᵀ * Q = 1`) and principal stresses `s`, the stress `Q * diagonal s * Qᵀ` has strain
`Q * diagonal ε * Qᵀ`, where `ε i = (s i - σ * (s j + s k)) / Y` for the two other indices `j`, `k`
(written `∑ j, s j - s i` for their sum). The matrices are `3 × 3` over `ℝ`, indexed by `Fin 3`
in the order `x, y, z`. Let `K = Y / (3 * (1 - 2 * σ))` and `μ = Y / (2 * (1 + σ))`. Then:

1. `K > 0` and `μ > 0`, and every hydrostatic stress `-P • 1`, `P : ℝ`, has volume strain
   `trace (strain (-P • 1)) = -P / K`.
2. Every pure shear stress `g`, with `S 0 1 = S 1 0 = g` and all other components zero, has shear
   angle `θ = 2 * strain S 0 1` with `g = μ * θ`.
3. For principal stresses `s₁ s₂ s₃` whose principal strains satisfy `ε₂ = ε₃ = 0` (uniaxial
   strain), `s₂ = s₃ = σ / (1 - σ) * s₁` and
   `s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * ε₁`.
4. Conversely `Y = 9 * K * μ / (3 * K + μ)` and `σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))`, and every
   pair of positive reals `K, μ` is the pair of moduli of exactly one `(Y, σ)` with `Y > 0` and
   `-1 < σ < 1/2`.
5. At the ends of the range the law degenerates: for fixed `Y > 0`, `K` tends to infinity as
   `σ → 1/2` from below, and `μ` tends to infinity as `σ → -1` from above.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 38-1 and 38-2, Eqs. (38.6)–(38.20), and
Section 39-2. -/
public theorem isotropic_elastic_moduli {Y σ : ℝ} (hY : 0 < Y) (hσ₁ : -1 < σ)
    (hσ₂ : σ < 1 / 2) (strain : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hHooke : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Qᵀ * Q = 1 →
      strain (Q * diagonal s * Qᵀ) =
        Q * diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) * Qᵀ) :
    let K := Y / (3 * (1 - 2 * σ))
    let μ := Y / (2 * (1 + σ))
    (0 < K ∧ 0 < μ ∧ ∀ P : ℝ, trace (strain ((-P) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = -P / K) ∧
    (∀ g : ℝ, g = μ * (2 * strain !![0, g, 0; g, 0, 0; 0, 0, 0] 0 1)) ∧
    (∀ s₁ s₂ s₃ : ℝ, strain (diagonal ![s₁, s₂, s₃]) 1 1 = 0 →
      strain (diagonal ![s₁, s₂, s₃]) 2 2 = 0 →
      s₂ = σ / (1 - σ) * s₁ ∧ s₃ = σ / (1 - σ) * s₁ ∧
      s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * strain (diagonal ![s₁, s₂, s₃]) 0 0) ∧
    (Y = 9 * K * μ / (3 * K + μ) ∧ σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))) ∧
    (∀ K' μ' : ℝ, 0 < K' → 0 < μ' → ∃! p : ℝ × ℝ, 0 < p.1 ∧ -1 < p.2 ∧ p.2 < 1 / 2 ∧
      p.1 / (3 * (1 - 2 * p.2)) = K' ∧ p.1 / (2 * (1 + p.2)) = μ') ∧
    Tendsto (fun τ : ℝ => Y / (3 * (1 - 2 * τ))) (𝓝[<] (1 / 2)) atTop ∧
    Tendsto (fun τ : ℝ => Y / (2 * (1 + τ))) (𝓝[>] (-1)) atTop := by
  intro K μ
  have h1m2σ : 0 < 1 - 2 * σ := by linarith
  have h1pσ : 0 < 1 + σ := by linarith
  have h1mσ : 0 < 1 - σ := by linarith
  have hK : 0 < K := div_pos hY (by linarith)
  have hμ : 0 < μ := div_pos hY (by linarith)
  have h1orth : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 = 1 := by simp
  refine ⟨⟨hK, hμ, ?_⟩, ?_, ?_, ?_, ?_, tendsto_bulk_atTop hY, tendsto_shear_atTop hY⟩
  · intro P
    rw [hydrostatic_matrix_eq P, hHooke 1 (fun _ => -P) h1orth]
    simp only [transpose_one, one_mul, mul_one, trace_diagonal, Fin.sum_univ_three]
    dsimp only [K]
    field_simp [hY.ne', h1m2σ.ne']
    ring
  · intro g
    let c : ℝ := (Real.sqrt 2)⁻¹
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![c, -c, 0; c, c, 0; 0, 0, 1]
    have hc2 : c * c = 1 / 2 := by
      simp only [c, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← shear_matrix_diag g, hHooke Q ![g, -g, 0] shear_rotation_orth]
    have hEntry :
        (Q * diagonal (fun i => (![g, -g, 0] i - σ * (∑ j, ![g, -g, 0] j - ![g, -g, 0] i)) / Y) *
          Qᵀ) 0 1 = g * (1 + σ) / Y := by
      have hsimp :
          (Q * diagonal (fun i => (![g, -g, 0] i - σ * (∑ j, ![g, -g, 0] j - ![g, -g, 0] i)) / Y) *
            Qᵀ) 0 1 =
            c * ((g + σ * g) / Y) * c + -(c * ((-g + -(σ * g)) / Y) * c) := by
        simp [Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three]
      rw [hsimp]
      have hring : c * ((g + σ * g) / Y) * c + -(c * ((-g + -(σ * g)) / Y) * c) =
          (c * c) * (2 * g * (1 + σ) / Y) := by ring
      rw [hring, hc2]
      ring
    rw [hEntry]
    dsimp only [μ]
    field_simp [hY.ne', h1pσ.ne']
  · intro s₁ s₂ s₃ hε₂ hε₃
    have hdiag : strain (diagonal ![s₁, s₂, s₃]) =
        diagonal (fun i =>
          (![s₁, s₂, s₃] i - σ * (∑ j, ![s₁, s₂, s₃] j - ![s₁, s₂, s₃] i)) / Y) := by
      have h := hHooke 1 ![s₁, s₂, s₃] h1orth
      simpa only [transpose_one, one_mul, mul_one] using h
    rw [hdiag] at hε₂ hε₃ ⊢
    simp only [diagonal_apply_eq, Fin.sum_univ_three, Fin.isValue,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons] at hε₂ hε₃ ⊢
    have heq2 : s₂ - σ * (s₁ + s₂ + s₃ - s₂) = 0 := by
      exact (div_eq_zero_iff.mp hε₂).resolve_right hY.ne'
    have heq3 : s₃ - σ * (s₁ + s₂ + s₃ - s₃) = 0 := by
      exact (div_eq_zero_iff.mp hε₃).resolve_right hY.ne'
    have hs23 : s₂ = s₃ := by
      have hdiff : (s₂ - s₃) * (1 + σ) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right h1pσ.ne')
    have hs2 : s₂ = σ / (1 - σ) * s₁ := by
      rw [hs23] at heq3
      have : s₃ * (1 - σ) = σ * s₁ := by linarith
      rw [hs23]
      field_simp [h1mσ.ne']
      linarith
    have hs3 : s₃ = σ / (1 - σ) * s₁ := hs23 ▸ hs2
    refine ⟨hs2, hs3, ?_⟩
    rw [hs2, hs3]
    have hε₁ : (s₁ - σ * (s₁ + σ / (1 - σ) * s₁ + σ / (1 - σ) * s₁ - s₁)) / Y =
        ((1 + σ) * (1 - 2 * σ)) / ((1 - σ) * Y) * s₁ := by
      have hnum : s₁ - σ * (s₁ + σ / (1 - σ) * s₁ + σ / (1 - σ) * s₁ - s₁) =
          ((1 + σ) * (1 - 2 * σ) * s₁) / (1 - σ) := by
        rw [eq_div_iff h1mσ.ne']
        have h1 : σ / (1 - σ) * s₁ * (1 - σ) = σ * s₁ := by
          rw [mul_right_comm, div_mul_cancel₀ _ h1mσ.ne']
        nlinarith [h1]
      rw [hnum, div_div, mul_div_right_comm]
    rw [hε₁]
    have hden1 : (1 + σ) * (1 - 2 * σ) ≠ 0 := (mul_pos h1pσ h1m2σ).ne'
    have hden2 : (1 - σ) * Y ≠ 0 := (mul_pos h1mσ hY).ne'
    rw [← mul_assoc, div_mul_div_comm, mul_comm ((1 - σ) * Y), div_self (mul_ne_zero hden1 hden2),
      one_mul]
  · exact moduli_inverse_formulas h1m2σ h1pσ rfl rfl (by linarith)
  · intro K' μ' hK' hμ'
    have h3Kμ' : 0 < 3 * K' + μ' := by linarith
    let Y' : ℝ := 9 * K' * μ' / (3 * K' + μ')
    let σ' : ℝ := (3 * K' - 2 * μ') / (2 * (3 * K' + μ'))
    have hσ'1 : -1 < σ' := by
      dsimp only [σ']
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (3 * K' + μ'))]
      linarith
    have hσ'2 : σ' < 1 / 2 := by
      dsimp only [σ']
      rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (3 * K' + μ')) (by norm_num)]
      linarith
    refine ⟨(Y', σ'), ⟨div_pos (by positivity) h3Kμ', hσ'1, hσ'2, ?_, ?_⟩, ?_⟩
    · rw [div_eq_iff (by linarith : 3 * (1 - 2 * σ') ≠ 0)]
      dsimp only [Y', σ']
      rw [div_eq_iff h3Kμ'.ne']
      have h2σ : 2 * ((3 * K' - 2 * μ') / (2 * (3 * K' + μ'))) * (3 * K' + μ') =
          3 * K' - 2 * μ' := by
        have h : 2 * ((3 * K' - 2 * μ') / (2 * (3 * K' + μ'))) * (3 * K' + μ') =
            (3 * K' - 2 * μ') / (2 * (3 * K' + μ')) * (2 * (3 * K' + μ')) := by ring
        rw [h, div_mul_cancel₀ _ (by linarith : 2 * (3 * K' + μ') ≠ 0)]
      nlinarith [h2σ]
    · rw [div_eq_iff (by linarith : 2 * (1 + σ') ≠ 0)]
      dsimp only [Y', σ']
      rw [div_eq_iff h3Kμ'.ne']
      have h2σ : 2 * ((3 * K' - 2 * μ') / (2 * (3 * K' + μ'))) * (3 * K' + μ') =
          3 * K' - 2 * μ' := by
        have h : 2 * ((3 * K' - 2 * μ') / (2 * (3 * K' + μ'))) * (3 * K' + μ') =
            (3 * K' - 2 * μ') / (2 * (3 * K' + μ')) * (2 * (3 * K' + μ')) := by ring
        rw [h, div_mul_cancel₀ _ (by linarith : 2 * (3 * K' + μ') ≠ 0)]
      nlinarith [h2σ]
    · rintro ⟨Y₀, σ₀⟩ ⟨_, hσ₀₁, hσ₀₂, hK₀, hμ₀⟩
      have hinv := moduli_inverse_formulas (by linarith : 0 < 1 - 2 * σ₀)
        (by linarith : 0 < 1 + σ₀) hK₀.symm hμ₀.symm h3Kμ'
      exact Prod.ext hinv.1 hinv.2

end WantedExt.Physics
