/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Physics.TwistorIncidenceMemProjTwistorIffTwistorForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real Hermitian structure and signature $(2, 2)$ of the twistor form

On twistor space $\mathbb{T} = \mathbb{C}^4$, a twistor $Z = (\omega^A, \pi_{A'})$ has twistor
form $\Sigma(Z) = \omega^A \bar{\pi}_A + \pi_{A'} \bar{\omega}^{A'}$. This module establishes
that $\Sigma(Z)$ is real and equal to $2 \operatorname{Re}(\omega^A \bar{\pi}_A)$, that it is
represented by a $4 \times 4$ Hermitian matrix $H$ congruent over $\mathbb{C}$ to
$\operatorname{diag}(1, 1, -1, -1)$ (signature $(2, 2)$), and that it has bidegree $(1, 1)$
under complex scalar multiplication: $\Sigma(\lambda Z) = \lambda \bar{\lambda} \Sigma(Z)$.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

@[expose] public section

namespace WantedExt.Physics

open Matrix ComplexConjugate

private def twistorFormMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

private noncomputable def twistorFormCongruence : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 1, 0;
     0, 1, 0, 1;
     (2 : ℂ)⁻¹, 0, -(2 : ℂ)⁻¹, 0;
     0, (2 : ℂ)⁻¹, 0, -(2 : ℂ)⁻¹]

private noncomputable def twistorFormCongruenceInv : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(2 : ℂ)⁻¹, 0, 1, 0;
     0, (2 : ℂ)⁻¹, 0, 1;
     (2 : ℂ)⁻¹, 0, -1, 0;
     0, (2 : ℂ)⁻¹, 0, -1]

private lemma twistorForm_eq_two_re (Z : Fin 4 → ℂ) :
    twistorForm Z =
      ((2 * (∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A)).re : ℝ) : ℂ) := by
  set w : ℂ := ∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A)
  have hconj : ∑ A : Fin 2, twistorPi Z A * conj (twistorOmega Z A) = conj w := by
    simp only [w, map_sum, map_mul, Complex.conj_conj, mul_comm]
  have hform : twistorForm Z = w + conj w := by
    simp only [twistorForm, w, hconj]
  rw [hform, Complex.add_conj]

private lemma twistorFormMatrix_isHermitian : twistorFormMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistorFormMatrix, Matrix.conjTranspose_apply]

private lemma twistorForm_eq_quadForm (Z : Fin 4 → ℂ) :
    twistorForm Z = star Z ⬝ᵥ (twistorFormMatrix *ᵥ Z) := by
  have hlhs : twistorForm Z =
      Z 0 * conj (Z 2) + Z 1 * conj (Z 3) + (Z 2 * conj (Z 0) + Z 3 * conj (Z 1)) := by
    simp [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two]
  have hrhs : star Z ⬝ᵥ (twistorFormMatrix *ᵥ Z) =
      conj (Z 0) * Z 2 + conj (Z 1) * Z 3 + conj (Z 2) * Z 0 + conj (Z 3) * Z 1 := by
    simp [twistorFormMatrix, dotProduct, mulVec, Fin.sum_univ_four, Complex.star_def]
  rw [hlhs, hrhs]
  ring

private lemma twistorFormCongruence_isUnit : IsUnit twistorFormCongruence := by
  refine ⟨⟨twistorFormCongruence, twistorFormCongruenceInv, ?_, ?_⟩, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twistorFormCongruence, twistorFormCongruenceInv, Matrix.mul_apply,
        Fin.sum_univ_four] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twistorFormCongruence, twistorFormCongruenceInv, Matrix.mul_apply,
        Fin.sum_univ_four] <;>
      norm_num

private lemma twistorFormCongruence_diag :
    twistorFormCongruenceᴴ * twistorFormMatrix * twistorFormCongruence =
      diagonal ![1, 1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistorFormCongruence, twistorFormMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, map_ofNat] <;>
    norm_num

private lemma twistorForm_smul (c : ℂ) (Z : Fin 4 → ℂ) :
    twistorForm (c • Z) = c * conj c * twistorForm Z := by
  simp only [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, map_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **The twistor form is a real Hermitian form of signature `(2, 2)` and bidegree `(1, 1)`.**
On twistor space `𝕋 = ℂ⁴`, with `Z = (ω^A, π_{A'})` and `Σ(Z) = ω^A π̄_A + π_{A'} ω̄^{A'}`:
`Σ(Z)` is real and `Σ(Z) = 2 Re(ω^A π̄_A)`; `Σ(Z) = Z^† H Z` for a Hermitian matrix `H` that is
congruent, `S^† H S = diag(1, 1, -1, -1)` with `S` invertible, to the standard form of signature
`(2, 2)`; and `Σ(λ Z) = λ λ̄ Σ(Z)` for `λ ∈ ℂ`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem twistorForm_real_hermitian_bidegree :
    (∀ Z : Fin 4 → ℂ, (twistorForm Z).im = 0 ∧
      twistorForm Z = ((2 * (∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A)).re : ℝ) : ℂ)) ∧
    (∃ H : Matrix (Fin 4) (Fin 4) ℂ, H.IsHermitian ∧
      (∀ Z : Fin 4 → ℂ, twistorForm Z = star Z ⬝ᵥ (H *ᵥ Z)) ∧
      ∃ S : Matrix (Fin 4) (Fin 4) ℂ, IsUnit S ∧ Sᴴ * H * S = diagonal ![1, 1, -1, -1]) ∧
    ∀ (c : ℂ) (Z : Fin 4 → ℂ), twistorForm (c • Z) = c * conj c * twistorForm Z := by
  refine ⟨fun Z => ?_, ?_, twistorForm_smul⟩
  · have h := twistorForm_eq_two_re Z
    exact ⟨by rw [h]; exact Complex.ofReal_im _, h⟩
  · exact ⟨twistorFormMatrix, twistorFormMatrix_isHermitian, twistorForm_eq_quadForm,
      twistorFormCongruence, twistorFormCongruence_isUnit, twistorFormCongruence_diag⟩

end WantedExt.Physics
