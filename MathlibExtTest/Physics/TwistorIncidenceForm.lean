/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Physics.TwistorIncidenceForm

/-! # Tests for `twistorForm_real_hermitian_bidegree`

Focused positive nonzero evaluations of Penrose's twistor form theorem together with genuine
negative boundary checks confirming that signature $(2, 2)$ is indefinite (not positive
semidefinite) and that the scaling law has bidegree $(1, 1)$ rather than holomorphic degree $2$.
-/

namespace WantedExt.Physics.Test

open Matrix ComplexConjugate

/-- Positive nonzero test: on the concrete twistor $Z = (1, 2, 3, 4)$ and scalar
$c = 2 + i$, the twistor form is real and equals $22 \neq 0$, is represented by a Hermitian
matrix congruent to $\operatorname{diag}(1, 1, -1, -1)$, and scales to $110 \neq 0$. -/
example :
    let Z : Fin 4 → ℂ := ![1, 2, 3, 4]
    let c : ℂ := 2 + Complex.I
    (twistorForm Z).im = 0 ∧
    twistorForm Z = 22 ∧
    twistorForm Z ≠ 0 ∧
    twistorForm (c • Z) = 110 ∧
    ∃ H : Matrix (Fin 4) (Fin 4) ℂ, H.IsHermitian ∧
      twistorForm Z = star Z ⬝ᵥ (H *ᵥ Z) ∧
      ∃ S : Matrix (Fin 4) (Fin 4) ℂ, IsUnit S ∧ Sᴴ * H * S = diagonal ![1, 1, -1, -1] := by
  intro Z c
  obtain ⟨hreal, ⟨H, hH, hquad, S, hSu, hSdiag⟩, hsmul⟩ := twistorForm_real_hermitian_bidegree
  have hZ : twistorForm Z = 22 := by
    have h1 : twistorForm Z = 1 * 3 + 2 * 4 + (3 * 1 + 4 * 2) := by
      simp [Z, twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two, map_ofNat]
    rw [h1]
    norm_num
  have hcZ : twistorForm (c • Z) = 110 := by
    rw [hsmul, hZ]
    simp only [c, map_add, map_ofNat, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  exact ⟨(hreal Z).1, hZ, by rw [hZ]; norm_num, hcZ,
    ⟨H, hH, hquad Z, S, hSu, hSdiag⟩⟩

/-- Negative boundary test 1 (indefiniteness of signature $(2, 2)$): the twistor form is not
positive semidefinite, taking strictly negative real value $-2$ on $Z = (1, 0, -1, 0)$. -/
example : ¬ (∀ Z : Fin 4 → ℂ, 0 ≤ (twistorForm Z).re) := by
  intro h
  have hneg := h ![1, 0, -1, 0]
  have hval : twistorForm ![1, 0, -1, 0] = -2 := by
    have h1 : twistorForm ![1, 0, -1, 0] = 1 * (-1) + 0 * 0 + ((-1) * 1 + 0 * 0) := by
      simp [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two]
    rw [h1]
    norm_num
  have hre : ((-2 : ℂ)).re = -2 := by norm_num
  rw [hval, hre] at hneg
  linarith

/-- Negative boundary test 2 (bidegree $(1, 1)$ vs. holomorphic degree $2$): scaling by $c = i$
leaves $\Sigma(Z)$ invariant rather than multiplying by $c^2 = -1$. -/
example : ¬ (∀ (c : ℂ) (Z : Fin 4 → ℂ), twistorForm (c • Z) = c ^ 2 * twistorForm Z) := by
  intro h
  have h1 := h Complex.I ![1, 0, 1, 0]
  have h2 := twistorForm_real_hermitian_bidegree.2.2 Complex.I ![1, 0, 1, 0]
  have hval : twistorForm ![1, 0, 1, 0] = 2 := by
    simp only [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_one, map_zero]
    norm_num
  rw [h2, hval] at h1
  simp only [Complex.conj_I, sq] at h1
  have hcontra : (2 : ℂ) = -2 := by
    linear_combination h1 + 4 * Complex.I_mul_I
  norm_num at hcontra

end WantedExt.Physics.Test
