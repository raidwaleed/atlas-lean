/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic

/-!
# Pure states and orthogonal projections

For a unit column, the trace against an orthogonal effect gives the probability of that
outcome. The matrix identities themselves do not require normalization.
-/

open Matrix

namespace ProjectionTrace

variable {ι : Type*}

/-- The outer product `u uᴴ` of a complex column with its conjugate transpose. For a unit
column this is the pure-state density matrix. -/
@[expose] public noncomputable def pureState (u : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec u (star u)

variable [Fintype ι]

/-- The squared Euclidean norm of a finite complex column, the sum of the squared moduli
of its entries. -/
@[expose] public noncomputable def mass (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

/-- For a finite complex column `u` and a self-adjoint idempotent matrix `E`, the trace
of `E` against `u uᴴ` equals both `uᴴ E u` and the squared Euclidean norm of `E u`.
In particular, if `mass u = 1`, this computes the outcome probability for each orthogonal
effect in a projective measurement of the pure state. -/
public theorem mass_eq_trace_of_orthogonal_effect (u : ι → ℂ) (E : Matrix ι ι ℂ)
    (hE : Eᴴ = E) (hIdem : E * E = E) :
    trace (E * pureState u) = star u ⬝ᵥ (E *ᵥ u) ∧
    trace (E * pureState u) = (mass (E *ᵥ u) : ℂ) := by
  rw [pureState, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  refine ⟨rfl, ?_⟩
  calc
    _ = star (E *ᵥ u) ⬝ᵥ (E *ᵥ u) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hE, hIdem]
    _ = _ := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', mass,
        Complex.ofReal_sum, Complex.ofReal_pow]

/-- For a finite complex unit column `u` and a self-adjoint idempotent matrix `E`, the
trace of `E` against the pure state `u uᴴ` equals `uᴴ E u` and the squared norm of `E u`.
Normalization makes this trace an outcome probability but is not needed for the identity. -/
public theorem trace_pureState_of_unit (u : ι → ℂ) (_hu : mass u = 1) (E : Matrix ι ι ℂ)
    (hE : Eᴴ = E) (hIdem : E * E = E) :
    trace (E * pureState u) = star u ⬝ᵥ (E *ᵥ u) ∧
    trace (E * pureState u) = (mass (E *ᵥ u) : ℂ) :=
  mass_eq_trace_of_orthogonal_effect u E hE hIdem

end ProjectionTrace
