/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Path
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Matrix

/-!
# Unitary paths in finite dimension

`MathlibExt.finite_dimensional_unitary_path` joins the identity to any unitary operator
by varying the phases in an orthonormal eigenbasis.
-/

open Matrix

namespace MathlibExt

/-- **A unitary path from the identity.** On a finite-dimensional complex inner product space
$E$, every unitary operator $U$ is the endpoint of an operator-norm continuous path of unitary
operators on $[0,1]$ starting at the identity. The `CompleteSpace` instance used to form the
adjoint is automatic in finite dimension. -/
public theorem finite_dimensional_unitary_path {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (U : unitary (E →L[ℂ] E)) : Nonempty (Path (1 : unitary (E →L[ℂ] E)) U) := by
  let n := Fin (Module.finrank ℂ E)
  let e : Matrix n n ℂ ≃⋆ₐ[ℂ] (E →L[ℂ] E) :=
    Matrix.toEuclideanCLM.trans (stdOrthonormalBasis ℂ E).repr.symm.conjStarAlgEquiv
  obtain ⟨P, hP, d, hD⟩ := exists_unitary_diagonal_of_isStarNormal
    (isStarNormal_of_mem_unitary (Unitary.map_mem e.symm U.property))
  -- In the new coordinates the inverse equivalence sends U to P* e⁻¹(U) P.
  let φ := (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) ⟨P, hP⟩).trans e
  have heq : φ.symm U.val = diagonal d := hD
  have hd : diagonal d ∈ unitary (Matrix n n ℂ) := heq ▸ Unitary.map_mem φ.symm U.property
  have hnorm (i : n) : ‖d i‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Pi.mem_unitary_iff.mp (diagonal_mem_unitary.mp hd) i)
  let v (t : unitInterval) (i : n) := Complex.exp (((t : ℝ) * (d i).arg : ℝ) * Complex.I)
  have hv (t : unitInterval) : diagonal (v t) ∈ unitary (Matrix n n ℂ) := by
    refine diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ ?_)
    have hn : ‖v t i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h : v t i * star (v t i) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
        Complex.ofReal_one]
    exact ⟨(mul_comm _ _).trans h, h⟩
  have h0 : diagonal (v 0) = 1 := by simp [v, diagonal_one]
  have h1 : v 1 = d := by
    funext i
    simpa [v, hnorm i] using Complex.norm_mul_exp_arg_mul_I (d i)
  have hc : Continuous φ := φ.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hvc : Continuous v := continuous_pi fun i ↦ by unfold v; fun_prop
  refine ⟨{ toFun := fun t ↦ ⟨φ (diagonal (v t)), Unitary.map_mem φ (hv t)⟩
            continuous_toFun := (hc.comp hvc.matrix_diagonal).subtype_mk _
            source' := Subtype.ext ((congrArg φ h0).trans (map_one φ))
            target' := Subtype.ext ?_ }⟩
  change φ (diagonal (v 1)) = U.val
  rw [h1, ← heq, φ.apply_symm_apply]

end MathlibExt
