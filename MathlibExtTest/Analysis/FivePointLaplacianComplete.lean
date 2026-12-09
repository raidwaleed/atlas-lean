/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FivePointLaplacianComplete

/-! # Tests for `MathlibExt.Analysis.FivePointLaplacianComplete` -/

open MathlibExt.Analysis.Numerical.FivePointLaplacian

namespace MathlibExtTest.Analysis.FivePointLaplacianComplete

/-- Positive nonzero test: for `N = 3` (`4` interior points, `h = 1/3`, `h⁻² = 9`),
`exists_rowMajor_dirichletMatrix` produces the row-major enumeration `e : Fin 4 ≃ interiorMesh 3`
and the symmetric, negative-definite, 5-point matrix `A` with explicit nonzero diagonal entry
`A 0 0 = -36`, adjacent entry `A 0 1 = 9`, and zero corner entry `A 0 3 = 0`. -/
theorem test_fivePointLaplacian_positive_N3 :
    ∃ e : Fin ((3 - 1) ^ 2) ≃ ↥(interiorMesh 3),
      (e 0).val = (1, 1) ∧ (e 1).val = (2, 1) ∧
      (e 2).val = (1, 2) ∧ (e 3).val = (2, 2) ∧
      let A : Matrix (Fin ((3 - 1) ^ 2)) (Fin ((3 - 1) ^ 2)) ℝ :=
        fun i j => fivePointLaplacian 3
          (fun q => if q.val = (e j).val then 1 else 0) (e i)
      A.IsSymm ∧ (-A).PosDef ∧ A 0 0 = -36 ∧ A 0 1 = 9 ∧ A 0 3 = 0 := by
  rcases exists_rowMajor_dirichletMatrix 3 (by decide) with
    ⟨e, he, hSymm, hPosDef, _, _, _⟩
  refine ⟨e, he 0, he 1, he 2, he 3, hSymm, hPosDef, ?_, ?_, ?_⟩
  · simp only [fivePointLaplacian_apply, he 0]
    norm_num
  · simp only [fivePointLaplacian_apply, he 0, he 1]
    norm_num
  · simp only [fivePointLaplacian_apply, he 0, he 3]
    norm_num

/-- Genuine negative boundary test: for `N = 2` (single interior point `(1, 1)`, `h = 1/2`),
the discrete Laplacian matrix `A` is negative definite (`(-A).PosDef`), NOT positive definite
(`¬ A.PosDef` since `A 0 0 = -16 < 0`), and dropping the boundary condition `u = g` (`g = 1`,
`u = 0`) refutes `IsDiscreteDirichletSolution 2 0 1 0`. -/
theorem test_fivePointLaplacian_negative_sign_and_boundary :
    ∃ e : Fin ((2 - 1) ^ 2) ≃ ↥(interiorMesh 2),
      let A : Matrix (Fin ((2 - 1) ^ 2)) (Fin ((2 - 1) ^ 2)) ℝ :=
        fun i j => fivePointLaplacian 2
          (fun q => if q.val = (e j).val then 1 else 0) (e i)
      ¬ A.PosDef ∧
      ¬ IsDiscreteDirichletSolution 2 (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
  rcases exists_rowMajor_dirichletMatrix 2 (by decide) with
    ⟨e, he, _, _, _, _, hEquiv⟩
  refine ⟨e, ?_, ?_⟩
  · intro hpd
    have hne : (fun _ : Fin ((2 - 1) ^ 2) => (1 : ℝ)) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 (0 : Fin ((2 - 1) ^ 2))
      norm_num at h1
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    have hA00 : fivePointLaplacian 2
        (fun q => if q.val = (e 0).val then 1 else 0) (e 0) = -16 := by
      simp only [fivePointLaplacian_apply, he 0]
      norm_num
    simp only [dotProduct, Matrix.mulVec, star_trivial] at hpos
    have h0 : ∀ x : Fin ((2 - 1) ^ 2), x = 0 := fun x => Fin.ext (by omega)
    rw [Finset.sum_eq_single (0 : Fin ((2 - 1) ^ 2)) (fun x _ hx => (hx (h0 x)).elim) (by simp),
      Finset.sum_eq_single (0 : Fin ((2 - 1) ^ 2)) (fun x _ hx => (hx (h0 x)).elim) (by simp),
      hA00] at hpos
    linarith
  · intro hsol
    have hBdy := (hEquiv (fun _ => 0) (fun _ => 1) (fun _ => 0)).mp hsol |>.1
    have hp : ((0 : ℤ), (1 : ℤ)) ∈ boundaryMesh 2 := by
      rw [mem_boundaryMesh_iff]; omega
    have h01 := hBdy ⟨(0, 1), hp⟩
    norm_num at h01

end MathlibExtTest.Analysis.FivePointLaplacianComplete
