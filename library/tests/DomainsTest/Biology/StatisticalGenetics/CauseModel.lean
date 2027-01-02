/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CauseModel
import Mathlib.Tactic

/-!
# Tests of the CAUSE model

The two components of `causeLikelihood` have the means of the structural model with `Z = 1` and
`Z = 0`; with `q = 0` and `θ = 0` the structural model is the proportionality `β_Y = γ β_M` of
inverse-variance-weighted Mendelian randomization, and the likelihood is the single normal
component with that mean; with `q = 1` it is the shared-factor component.
-/

open Domains.Biology.StatisticalGenetics.CauseModel

namespace DomainsTest.Biology.StatisticalGenetics.CauseModel

example (γ η βM θ : ℝ) : outcomeEffect γ η βM θ true = (γ + η) * βM + θ := by
  simp [outcomeEffect]; ring

example (γ η βM θ : ℝ) : outcomeEffect γ η βM θ false = γ * βM + θ := by
  simp [outcomeEffect]

-- No shared factor and no uncorrelated pleiotropy: `β_Y = γ β_M`.
example (γ η βM : ℝ) : outcomeEffect γ η βM 0 false = γ * βM := by
  simp [outcomeEffect]

example (bM bY sM sY ρ βM γ η : ℝ) :
    causeLikelihood bM bY sM sY ρ βM 0 γ η 0 =
      MetaMathlibExt.multivariateGaussianPDFReal !₂[βM, γ * βM]
        (overlapCovariance sM sY ρ) !₂[bM, bY] := by
  simp [causeLikelihood]

example (bM bY sM sY ρ βM θ γ η : ℝ) :
    causeLikelihood bM bY sM sY ρ βM θ γ η 1 =
      MetaMathlibExt.multivariateGaussianPDFReal !₂[βM, (γ + η) * βM + θ]
        (overlapCovariance sM sY ρ) !₂[bM, bY] := by
  simp [causeLikelihood]

-- The covariance matrix is symmetric.
example (sM sY ρ : ℝ) : (overlapCovariance sM sY ρ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [overlapCovariance, Matrix.transpose_apply]

end DomainsTest.Biology.StatisticalGenetics.CauseModel
