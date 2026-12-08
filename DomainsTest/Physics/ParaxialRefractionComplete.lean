/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ParaxialRefractionComplete
import Mathlib.Tactic.NormNum

/-! # Tests for paraxial refraction at a spherical surface -/

namespace DomainsTest.Physics.ParaxialRefractionComplete

open Filter Topology Real WantedExt.Physics

/-- Positive test: air-to-glass convex spherical surface (`n₁ = 1`, `n₂ = 3/2`, `R = 1`, `s = 4`)
has optical power `P = 1/4`, real image at `s'₀ = 6`, magnification `m = -1`, outgoing focal
distance `f' = 3`, and incoming focal distance `f = 2`. -/
example :
    Tendsto (fun h => sphericalSurfaceAbscissa 1 h -
        h / tan (sphericalRefractionAngle 1 (3 / 2) 1 4 0 h))
      (𝓝[≠] (0 : ℝ)) (𝓝 6) ∧
    (∀ a b : ℝ, HasDerivAt
      (fun t => b * t + (6 - sphericalSurfaceAbscissa 1 (b * t)) *
        tan (sphericalRefractionAngle 1 (3 / 2) 1 4 (a * t) (b * t)))
      (-a) 0) ∧
    Tendsto (fun h => sphericalSurfaceAbscissa 1 h -
        h / tan (sphericalSurfaceNormalAngle 1 h +
          arcsin ((1 : ℝ) / (3 / 2) * sin (-sphericalSurfaceNormalAngle 1 h))))
      (𝓝[≠] (0 : ℝ)) (𝓝 3) := by
  have h := paraxial_refraction_at_spherical_surface
    (n₁ := 1) (n₂ := 3 / 2) (R := 1) (s := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases h with ⟨_, _, _, hPne, _, ⟨_, _, htend_f'⟩, _⟩
  rcases hPne (by norm_num) with ⟨_, htend_s', _, _, _, hmag⟩
  refine ⟨?_, ?_, ?_⟩
  · convert htend_s' using 2; norm_num
  · intro a b
    convert hmag a b using 1
    · funext t; congr 2; norm_num
    · norm_num
  · convert htend_f' using 2; norm_num

/-- Negative boundary test: dropping `n₁ ≠ n₂` with equal indices `n₁ = n₂ = 1` (and `R = 1`,
`s = 4`) satisfies all other hypotheses, yet the outgoing focal distance formula
`f' = n₂ * R / (n₂ - n₁)` evaluates to `0` (degenerate division by zero), refuting `f' ≠ 0`. -/
example :
    ∃ (n₁ n₂ R s : ℝ), 0 < n₁ ∧ 0 < n₂ ∧ R ≠ 0 ∧ 0 < s ∧
      ¬ (n₂ * R / (n₂ - n₁) ≠ 0) := by
  refine ⟨1, 1, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

end DomainsTest.Physics.ParaxialRefractionComplete
