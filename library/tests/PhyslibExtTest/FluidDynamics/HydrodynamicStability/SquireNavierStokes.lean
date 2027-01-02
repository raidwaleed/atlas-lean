/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.HydrodynamicStability.SquireNavierStokes
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Checks for the reduction of non-decaying modes to two-dimensional ones

## i. Overview

Applications of the public results of
`PhyslibExt.FluidDynamics.HydrodynamicStability.SquireNavierStokes`, an explicit mode with zero
wall-normal velocity, and the axioms used. No new public results are introduced here; the only
auxiliary lemma, on the sine, is private.

## ii. Key results

- For a `NavierStokesMode` on `[a, b]` with wavenumbers `(3, 4)` at Reynolds number `10` and
  `0 < c.im`, there are a streamwise velocity and a pressure that, with the same `v` and zero
  spanwise velocity, form a mode with wavenumbers `(5, 0)` at Reynolds number `6`, for the same
  `U` and `c`.
- For any `a`, `b`, `U` and real `R`: if `R` is at most every Reynolds number with an unstable
  two-dimensional mode, then `R` is at most every Reynolds number with an unstable mode.
- The first item with `c.im = 0` in place of `0 < c.im`.
- For a `NavierStokesMode` with wavenumbers `α` and `β` at Reynolds number `Re`, with
  `0 ≤ c.im` and `β ≠ 0`: `α * Re / √(α ^ 2 + β ^ 2) < Re`.
- The second item for neutral modes, `c.im = 0`, in place of unstable ones.
- For any `a`, `b` and `U`: the Reynolds numbers with a non-decaying mode are those with an
  unstable mode together with those with a neutral mode.
- For any `U`: on the degenerate interval `[0, 0]` there is no neutral mode, and the infimum of
  the empty set of their Reynolds numbers is `0` by the convention for `sInf` on `ℝ`.
- For the profile `U = 0` on `[0, π]`, with wavenumbers `(1, 0)`, Reynolds number `1` and phase
  speed `-2 * i`, so `c.im < 0`: the fields `u = 0`, `v = 0`, `w = sin`, `p = 0` form a
  `NavierStokesMode`. Its wall-normal velocity is identically zero, so the hypothesis `0 ≤ c.im`
  of `NavierStokesMode.exists_v_ne_zero` cannot be dropped.
- `#print axioms` for eight public results of the module.

## iii. Table of contents

- A. Reduction to two-dimensional modes
- B. A damped mode without wall-normal velocity
- C. Axioms
-/

open Set
open FluidDynamics.HydrodynamicStability

namespace PhyslibExtTest.FluidDynamics.HydrodynamicStability.SquireNavierStokes

/-! ### A. Reduction to two-dimensional modes -/

/-- An unstable mode with wavenumbers `(3, 4)` at Reynolds number `10` gives a mode with wavenumbers
`(5, 0)` at Reynolds number `6`, on the same interval `[a, b]` and with the same profile `U`, phase
speed `c` and wall-normal velocity `v`. -/
example {a b : ℝ} {U : ℝ → ℝ} {c : ℂ} {u v w p : ℝ → ℂ}
    (h : NavierStokesMode a b 3 4 10 U c u v w p) (hc : 0 < c.im) :
    ∃ u₂ p₂ : ℝ → ℂ, NavierStokesMode a b 5 0 6 U c u₂ v (fun _ => 0) p₂ := by
  have h5 : √((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h6 : (3 : ℝ) * 10 / 5 = 6 := by norm_num
  have h2 := (h.squire hc).1
  rw [h5, h6] at h2
  exact ⟨_, _, h2⟩

/-- If `R` is at most every Reynolds number with an unstable two-dimensional mode, then `R` is at
most every Reynolds number with an unstable mode. -/
example {a b R : ℝ} {U : ℝ → ℝ} (hR : ∀ Re ∈ unstableReynoldsTwoDim a b U, R ≤ Re) :
    ∀ Re ∈ unstableReynolds a b U, R ≤ Re := fun _ h =>
  have ⟨_, h2, hle⟩ := exists_mem_unstableReynoldsTwoDim_le h
  (hR _ h2).trans hle

/-- A neutral mode with wavenumbers `(3, 4)` at Reynolds number `10` gives a mode with wavenumbers
`(5, 0)` at Reynolds number `6`, on the same interval `[a, b]` and with the same profile `U`, phase
speed `c` and wall-normal velocity `v`. -/
example {a b : ℝ} {U : ℝ → ℝ} {c : ℂ} {u v w p : ℝ → ℂ}
    (h : NavierStokesMode a b 3 4 10 U c u v w p) (hc : c.im = 0) :
    ∃ u₂ p₂ : ℝ → ℂ, NavierStokesMode a b 5 0 6 U c u₂ v (fun _ => 0) p₂ := by
  have h5 : √((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h6 : (3 : ℝ) * 10 / 5 = 6 := by norm_num
  have h2 := (h.squire_of_im_nonneg hc.ge).1
  rw [h5, h6] at h2
  exact ⟨_, _, h2⟩

/-- For a mode with `0 ≤ c.im` and `β ≠ 0`, the number `α * Re / √(α ^ 2 + β ^ 2)` is strictly less
than `Re`. -/
example {a b α β Re : ℝ} {U : ℝ → ℝ} {c : ℂ} {u v w p : ℝ → ℂ}
    (h : NavierStokesMode a b α β Re U c u v w p) (hc : 0 ≤ c.im) (hβ : β ≠ 0) :
    α * Re / √(α ^ 2 + β ^ 2) < Re :=
  (h.squire_of_im_nonneg hc).2.2 hβ

/-- If `R` is at most every Reynolds number with a neutral two-dimensional mode, then `R` is at most
every Reynolds number with a neutral mode. -/
example {a b R : ℝ} {U : ℝ → ℝ} (hR : ∀ Re ∈ neutralReynoldsTwoDim a b U, R ≤ Re) :
    ∀ Re ∈ neutralReynolds a b U, R ≤ Re := fun _ h =>
  have ⟨_, h2, hle⟩ := exists_mem_modeReynoldsTwoDim_le (fun _ hc => ge_of_eq hc) h
  (hR _ h2).trans hle

/-- A Reynolds number with an unstable or a neutral mode is one with a non-decaying mode, and
conversely. -/
example {a b : ℝ} {U : ℝ → ℝ} :
    nonDecayingReynolds a b U = unstableReynolds a b U ∪ neutralReynolds a b U := by
  ext Re
  constructor
  · rintro ⟨α, β, c, u, v, w, p, h, hc⟩
    rcases (show 0 ≤ c.im from hc).lt_or_eq with hc | hc
    · exact Or.inl ⟨α, β, c, u, v, w, p, h, hc⟩
    · exact Or.inr ⟨α, β, c, u, v, w, p, h, hc.symm⟩
  · rintro (⟨α, β, c, u, v, w, p, h, hc⟩ | ⟨α, β, c, u, v, w, p, h, hc⟩)
    · exact ⟨α, β, c, u, v, w, p, h, le_of_lt hc⟩
    · exact ⟨α, β, c, u, v, w, p, h, ge_of_eq hc⟩

/-- On the degenerate interval `[0, 0]` there is no neutral mode, and the infimum of the empty set
of their Reynolds numbers is `0` by convention. -/
example (U : ℝ → ℝ) : neutralReynolds 0 0 U = ∅ ∧ sInf (neutralReynolds 0 0 U) = 0 := by
  have h : neutralReynolds 0 0 U = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro Re ⟨α, β, c, u, v, w, p, h, -⟩
    exact lt_irrefl _ h.lt
  exact ⟨h, by rw [h, Real.sInf_empty]⟩

/-! ### B. A damped mode without wall-normal velocity -/

/-- For `y ∈ [0, π]`, the second derivative within `[0, π]` at `y` of the sine, as a complex-valued
function, is `-sin y`. -/
private lemma iteratedDerivWithin_two_sin {y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    iteratedDerivWithin 2 (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) (Icc 0 Real.pi) y
      = -((Real.sin y : ℝ) : ℂ) := by
  have hI := uniqueDiffOn_Icc Real.pi_pos
  have h1 : EqOn (derivWithin (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) (Icc 0 Real.pi))
      (fun x => ((Real.cos x : ℝ) : ℂ)) (Icc 0 Real.pi) := fun x hx =>
    (Real.hasDerivAt_sin x).ofReal_comp.hasDerivWithinAt.derivWithin (hI x hx)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr h1 hy, iteratedDerivWithin_one,
    (Real.hasDerivAt_cos y).ofReal_comp.hasDerivWithinAt.derivWithin (hI y hy)]
  simp

/-- For the fluid at rest on `[0, π]`, the spanwise velocity `sin y` alone is a mode with
wavenumbers `(1, 0)` at Reynolds number `1`, with phase speed `-2 * i`. Its wall-normal velocity is
identically zero, so `NavierStokesMode` alone does not imply that `v` is not identically zero. -/
example : NavierStokesMode 0 Real.pi 1 0 1 (fun _ => 0) (-2 * Complex.I) (fun _ => 0) (fun _ => 0)
    (fun y => ((Real.sin y : ℝ) : ℂ)) (fun _ => 0) where
  lt := Real.pi_pos
  α_pos := one_pos
  re_pos := one_pos
  contDiffOn_U := contDiffOn_const
  contDiffOn_u := contDiffOn_const
  contDiffOn_v := contDiffOn_const
  contDiffOn_w := (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).contDiffOn
  contDiffOn_p := contDiffOn_const
  momentum_x := by simp
  momentum_y := by simp
  momentum_z := fun y hy => by
    rw [iteratedDerivWithin_two_sin hy]
    push_cast
    linear_combination (2 * Complex.sin y) * Complex.I_sq
  continuity := by simp
  u_left := rfl
  u_right := rfl
  v_left := rfl
  v_right := rfl
  w_left := by simp
  w_right := by simp
  exists_ne_zero := by
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp

/-! ### C. Axioms -/

#print axioms NavierStokesMode.squire_of_im_nonneg

#print axioms NavierStokesMode.squire

#print axioms sInf_modeReynoldsTwoDim

#print axioms sInf_unstableReynoldsTwoDim

#print axioms sInf_neutralReynoldsTwoDim

#print axioms sInf_nonDecayingReynoldsTwoDim

#print axioms NavierStokesMode.orrSommerfeldMode

#print axioms NavierStokesMode.orrSommerfeldMode_two_dimensional

end PhyslibExtTest.FluidDynamics.HydrodynamicStability.SquireNavierStokes
