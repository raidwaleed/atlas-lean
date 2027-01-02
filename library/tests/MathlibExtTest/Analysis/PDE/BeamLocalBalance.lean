/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.BeamLocalBalance

/-! # Traces, finite energy, and endpoint signs for a vibrating beam -/

open BeamLocalBalance MeasureTheory Set ValueDistribution

variable {K t : ℝ} {I : Set ℝ} {u : ℝ × ℝ → ℝ} {D : ℕ → ℕ → ℝ × ℝ → ℝ}

-- No decay or prescribed endpoint data are needed to differentiate a trace.
example (h : IsSmoothHalfLineBeam K I u D) (ht : t ∈ I) :
    deriv (fun s => D 0 2 (0, s)) t = D 1 2 (0, t) := by
  simpa [iteratedDeriv_succ] using (h.trace 2).2 1 t ht

example (h : IsSmoothHalfLineBeam K I u D) (hr : RapidDecay I u) (ht : t ∈ I) :
    IntegrableOn (fun x => density K u (x, t)) (Ioi (0 : ℝ)) :=
  (h.energy_finite hr ht).1

example (h : IsSmoothHalfLineBeam K I u D) {x : ℝ} (hx : 0 < x) (ht : t ∈ I) :
    dy (density K u) (x, t) = -dx (flux K u) (x, t) :=
  eq_neg_of_add_eq_zero_left ((density_and_boundary_flux h.positive (isOpen_Ioi.prod h.open_time)
    (h.smooth.of_le (by simp)) h.equation).1 (x, t) ⟨hx, ht⟩)

-- With no incoming flux at the left, rightward flow at the right costs energy.
example (hK : 0 < K) (hu : ContDiff ℝ 4 u)
    (heq : ∀ z, dy (dy u) z + K * dx (dx (dx (dx u))) z = 0)
    (hflux : flux K u (0, t) = 0) :
    HasDerivAt (fun s => (∫ x in (0 : ℝ)..1, dy u (x, s) ^ 2 +
      K * dx (dx u) (x, s) ^ 2) / 2) (-flux K u (1, t)) t := by
  have h := (density_and_boundary_flux hK isOpen_univ hu.contDiffOn (fun z _ => heq z)).2
    0 1 zero_lt_one univ isOpen_univ ordConnected_univ (subset_univ _) t (mem_univ t)
  rwa [hflux, zero_sub] at h
