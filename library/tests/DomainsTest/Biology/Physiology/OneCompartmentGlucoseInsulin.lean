/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.OneCompartmentGlucoseInsulin

/-!
# Tests for the one-compartment delay model of glucose–insulin interaction
-/

namespace DomainsTest.Biology.Physiology.OneCompartmentGlucoseInsulin

open Domains.Biology.Physiology.OneCompartmentGlucoseInsulin

variable (P : Parameters) (F : ResponseFunctions) (h : History P.τ) (I G : ℝ → ℝ)

-- A solution agrees with the insulin history at the start of the delay window.
example (hs : IsSolution P F h I G) : I (-P.τ) = h.I₀ (-P.τ) :=
  hs.1 _ ⟨le_rfl, neg_nonpos.mpr P.τ_pos.le⟩

-- The delayed term reads the insulin level one delay earlier.
example (hs : IsSolution P F h I G) (t : ℝ) (ht : 0 < t) :
    HasDerivAt G (P.Gin - F.f₂ (G t) - P.q * G t * F.f₄ (I t) + F.f₅ (I (t - P.τ))) t :=
  (hs.2.2.2.2 t ht).2

-- Hepatic glucose production vanishes at high insulin levels.
example : Filter.Tendsto F.f₅ Filter.atTop (nhds 0) := F.f₅_tendsto

end DomainsTest.Biology.Physiology.OneCompartmentGlucoseInsulin
