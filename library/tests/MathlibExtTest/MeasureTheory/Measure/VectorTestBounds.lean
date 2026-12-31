/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.ContinuousMap.CompactlySupported
import MathlibExt.MeasureTheory.Measure.VectorTestBounds

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped CompactlySupported ENNReal
open WantedExt.MeasureTheory.VectorTestBoundsWanted

namespace MathlibExtTest

-- The predicate unfolds to its defining property.
example (n m : ℕ) [NeZero n] [NeZero m] (L : C_c(E n, E m) →ₗ[ℝ] ℝ) :
    (IsLocallyBoundedOnVectorTests n m).1 L ↔
      ∀ (K : Set (E n)) (hK : CompactSpace K),
        (⨆ (g : E n → E m) (hg : Continuous g) (_ : supNormOn g Set.univ ≤ 1)
            (hs : closure (Function.support g) ⊆ K),
          ‖L ⟨⟨g, hg⟩, (isCompact_iff_compactSpace.mpr hK).of_isClosed_subset
            isClosed_closure hs⟩‖ₑ) < ⊤ :=
  Iff.rfl

-- The bundled property is the same statement.
example (n m : ℕ) [NeZero n] [NeZero m] (L : C_c(E n, E m) →ₗ[ℝ] ℝ) :
    (IsLocallyBoundedOnVectorTests n m).1 L ↔
      ∀ (K : Set (E n)) (hK : CompactSpace K),
        (⨆ (g : E n → E m) (hg : Continuous g) (_ : supNormOn g Set.univ ≤ 1)
            (hs : closure (Function.support g) ⊆ K),
          ‖L ⟨⟨g, hg⟩, (isCompact_iff_compactSpace.mpr hK).of_isClosed_subset
            isClosed_closure hs⟩‖ₑ) < ⊤ :=
  (IsLocallyBoundedOnVectorTests n m).2 L

-- The zero functional is locally bounded: every supremum is `0`.
example (n m : ℕ) [NeZero n] [NeZero m] :
    (IsLocallyBoundedOnVectorTests n m).1 (0 : C_c(E n, E m) →ₗ[ℝ] ℝ) :=
  ((IsLocallyBoundedOnVectorTests n m).2 _).2 fun _ _ =>
    lt_of_le_of_lt
      (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => by simp)
      ENNReal.zero_lt_top

-- A locally bounded functional has a finite supremum on each compact set.
example (n m : ℕ) [NeZero n] [NeZero m] (L : C_c(E n, E m) →ₗ[ℝ] ℝ)
    (hL : (IsLocallyBoundedOnVectorTests n m).1 L) (K : Set (E n)) (hK : CompactSpace K) :
    (⨆ (g : E n → E m) (hg : Continuous g) (_ : supNormOn g Set.univ ≤ 1)
        (hs : closure (Function.support g) ⊆ K),
      ‖L ⟨⟨g, hg⟩, (isCompact_iff_compactSpace.mpr hK).of_isClosed_subset
        isClosed_closure hs⟩‖ₑ) < ⊤ :=
  ((IsLocallyBoundedOnVectorTests n m).2 L).1 hL K hK

end MathlibExtTest
