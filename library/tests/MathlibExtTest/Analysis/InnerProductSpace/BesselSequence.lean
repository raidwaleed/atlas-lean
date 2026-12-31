/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BesselSequence

/-!
# Tests for Bessel sequences and their analysis and synthesis operators

Examples in an inner product space `E` over `𝕜 = ℝ` or `ℂ`:

* An orthonormal family is a Bessel sequence with bound `1` (Bessel's inequality).
* If `E` is complete, the series `∑ i, c i • v i` of an orthonormal family `v` converges
  unconditionally for every `c ∈ ℓ²(ι, 𝕜)`, and the synthesis operator of `v` has norm at most `1`.
* A Bessel sequence with bound `B` has an analysis operator of norm at most `√B`.
* If `E` is complete, the synthesis operator of a Bessel sequence with bound `B` satisfies the
  hypothesis of `IsBesselSequence.of_hasSum` with the same `B`.
* The zero family `Unit → ℂ` satisfies the hypothesis of `IsBesselSequence.of_hasSum` with `B = 0`
  but is not a Bessel sequence with bound `0`, so the hypothesis `0 < B` cannot be dropped there.
-/

namespace MathlibExtTest.Analysis.InnerProductSpace.BesselSequence

open scoped lp _root_.InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.BesselSequence

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An orthonormal family is a Bessel sequence with bound `1`. -/
private theorem orthonormal_isBesselSequence {v : ι → E} (hv : Orthonormal 𝕜 v) :
    IsBesselSequence 𝕜 v 1 :=
  ⟨one_pos, fun f => ⟨hv.inner_products_summable f, by
    simpa using hv.tsum_inner_products_le f⟩⟩

/-- In a complete space, the series `∑ i, c i • v i` of an orthonormal family `v` converges
unconditionally for every `c ∈ ℓ²(ι, 𝕜)`. -/
example [CompleteSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) (c : ℓ²(ι, 𝕜)) :
    HasSum (fun i => c i • v i)
      (ContinuousLinearMap.adjoint (orthonormal_isBesselSequence hv).analysis c) :=
  ((orthonormal_isBesselSequence hv).analysis_synthesis).2.2.1 c

/-- In a complete space, the synthesis operator of an orthonormal family, the adjoint of its
analysis operator, has norm at most `1`. -/
example [CompleteSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) :
    ‖ContinuousLinearMap.adjoint (orthonormal_isBesselSequence hv).analysis‖ ≤ 1 := by
  obtain ⟨-, hC, -, hD⟩ := (orthonormal_isBesselSequence hv).analysis_synthesis
  simpa [hD] using hC

/-- The characterisation through the analysis operator, applied to a Bessel sequence. -/
example {e : ι → E} {B : ℝ} (h : IsBesselSequence 𝕜 e B) :
    ∃ C : E →L[𝕜] ℓ²(ι, 𝕜), (∀ f i, C f i = ⟪e i, f⟫_𝕜) ∧ ‖C‖ ≤ Real.sqrt B :=
  (isBesselSequence_iff_exists_analysis h.1).1 h

/-- In a complete space, round trip: the synthesis operator of a Bessel sequence satisfies the
hypothesis of the converse, which gives back the Bessel bound. -/
example [CompleteSpace E] {e : ι → E} {B : ℝ} (h : IsBesselSequence 𝕜 e B) :
    IsBesselSequence 𝕜 e B := by
  obtain ⟨-, hC, hD, hDC⟩ := h.analysis_synthesis
  refine IsBesselSequence.of_hasSum h.1 fun c => ⟨_, hD c, ?_⟩
  calc ‖ContinuousLinearMap.adjoint h.analysis c‖
      ≤ ‖ContinuousLinearMap.adjoint h.analysis‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.sqrt B * ‖c‖ := by rw [hDC]; gcongr

/-- `0 < B` cannot be dropped from `IsBesselSequence.of_hasSum`: the zero family `Unit → ℂ`
satisfies its synthesis hypothesis with `B = 0`, but it is not a Bessel sequence with bound `0`. -/
example : (∀ c : ℓ²(Unit, ℂ), ∃ x : ℂ, HasSum (fun i => c i • (0 : Unit → ℂ) i) x ∧
      ‖x‖ ≤ Real.sqrt 0 * ‖c‖) ∧ ¬ IsBesselSequence ℂ (0 : Unit → ℂ) 0 :=
  ⟨fun _ => ⟨0, by simp, by simp⟩, fun h => lt_irrefl _ h.1⟩

end MathlibExtTest.Analysis.InnerProductSpace.BesselSequence
