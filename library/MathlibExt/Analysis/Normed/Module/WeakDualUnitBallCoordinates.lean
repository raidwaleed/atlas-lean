/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Primal unit-ball coordinates on the weak dual unit ball

Over an `RCLike` field, evaluation on the primal closed unit ball identifies the weak-star dual unit
ball with a closed subspace of the product of scalar closed unit discs.
The inverse recovers a functional from its coordinate values. The proof uses
weak-star compactness of the dual ball.

## References

The coordinate model is credited to [J. B. Conway, *A Course in Functional Analysis*
(2nd ed., Springer, 1990, Chapter V, proof of Theorem 3.1)][conway1990functional]
(not read; unverified).
-/

@[expose] public section

open Set Topology

namespace WeakDual

/-- The operator-norm closed unit ball of the dual of a normed space over an `RCLike` field,
with its relative weak-star topology. -/
abbrev ClosedUnitBall (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :=
  ↥(toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1)

/-- The cube of closed unit discs over an `RCLike` field, indexed by the closed unit ball of
a normed additive group. -/
abbrev UnitBallEvaluationCube (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] :=
  {g : Metric.closedBall (0 : E) 1 → 𝕜 // ∀ x, ‖g x‖ ≤ 1}

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Evaluate an element of the weak-star dual unit ball on the primal closed unit ball. -/
noncomputable def closedUnitBallEval (f : ClosedUnitBall 𝕜 E) : UnitBallEvaluationCube 𝕜 E :=
  ⟨fun x ↦ f.1 x.1, fun x ↦ by
    have hf : ‖toStrongDual f.1‖ ≤ 1 := by
      simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using f.2
    have hx : ‖(x : E)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
    calc
      ‖f.1 x.1‖ = ‖toStrongDual f.1 x.1‖ := rfl
      _ ≤ ‖toStrongDual f.1‖ * ‖x.1‖ := (toStrongDual f.1).le_opNorm x.1
      _ ≤ 1 * 1 := mul_le_mul hf hx (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1⟩

/-- At each primal unit-ball point the corresponding coordinate is the functional value. -/
@[simp]
theorem closedUnitBallEval_apply (f : ClosedUnitBall 𝕜 E)
    (x : Metric.closedBall (0 : E) 1) : (closedUnitBallEval f).1 x = f.1 x.1 := rfl

/-- For a normed space over an `RCLike` field, primal closed unit-ball coordinates give a closed
embedding of the weak-star dual unit ball into the product of scalar closed unit discs. -/
theorem isClosedEmbedding_closedUnitBallEval :
    IsClosedEmbedding (closedUnitBallEval (𝕜 := 𝕜) (E := E)) := by
  have hcont : Continuous (closedUnitBallEval (𝕜 := 𝕜) (E := E)) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x ↦ (eval_continuous x.1).comp continuous_subtype_val
  have hinj : Function.Injective (closedUnitBallEval (𝕜 := 𝕜) (E := E)) := by
    intro f g hfg
    apply Subtype.ext
    apply toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    let y : Metric.closedBall (0 : E) 1 := ⟨(‖x‖ : 𝕜)⁻¹ • x, by
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [RCLike.ofReal_one, one_mul] using
        (norm_smul_inv_norm' (𝕜 := 𝕜) (r := 1) zero_le_one hx).le⟩
    have hnorm : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    have hxy : (‖x‖ : 𝕜) • (y : E) = x := smul_inv_smul₀ hnorm x
    have hy : toStrongDual f.1 (y : E) = toStrongDual g.1 (y : E) :=
      congrArg (fun z : UnitBallEvaluationCube 𝕜 E ↦ z.1 y) hfg
    rw [← hxy]
    simp only [map_smul, hy]
  let : CompactSpace (ClosedUnitBall 𝕜 E) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : StrongDual 𝕜 E) 1)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj fun s hs ↦
    (hs.isCompact.image hcont).isClosed

/-- The weak-star dual unit ball, as a space, is homeomorphic to its coordinate image. -/
noncomputable def closedUnitBallEvalHomeomorph :
    ClosedUnitBall 𝕜 E ≃ₜ Set.range (closedUnitBallEval (𝕜 := 𝕜) (E := E)) :=
  isClosedEmbedding_closedUnitBallEval.isEmbedding.toHomeomorph

/-- The forward homeomorphism records exactly the primal unit-ball coordinates. -/
@[simp]
theorem closedUnitBallEvalHomeomorph_apply (f : ClosedUnitBall 𝕜 E) :
    (closedUnitBallEvalHomeomorph f).1 = closedUnitBallEval f := rfl

/-- The reconstructed functional equals the specified evaluation at each primal ball coordinate. -/
@[simp]
theorem closedUnitBallEvalHomeomorph_symm_apply
    (g : Set.range (closedUnitBallEval (𝕜 := 𝕜) (E := E)))
    (x : Metric.closedBall (0 : E) 1) :
    (closedUnitBallEvalHomeomorph.symm g).1 x.1 = g.1.1 x :=
  congrArg (fun z ↦ z.1.1 x) (closedUnitBallEvalHomeomorph.apply_symm_apply g)

/-- The reconstructed functional evaluates a scalar multiple of a primal ball vector by
scaling its coordinate value. -/
theorem closedUnitBallEvalHomeomorph_symm_apply_smul
    (g : Set.range (closedUnitBallEval (𝕜 := 𝕜) (E := E)))
    (c : 𝕜) (x : Metric.closedBall (0 : E) 1) :
    (closedUnitBallEvalHomeomorph.symm g).1 (c • x.1) = c * g.1.1 x := by
  rw [map_smul, smul_eq_mul, closedUnitBallEvalHomeomorph_symm_apply]

/-- For a normed space over an `RCLike` field, each point in the closure of the coordinate image
is realized by a unique functional in the weak-star dual unit ball. -/
theorem existsUnique_closedUnitBallEval_of_mem_closure (g : UnitBallEvaluationCube 𝕜 E)
    (hg : g ∈ closure (Set.range closedUnitBallEval)) :
    ∃! f : ClosedUnitBall 𝕜 E, ∀ x : Metric.closedBall (0 : E) 1, f.1 x.1 = g.1 x := by
  rw [isClosedEmbedding_closedUnitBallEval.isClosed_range.closure_eq] at hg
  obtain ⟨f, hf⟩ := hg
  have hcoord (x : Metric.closedBall (0 : E) 1) : f.1 x.1 = g.1 x :=
    congrArg (fun z : UnitBallEvaluationCube 𝕜 E ↦ z.1 x) hf
  refine ⟨f, hcoord, fun f' hf' ↦ isClosedEmbedding_closedUnitBallEval.injective ?_⟩
  exact Subtype.ext (funext fun x ↦ (hf' x).trans (hcoord x).symm)

end WeakDual
