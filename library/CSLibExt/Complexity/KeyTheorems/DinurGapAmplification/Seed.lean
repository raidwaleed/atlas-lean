/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ZigZagExpanderFamily
import MathlibExt.Combinatorics.AffinePlaneExpander
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

/-!
# A seed of the size needed for repeated squaring and zig-zagging

Use two affine-plane graphs, over fields of sizes `p²` and `p`. Two zig-zags with the
smaller graph increase the vertex count from `p⁴` to `p⁸`, keeping degree `p²`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

public structure Seed where
  K : Type
  L : Type
  [fK : Fintype K]
  [fL : Fintype L]
  [dK : DecidableEq K]
  graph : RotationMap K L
  size : (L × L) × (L × L) ≃ K
  nontrivial : 2 ≤ Fintype.card L
  expansion : graph.IsNDLambdaGraph (1 / 5)

attribute [instance] Seed.fK Seed.fL Seed.dK

private theorem plane_small (P : Type) [Field P] [Fintype P] [DecidableEq P]
    (h : 256 ≤ Fintype.card P) : (affinePlane P).IsNDLambdaGraph (1 / 16) := by
  have hp : (256 : ℝ) ≤ Fintype.card P := by exact_mod_cast h
  have hwalk := (affinePlane P).walkLambda_isLeast.1
  refine ((isWalkBound_iff_isNDLambdaGraph _ _).mp hwalk).mono ?_
  apply (affinePlane_two_steps_and_expansion P).2.trans
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

public theorem seed_exists : Nonempty Seed := by
  classical
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  let P := ZMod 257
  let Q := GaloisField 257 2
  let : Fintype Q := Fintype.ofFinite Q
  have hp : Fintype.card P = 257 := ZMod.card _
  have hq : Fintype.card Q = 257 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 257 2 (by decide)
  let e : Q ≃ P × P := Fintype.equivOfCardEq (by rw [hq, Fintype.card_prod, hp]; norm_num)
  have h₁ := plane_small P (by omega)
  have h₂ := plane_small Q (by omega)
  let G := (((affinePlane Q).relabel e).zigzag (affinePlane P)).zigzag (affinePlane P)
  refine ⟨⟨((Q × Q) × (P × P)) × (P × P), P × P, G,
    Fintype.equivOfCardEq ?_, ?_, ?_⟩⟩
  · simp only [Fintype.card_prod, hp, hq]
    norm_num
  · rw [Fintype.card_prod, hp]
    norm_num
  · exact (((h₂.relabel e).zigzag h₁).zigzag h₁).mono (by norm_num)

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal
