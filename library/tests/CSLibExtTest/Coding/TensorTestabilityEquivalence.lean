/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TensorTestabilityEquivalence

/-!
# Tests for the equivalence of agreement testability and robust testability

* Let `C` be the code with the words `000` and `111`, whose relative distance is `1`. If all tensor
  codes `C ⊗ D` with a code `D` of relative distance at least `1 / 3` are robustly testable with one
  positive constant, then they are all agreement testable with one positive constant.
* The tensor square of the zero code of length `2` is agreement testable with constant `1 / 2`, and
  the theorem gives a positive constant for robust testability. The proof uses the vacuous
  relative-distance bound `1` for the zero code.
-/

namespace Cslib.CodingTheory.LinearCode

open MathlibExt.Combinatorics.GoodLTC

/-- The words `000` and `111`. -/
private def repetition : LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) {1}

private theorem relDistAtLeast_repetition : RelDistAtLeast repetition 1 := by
  intro c hc hne
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have ha : a = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) a fun h => hne (by rw [h, zero_smul])
  subst ha
  have : hammingNorm ((1 : ZMod 2) • (1 : Fin 3 → ZMod 2)) = 3 := by decide
  rw [this]
  norm_num

example (τ : ℝ) (hτ : 0 < τ)
    (h : ∀ (n : ℕ) (D : LinearCode (ZMod 2) (Fin n)), RelDistAtLeast D (1 / 3) →
      TensorRobustlyTestable repetition D τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (n : ℕ) (D : LinearCode (ZMod 2) (Fin n)), RelDistAtLeast D (1 / 3) →
      TensorAgreementTestable repetition D κ := by
  obtain ⟨κ, hκ, H⟩ := tensorRobustlyTestable_tensorAgreementTestable_equivalent.1 1 (1 / 3) τ
    one_pos (by norm_num) hτ
  exact ⟨κ, hκ, fun n D hD => H 3 n repetition D relDistAtLeast_repetition hD (h n D hD)⟩

private theorem agreementTestable_bot :
    TensorAgreementTestable (⊥ : LinearCode (ZMod 2) (Fin 2)) (⊥ : LinearCode (ZMod 2) (Fin 2))
      (1 / 2) := by
  intro c hc r hr
  have hc0 : c = 0 := funext fun x => congrFun ((Submodule.mem_bot _).1 (mem_columnCode.1 hc x.2)) x.1
  have hr0 : r = 0 := funext fun x => congrFun ((Submodule.mem_bot _).1 (mem_rowCode.1 hr x.1)) x.2
  subst hc0 hr0
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  simp

example : ∃ τ : ℝ, 0 < τ ∧ TensorRobustlyTestable (⊥ : LinearCode (ZMod 2) (Fin 2))
    (⊥ : LinearCode (ZMod 2) (Fin 2)) τ := by
  obtain ⟨τ, hτ, H⟩ := tensorRobustlyTestable_tensorAgreementTestable_equivalent.2 1 1 (1 / 2)
    one_pos one_pos (by norm_num)
  have hbot : RelDistAtLeast (⊥ : LinearCode (ZMod 2) (Fin 2)) 1 :=
    fun c hc hne => absurd ((Submodule.mem_bot _).1 hc) hne
  exact ⟨τ, hτ, H 2 2 ⊥ ⊥ hbot hbot agreementTestable_bot⟩

end Cslib.CodingTheory.LinearCode
