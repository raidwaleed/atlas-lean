/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearPEVICoveringAttained
import Mathlib.Tactic

/-!
# Tests for covering numbers of clipped pessimistic value functions

* The empty class of real functions on any set has uniform covering number $0$ at every scale.
* For any sets of states and actions, a finite index set, any feature map, cap $c$, radii
  $R \ge 0$ and $B \ge 0$ and any real $\lambda$, the zero function is in the class of clipped
  pessimistic values. So, for features of norm at most $1$, $\lambda > 0$ and $\varepsilon > 0$,
  the covering number of the class is at least $1$.
* For any sets of states and actions, the index set with one element, a feature map of norm at
  most $1$, any cap, $R = 1$, $B = 0$, $\lambda = 1$ and $\varepsilon = 1$, the covering number is
  at most $5$.
* With one action, the maximum over the actions is attained, and the family of functions
  $x \mapsto \max\{0, \min\{\phi(x)^\top w, c\}\}$ with $\|w\|_2 \le 1$, for the index set with
  one element, a feature map of norm at most $1$ and any cap $c$, has covering number at most $5$
  at scale $1$.
-/

open Matrix Set
open Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI

namespace CSLibExtTest.Algorithms.Lean.MDP.LinearPEVICoveringTests

/-- **The empty class of real functions on any set $S$ has uniform covering number $0$ at every
scale $\varepsilon$.** -/
example {S : Type} (ε : ℝ) : uniformCoveringNumber (∅ : Set (S → ℝ)) ε = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨∅, rfl, fun _ h => absurd h (Set.notMem_empty _)⟩)

/-- **For any sets $S$ and $A$, a finite index set, any feature map, cap $c$, radii $R \ge 0$ and
$B \ge 0$ and any real $\lambda$, the zero function is in the class of clipped pessimistic
values.** -/
theorem zero_mem {S A ι : Type} [Fintype ι] [DecidableEq ι] (φ : S × A → EuclideanSpace ℝ ι)
    (c : ℝ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (lam : ℝ) :
    (fun _ => 0) ∈ clippedClass φ c R B lam := by
  refine ⟨0, 0, lam • 1, by simpa using hR, ⟨le_rfl, hB⟩, ?_, by simpa using PosSemidef.zero, ?_⟩
  · exact isHermitian_one.smul (by simp [IsSelfAdjoint])
  · funext s
    simp [clippedValue]

/-- **For any sets $S$ and $A$, a finite index set, a feature map of norm at most $1$, any cap
$c$, radii $R \ge 0$ and $B \ge 0$, $\lambda > 0$ and $\varepsilon > 0$, the class of clipped
pessimistic values has uniform covering number at least $1$.** -/
example {S A ι : Type} [Fintype ι] [DecidableEq ι] (φ : S × A → EuclideanSpace ℝ ι)
    (hφ : ∀ xa, ‖φ xa‖ ≤ 1) (c : ℝ) {R B lam ε : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hε : 0 < ε) : 1 ≤ uniformCoveringNumber (clippedClass φ c R B lam) ε := by
  obtain ⟨⟨C, hC, hcov⟩, -⟩ :=
    log_uniformCoveringNumber_clippedClass_le (B := B) hφ c hR hlam hε
  obtain ⟨W, hW, -⟩ := hcov _ (zero_mem φ c hR hB lam)
  rw [← hC]
  exact Finset.card_pos.2 ⟨W, hW⟩

/-- **For any sets $S$ and $A$, the index set with one element, a feature map of norm at most $1$,
any cap $c$, $R = 1$, $B = 0$, $\lambda = 1$ and $\varepsilon = 1$, the uniform covering number of
the class of clipped pessimistic values is at most $5$.** -/
example {S A : Type} (φ : S × A → EuclideanSpace ℝ (Fin 1)) (hφ : ∀ xa, ‖φ xa‖ ≤ 1) (c : ℝ) :
    uniformCoveringNumber (clippedClass φ c 1 0 1) 1 ≤ 5 := by
  obtain ⟨-, h⟩ :=
    log_uniformCoveringNumber_clippedClass_le (B := 0) hφ c zero_le_one one_pos one_pos
  norm_num at h
  rcases Nat.eq_zero_or_pos (uniformCoveringNumber (clippedClass φ c 1 0 1) 1) with h0 | hpos
  · omega
  · exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hpos) (by norm_num)).1 h

/-- **For any set $S$, one action, the index set with one element, a feature map of norm at most
$1$ and any cap $c$, the family of the functions $x \mapsto \max\{0, \min\{\phi(x)^\top w, c\}\}$
with $\|w\|_2 \le 1$ has uniform covering number at most $5$ at scale $1$.** -/
example {S : Type} (φ : S × Unit → EuclideanSpace ℝ (Fin 1)) (hφ : ∀ xa, ‖φ xa‖ ≤ 1) (c : ℝ) :
    uniformCoveringNumber {V : S → ℝ | ∃ w : EuclideanSpace ℝ (Fin 1), ‖w‖ ≤ 1 ∧
      V = fun s => max 0 (min (inner ℝ (φ (s, ())) w) c)} 1 ≤ 5 := by
  obtain ⟨-, h⟩ := log_uniformCoveringNumber_le_of_attained (B := 0) hφ c zero_le_one one_pos
    one_pos {V : S → ℝ | ∃ w : EuclideanSpace ℝ (Fin 1), ‖w‖ ≤ 1 ∧
      V = fun s => max 0 (min (inner ℝ (φ (s, ())) w) c)} (by
      rintro V ⟨w, hw, rfl⟩
      refine ⟨w, 0, 1, hw, ⟨le_rfl, le_rfl⟩, isHermitian_one, by simpa using PosSemidef.zero,
        fun s => ?_⟩
      have : Set.range (fun _ : Unit => max 0 (min (inner ℝ (φ (s, ())) w -
          0 * √((φ (s, ()) : Fin 1 → ℝ) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ
            (φ (s, ()) : Fin 1 → ℝ)))) c)) =
          {max 0 (min (inner ℝ (φ (s, ())) w) c)} := by
        ext y; simp
      rw [this]
      exact isGreatest_singleton)
  norm_num at h
  rcases Nat.eq_zero_or_pos (uniformCoveringNumber {V : S → ℝ | ∃ w : EuclideanSpace ℝ (Fin 1),
      ‖w‖ ≤ 1 ∧ V = fun s => max 0 (min (inner ℝ (φ (s, ())) w) c)} 1) with h0 | hpos
  · omega
  · exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hpos) (by norm_num)).1 h

end CSLibExtTest.Algorithms.Lean.MDP.LinearPEVICoveringTests
