/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Envelope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Viner–Wong cost envelope

Source: J. Viner, *Cost curves and supply curves* (1932), 23–46 (not read; unverified).
-/

open Filter Topology Set

namespace MathlibExt.Economics.Producer

/-- **The Viner–Wong envelope at positive output.** Let $I$ be an open subset of the positive
real line and $K$ a set of real plant sizes. Let $C(y,k)$ denote short-run total cost and let
$L(y)$ be its infimum over $k\in K$, attained by $k^*(y)$ for each $y\in I$. Then $L(y)$ is
at most every feasible plant cost there and equals the chosen cost. At any $y_0\in I$ where
$L$ and $S(y)=C(y,k^*(y_0))$ are differentiable, their derivatives agree. The average costs
$L(y)/y$ and $S(y)/y$ also agree in value and derivative at $y_0$. A local minimum of the
short-run average there implies that the derivative of the long-run average is zero.

Source: Viner (1932), 23–46 (not read; unverified). -/
public theorem viner_wong_cost_envelope {I K : Set ℝ} (ho : IsOpen I) (hp : I ⊆ Ioi 0)
    (C : ℝ → ℝ → ℝ) (L k : ℝ → ℝ) (hk : ∀ y ∈ I, k y ∈ K)
    (hm : ∀ y ∈ I, IsLeast ((C y) '' K) (C y (k y)))
    (hl : ∀ y ∈ I, L y = sInf ((C y) '' K)) :
    (∀ y ∈ I, (∀ z ∈ K, L y ≤ C y z) ∧ L y = C y (k y)) ∧
    ∀ y ∈ I, DifferentiableAt ℝ L y → DifferentiableAt ℝ (fun x => C x (k y)) y →
      let S := fun x => C x (k y)
      let LA := fun x => L x / x
      let SA := fun x => S x / x
      deriv L y = deriv S y ∧ LA y = SA y ∧
        DifferentiableAt ℝ LA y ∧ DifferentiableAt ℝ SA y ∧ deriv LA y = deriv SA y ∧
        (IsLocalMin SA y → deriv LA y = 0) := by
  have he (y : ℝ) (hy : y ∈ I) : L y = C y (k y) := (hl y hy).trans (hm y hy).csInf_eq
  have bound (y : ℝ) (hy : y ∈ I) (z : ℝ) (hz : z ∈ K) : L y ≤ C y z := by
    rw [he y hy]
    exact (hm y hy).2 (mem_image_of_mem _ hz)
  refine ⟨fun y hy => ⟨bound y hy, he y hy⟩, ?_⟩
  intro y hy hL hS S LA SA
  have hne : y ≠ 0 := (show 0 < y from hp hy).ne'
  have le : ∀ᶠ x in 𝓝 y, L x ≤ S x := (ho.eventually_mem hy).mono fun x hx =>
    bound x hx (k y) (hk y hy)
  have eq : L y = S y := he y hy
  have hd : deriv L y = deriv S y := by
    rw [deriv, deriv]
    exact congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
      (Economics.hasFDerivAt_eq_of_eventually_le_of_eq le eq hL.hasFDerivAt hS.hasFDerivAt)
  have hla : DifferentiableAt ℝ LA y := hL.div differentiableAt_id hne
  have hsa : DifferentiableAt ℝ SA y := hS.div differentiableAt_id hne
  have hda : deriv LA y = deriv SA y := by
    have hl : ∀ᶠ x in 𝓝 y, LA x ≤ SA x := by
      filter_upwards [le, ho.eventually_mem hy] with x hx hxi
      exact div_le_div_of_nonneg_right hx (show 0 < x from hp hxi).le
    rw [deriv, deriv]
    exact congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
      (Economics.hasFDerivAt_eq_of_eventually_le_of_eq hl (congrArg (· / y) eq)
        hla.hasFDerivAt hsa.hasFDerivAt)
  exact ⟨hd, congrArg (· / y) eq, hla, hsa, hda, fun h => hda.trans h.deriv_eq_zero⟩

end MathlibExt.Economics.Producer
