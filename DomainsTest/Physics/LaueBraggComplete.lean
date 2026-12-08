/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.LaueBraggComplete
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.LaueBraggComplete

open Real InnerProductGeometry WantedExt.Physics Crystallography
open scoped RealInnerProductSpace

/-- Positive nonzero test: 2nd-order backscattering (`2θ = π`, `θ = π / 2`, `lam = 1`, `n = 2`)
on the unit simple cubic lattice with `k = (-2π, 0, 0)`, `k' = (2π, 0, 0)` and Laue index
`h = (2, 0, 0)`. Verifies both the equivalence and all geometric conclusions (`h = 2 • (1, 0, 0)`,
angles `= 0`, reflection `k ↦ k'`, reduced spacing `1 / 2`). -/
example :
    let Λ := BravaisLattice.simpleCubic 1 one_pos
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(2 * π), 0, 0]
    let k' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 * π, 0, 0]
    (∃ (h₀ : Fin 3 → ℤ) (n : ℤ),
      Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧
        (∃ c : ℝ, 0 < c ∧ k' - k = c • Λ.reciprocalVector h₀) ∧
        2 * Λ.interplanarSpacing h₀ * sin (π / 2) = (n : ℝ) * 1) ∧
    (∀ (h₀ : Fin 3 → ℤ) (n : ℤ),
      Finset.univ.gcd h₀ = 1 → 1 ≤ n →
        (∃ c : ℝ, 0 < c ∧ k' - k = c • Λ.reciprocalVector h₀) →
        2 * Λ.interplanarSpacing h₀ * sin (π / 2) = (n : ℝ) * 1 →
        (![2, 0, 0] : Fin 3 → ℤ) = n • h₀ ∧
        Λ.interplanarSpacing (n • h₀) = 1 / 2) := by
  intro Λ k k'
  have hk : ‖k‖ = 2 * π / 1 := by
    rw [div_one, EuclideanSpace.norm_eq]
    simp [k, Fin.sum_univ_three]
    have h2pi : 0 ≤ 2 * π := by positivity
    simpa [sq] using Real.sqrt_sq h2pi
  have hk' : ‖k'‖ = 2 * π / 1 := by
    rw [div_one, EuclideanSpace.norm_eq]
    simp [k', Fin.sum_univ_three]
    have h2pi : 0 ≤ 2 * π := by positivity
    simpa [sq] using Real.sqrt_sq h2pi
  have hne : k' ≠ k := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [k, k'] at h0
    linarith [Real.pi_pos]
  have hθ : 2 * (π / 2) ∈ Set.Ioc 0 π := by
    constructor <;> linarith [Real.pi_pos]
  have hangle : angle k k' = 2 * (π / 2) := by
    have hneg : k' = -k := by
      ext i; fin_cases i <;> simp [k, k']
    rw [hneg, angle_self_neg_of_ne_zero (by
      intro h0; rw [h0, norm_zero] at hk; linarith [Real.pi_pos])]
    ring
  have hrec : Λ.reciprocalVector ![2, 0, 0] = WithLp.toLp 2 ![2, 0, 0] := by
    have h1 : ∀ i : Fin 3, ⟪Λ.reciprocalVector ![2, 0, 0], Λ.primitiveVector i⟫ =
        ⟪(WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3)), Λ.primitiveVector i⟫ := by
      intro i
      rw [Λ.inner_reciprocalVector_primitiveVector]
      fin_cases i <;> simp [Λ, BravaisLattice.simpleCubic, BravaisLattice.primitiveVector,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ext i
    have hi := h1 i
    fin_cases i <;> simpa [Λ, BravaisLattice.simpleCubic, BravaisLattice.primitiveVector,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] using hi
  have hlaue : (![2, 0, 0] : Fin 3 → ℤ) ≠ 0 ∧
      k' - k = (2 * π) • Λ.reciprocalVector ![2, 0, 0] := by
    refine ⟨by intro h; have := congrFun h 0; simp at this, ?_⟩
    rw [hrec]
    ext i
    (fin_cases i <;> simp [k, k']); ring
  have hmain := laue_iff_bragg Λ one_pos k k' hk hk' hne hθ hangle
  refine ⟨hmain.1.mp ⟨![2, 0, 0], hlaue⟩, ?_⟩
  intro h₀ n hgcd hn hc hbragg
  have hcon := hmain.2 ![2, 0, 0] h₀ n hlaue ⟨hgcd, hn, hc, hbragg⟩
  refine ⟨hcon.1, ?_⟩
  have hsp : Λ.interplanarSpacing (![2, 0, 0] : Fin 3 → ℤ) = 1 / 2 := by
    rw [BravaisLattice.spacing_simpleCubic 1 one_pos ![2, 0, 0] hlaue.1]
    norm_num [Fin.sum_univ_three]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [← hcon.1, hsp]

/-- Genuine negative boundary test (dropping elastic scattering `‖k'‖ = 2π / lam`): on the unit
simple cubic lattice with `lam = 1`, `θ = π / 2`, `k = (-2π, 0, 0)` (`‖k‖ = 2π`), and inelastic
`k' = (4π, 0, 0)` (`‖k'‖ = 4π ≠ 2π`), all other hypotheses hold (`lam > 0`, `‖k‖ = 2π/lam`,
`k' ≠ k`, `2θ = π ∈ (0, π]`, `angle k k' = π`), `laue ![3, 0, 0]` holds and `bragg ![1, 0, 0] 2`
holds, yet the stated conclusion `h = n • h₀` fails (`![3, 0, 0] ≠ 2 • ![1, 0, 0]`). -/
example :
    let Λ := BravaisLattice.simpleCubic 1 one_pos
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(2 * π), 0, 0]
    let k' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4 * π, 0, 0]
    let h : Fin 3 → ℤ := ![3, 0, 0]
    let h₀ : Fin 3 → ℤ := ![1, 0, 0]
    (h ≠ 0 ∧ k' - k = (2 * π) • Λ.reciprocalVector h) ∧
    (Finset.univ.gcd h₀ = 1 ∧ 1 ≤ (2 : ℤ) ∧
      (∃ c : ℝ, 0 < c ∧ k' - k = c • Λ.reciprocalVector h₀) ∧
      2 * Λ.interplanarSpacing h₀ * sin (π / 2) = ((2 : ℤ) : ℝ) * 1) ∧
    h ≠ (2 : ℤ) • h₀ := by
  intro Λ k k' h h₀
  have hrec3 : Λ.reciprocalVector h = WithLp.toLp 2 ![3, 0, 0] := by
    have h1 : ∀ i : Fin 3, ⟪Λ.reciprocalVector h, Λ.primitiveVector i⟫ =
        ⟪(WithLp.toLp 2 ![3, 0, 0] : EuclideanSpace ℝ (Fin 3)), Λ.primitiveVector i⟫ := by
      intro i
      rw [Λ.inner_reciprocalVector_primitiveVector]
      fin_cases i <;> simp [h, Λ, BravaisLattice.simpleCubic, BravaisLattice.primitiveVector,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ext i
    have hi := h1 i
    fin_cases i <;> simpa [Λ, BravaisLattice.simpleCubic, BravaisLattice.primitiveVector,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] using hi
  have hrec1 : Λ.reciprocalVector h₀ = WithLp.toLp 2 ![1, 0, 0] := by
    have h1 : ∀ i : Fin 3, ⟪Λ.reciprocalVector h₀, Λ.primitiveVector i⟫ =
        ⟪(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)), Λ.primitiveVector i⟫ := by
      intro i
      rw [Λ.inner_reciprocalVector_primitiveVector]
      fin_cases i <;> simp [h₀, Λ, BravaisLattice.simpleCubic, BravaisLattice.primitiveVector,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ext i
    have hi := h1 i
    fin_cases i <;> simpa [Λ, BravaisLattice.simpleCubic, BravaisLattice.primitiveVector,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] using hi
  have hh0_ne : h₀ ≠ 0 := by intro e; have := congrFun e 0; simp [h₀] at this
  refine ⟨⟨by intro e; have := congrFun e 0; simp [h] at this, ?_⟩,
    ⟨by decide, by omega, ⟨6 * π, by positivity, ?_⟩, ?_⟩, ?_⟩
  · rw [hrec3]; ext i; (fin_cases i <;> simp [k, k']); ring
  · rw [hrec1]; ext i; (fin_cases i <;> simp [k, k']); ring
  · rw [BravaisLattice.spacing_simpleCubic 1 one_pos h₀ hh0_ne]
    norm_num [h₀, Fin.sum_univ_three]
  · intro e
    have e0 := congrFun e 0
    simp [h, h₀] at e0

end DomainsTest.Physics.LaueBraggComplete
