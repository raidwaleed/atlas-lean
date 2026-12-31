/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# The Thomas–Reiche–Kuhn sum rule

Let `X`, `P` and `H` be linear maps of a complex inner product space with `X` and `H` symmetric,
`X P - P X = i ħ` and `H X - X H = -(i ħ / m) P`. For a unit eigenvector `ψ` of `H` with eigenvalue
`E`, the number `⟪X ψ, H X ψ⟫ - E ‖X ψ‖²` is `ħ² / (2 m)`. If `X ψ` is a finite linear combination
of orthonormal eigenvectors of `H`, this number is the sum of the squared moduli of the
coefficients weighted by the differences of the eigenvalues, which gives the sum rule.

## Main result

- `MetaMathlibExt.thomas_reiche_kuhn_sum_rule`: the reality of `E`, the value of the quadratic
  expression, and the sum rule.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace

namespace MetaMathlibExt

/-- **Thomas–Reiche–Kuhn sum rule.** Let `V` be a complex inner product space, `ħ > 0` and `m > 0`
real numbers, and `X`, `P`, `H` linear maps from `V` to `V` with `X` and `H` symmetric such that
`X P - P X = i ħ` and `H X - X H = -(i ħ / m) P` on all of `V`. Let `ψ` be a unit vector with
`H ψ = E ψ`. Then

* `E` is real and `⟪X ψ, H X ψ⟫ - E ‖X ψ‖² = ħ² / (2 m)`;
* if `φ` is an orthonormal family with `H (φ k) = ε k • φ k` for every `k` and `X ψ` is a finite
  linear combination of the `φ k`, then `∑ k, (ε k - E) ‖⟪φ k, X ψ⟫‖² = ħ² / (2 m)`, where only
  finitely many terms of the sum are nonzero.

The numbers `E` and `ε k` are given as complex numbers. The proof does not use the signs of `ħ`
and `m`, which are part of the physical setting; for `m = 0` the formulas would hold only through
the convention `x / 0 = 0`.

Source: "Oscillator strength", *Wikipedia*, revision 1292765967, section "Thomas–Reiche–Kuhn sum
rule", https://en.wikipedia.org/w/index.php?title=Oscillator_strength&oldid=1292765967, for a
particle in a potential. The form for linear maps of an inner product space is derived here. -/
theorem thomas_reiche_kuhn_sum_rule {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ħ m : ℝ} (_hħ : 0 < ħ) (_hm : 0 < m) {X P H : V →ₗ[ℂ] V}
    (hX : X.IsSymmetric) (hH : H.IsSymmetric)
    (hXP : X ∘ₗ P - P ∘ₗ X = (Complex.I * ħ) • LinearMap.id)
    (hHX : H ∘ₗ X - X ∘ₗ H = -(Complex.I * ħ / m) • P)
    {ψ : V} (hψ : ‖ψ‖ = 1) {E : ℂ} (hE : H ψ = E • ψ) :
    (E.im = 0 ∧ ⟪X ψ, H (X ψ)⟫_ℂ - E * (‖X ψ‖ : ℂ) ^ 2 = (ħ : ℂ) ^ 2 / (2 * m)) ∧
      ∀ {K : Type*} {φ : K → V} {ε : K → ℂ}, Orthonormal ℂ φ → (∀ k, H (φ k) = ε k • φ k) →
        X ψ ∈ Submodule.span ℂ (Set.range φ) →
        (Function.support fun k => (ε k - E) * (‖⟪φ k, X ψ⟫_ℂ‖ : ℂ) ^ 2).Finite ∧
          ∑ᶠ k, (ε k - E) * (‖⟪φ k, X ψ⟫_ℂ‖ : ℂ) ^ 2 = (ħ : ℂ) ^ 2 / (2 * m) := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hψ]
  have hEconj : conj E = E := by
    have h := hH ψ ψ
    rwa [hE, inner_smul_left, inner_smul_right, hψψ, mul_one, mul_one] at h
  have hNorm : ⟪X ψ, X ψ⟫_ℂ = (‖X ψ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (X ψ)
  have hXP' (v : V) : X (P v) - P (X v) = (Complex.I * ħ) • v := by
    simpa using LinearMap.congr_fun hXP v
  have hHX' (v : V) : H (X v) - X (H v) = -(Complex.I * ħ / m) • P v := by
    simpa using LinearMap.congr_fun hHX v
  have hValue : ⟪X ψ, H (X ψ)⟫_ℂ - E * (‖X ψ‖ : ℂ) ^ 2 = (ħ : ℂ) ^ 2 / (2 * m) := by
    -- Pair `X (H X - X H) ψ` and `(H X - X H) X ψ` with `ψ`, and subtract.
    have h₁ : ⟪X ψ, H (X ψ)⟫_ℂ - E * (‖X ψ‖ : ℂ) ^ 2 =
        -(Complex.I * ħ / m) * ⟪ψ, X (P ψ)⟫_ℂ := by
      have h := congrArg (fun v => ⟪X ψ, v⟫_ℂ) (hHX' ψ)
      simp only [inner_sub_right, inner_smul_right, hE, map_smul, hNorm] at h
      rwa [hX ψ (P ψ)] at h
    have h₂ : E * (‖X ψ‖ : ℂ) ^ 2 - ⟪X ψ, H (X ψ)⟫_ℂ =
        -(Complex.I * ħ / m) * ⟪ψ, P (X ψ)⟫_ℂ := by
      have h := congrArg (fun v => ⟪ψ, v⟫_ℂ) (hHX' (X ψ))
      simp only [inner_sub_right, inner_smul_right] at h
      rwa [← hH, hE, inner_smul_left, hEconj, ← hX ψ (X ψ), hNorm, ← hX ψ (H (X ψ))] at h
    have h₃ : ⟪ψ, X (P ψ)⟫_ℂ - ⟪ψ, P (X ψ)⟫_ℂ = Complex.I * ħ := by
      rw [← inner_sub_right, hXP', inner_smul_right, hψψ, mul_one]
    linear_combination (1 / 2 : ℂ) * h₁ - (1 / 2 : ℂ) * h₂ - (Complex.I * ħ / m) / 2 * h₃ -
      (ħ : ℂ) ^ 2 / (2 * m) * Complex.I_sq
  refine ⟨⟨Complex.conj_eq_iff_im.mp hEconj, hValue⟩, ?_⟩
  intro K φ ε hφ hε hSpan
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hSpan
  have hc' : X ψ = Finsupp.linearCombination ℂ φ c := by
    rw [← hc, Finsupp.linearCombination_apply]
  have hCoeff (k : K) : ⟪φ k, X ψ⟫_ℂ = c k := by rw [hc', hφ.inner_right_finsupp]
  have hCoeff' (k : K) : ⟪X ψ, φ k⟫_ℂ = conj (c k) := by rw [hc', hφ.inner_left_finsupp]
  have hSupport : (Function.support fun k => (ε k - E) * (‖⟪φ k, X ψ⟫_ℂ‖ : ℂ) ^ 2) ⊆
      c.support := by
    intro k hk
    simp only [Function.mem_support, hCoeff] at hk
    simpa using fun h => hk (by simp [h])
  refine ⟨c.support.finite_toSet.subset hSupport, ?_⟩
  have hSum : X ψ = ∑ k ∈ c.support, c k • φ k := hc.symm
  have hHSum : H (X ψ) = ∑ k ∈ c.support, c k • ε k • φ k := by
    conv_lhs => rw [hSum]
    simp only [map_sum, map_smul, hε]
  have hSquare : (‖X ψ‖ : ℂ) ^ 2 = ∑ k ∈ c.support, (‖c k‖ : ℂ) ^ 2 := by
    rw [← hNorm]
    conv_lhs => enter [3]; rw [hSum]
    simp only [inner_sum, inner_smul_right, hCoeff', Complex.mul_conj']
  have hEnergy : ⟪X ψ, H (X ψ)⟫_ℂ = ∑ k ∈ c.support, ε k * (‖c k‖ : ℂ) ^ 2 := by
    rw [hHSum]
    simp only [inner_sum, inner_smul_right, hCoeff']
    exact Finset.sum_congr rfl fun k _ => by rw [← Complex.mul_conj']; ring
  rw [finsum_eq_sum_of_support_subset _ hSupport, ← hValue, hEnergy, hSquare, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [hCoeff]; ring

end MetaMathlibExt
