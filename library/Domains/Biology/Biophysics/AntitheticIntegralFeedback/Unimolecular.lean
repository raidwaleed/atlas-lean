/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Occupancy
public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Equilibrium
public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Means
public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Foster

/-! # Unimolecular tracking

The theorem below combines the network estimates in `Network` through `Foster` with
`Equilibrium` (existence of a balanced law), `Energy` and `Occupancy` (convergence of
the jump–hold process). `Means` evaluates the limiting expectations.
-/

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix Internal

variable {d K : ℕ}

/-- **Antithetic control of unimolecular networks** (Briat–Gupta–Khammash 2016, Theorem 2). Let
`net` be an open-loop network (propensities nonnegative, and positive only where the jump stays
in `ℕ^{d+1}`) with state space `𝒮 ⊆ ℕ^{d+1}`: nonempty, closed under open-loop
steps and under the actuation (adding one molecule of `X_1`, index `0`), so that `𝒮 × ℕ × ℕ` is
closed under every closed-loop transition, and irreducible (every state of `𝒮` reaches every
other by open-loop steps). Suppose
`net` is unimolecular on `𝒮`: `prop j x = ∑_i W j i * x i + w₀ j` for `x ∈ 𝒮`, with `w₀ j ≥ 0`.
Let `S` be the stoichiometry matrix and `A = S W`. Assume `A` is Hurwitz stable, the output
controllability condition `A⁻¹ ℓ 0 ≠ 0` holds, and the set-point `μ/θ` (with `μ, θ > 0`) is
accessible: some `c > 0` and `v` with positive entries have `(vᵀ (A + c I))_j < 0` for every `j`
and `vᵀ S w₀ / (c v_ℓ) < μ/θ`. Then for all `η, k > 0` the closed loop is ergodic on `𝒮 × ℕ × ℕ`,
and every jump–hold realization of it started in `𝒮 × ℕ × ℕ` satisfies `E[X_ℓ(t)] → μ/θ`,
`E[X(t)] → limX A (S w₀) k z` coordinatewise and `E[Z_1(t)] → z` with
`z = limZ1 A (S w₀) μ θ k ℓ = -(μ/θ + (A⁻¹ S w₀)_ℓ)/(k A⁻¹ ℓ 0)` and
`limX A (S w₀) k z = -A⁻¹ (S w₀ + k z e_1)`, the solution of the stationary first-moment equations
`0 = A m + S w₀ + k z e_1`, `m_ℓ = μ/θ`. (The source's displayed limits omit `S w₀` and `k`; they
agree with these when `S w₀ = 0` and `k = 1`.)

Source: C. Briat, A. Gupta, M. Khammash, Cell Systems 2 (2016) 15–26, Theorem 2. -/
public theorem isErgodic_and_tendsto_of_unimolecular (net : OpenLoop d K)
    {𝒮 : Set (Fin (d + 1) → ℕ)} (hne : 𝒮.Nonempty)
    (hclosed : ∀ x ∈ 𝒮, ∀ y, net.Step x y → y ∈ 𝒮)
    (hact : ∀ x ∈ 𝒮, Function.update x 0 (x 0 + 1) ∈ 𝒮)
    (hirr : ∀ x ∈ 𝒮, ∀ y ∈ 𝒮, Relation.ReflTransGen net.Step x y)
    (W : Matrix (Fin K) (Fin (d + 1)) ℝ) (w₀ : Fin K → ℝ) (hw₀ : ∀ j, 0 ≤ w₀ j)
    (hlin : ∀ j, ∀ x ∈ 𝒮, net.prop j x = ∑ i, W j i * x i + w₀ j)
    (hHur : IsHurwitz (net.stoichMatrix * W)) (ℓ : Fin (d + 1))
    (hctrl : (net.stoichMatrix * W)⁻¹ ℓ 0 ≠ 0) {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ)
    (hacc : ∃ c : ℝ, 0 < c ∧ ∃ v : Fin (d + 1) → ℝ, (∀ i, 0 < v i) ∧
      (∀ j, (v ᵥ* (net.stoichMatrix * W + c • (1 : Matrix _ _ ℝ))) j < 0) ∧
      v ⬝ᵥ (net.stoichMatrix *ᵥ w₀) / (c * v ℓ) < μ / θ)
    {η k : ℝ} (hη : 0 < η) (hk : 0 < k) :
    IsErgodic (closedLoopRate net μ θ η k ℓ) (𝒮 ×ˢ Set.univ) ∧
      ∀ x₀ ∈ 𝒮 ×ˢ (Set.univ : Set (ℕ × ℕ)), ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        (Y : ℕ → Ω → (Fin (d + 1) → ℕ) × ℕ × ℕ) (E : ℕ → Ω → ℝ),
        IsJumpHold (closedLoopRate net μ θ η k ℓ) P Y E → (∀ᵐ ω ∂P, Y 0 ω = x₀) →
          Tendsto (fun t => ∫ ω, ((stateAt (closedLoopRate net μ θ η k ℓ) Y E ω t).1 ℓ : ℝ) ∂P)
            atTop (𝓝 (μ / θ)) ∧
          (∀ i, Tendsto
            (fun t => ∫ ω, ((stateAt (closedLoopRate net μ θ η k ℓ) Y E ω t).1 i : ℝ) ∂P)
            atTop (𝓝 (limX (net.stoichMatrix * W) (net.stoichMatrix *ᵥ w₀) k
              (limZ1 (net.stoichMatrix * W) (net.stoichMatrix *ᵥ w₀) μ θ k ℓ) i))) ∧
          Tendsto (fun t => ∫ ω, ((stateAt (closedLoopRate net μ θ η k ℓ) Y E ω t).2.1 : ℝ) ∂P)
            atTop (𝓝 (limZ1 (net.stoichMatrix * W) (net.stoichMatrix *ᵥ w₀) μ θ k ℓ)) := by
  obtain ⟨c, hc, v, hv, hn, ha⟩ := hacc
  let D : Problem d K := ⟨net, 𝒮, W, w₀, ℓ, μ, θ, η, k, hne, hclosed, hact, hirr,
    hlin, hw₀, hHur, hctrl, hμ, hθ, hη, hk, c, v, hc, hv, hn, ha⟩
  obtain ⟨π, hπ, hs, hm⟩ := D.foster.equilibrium
  obtain ⟨herg, hlim⟩ := mixing hπ hs
  obtain ⟨he, hx, hz⟩ := D.means hπ hs hm
  refine ⟨herg, ?_⟩
  intro x₀ hx₀ Ω mΩ P Y E h h₀
  have ht := hlim x₀ hx₀ Ω P Y E h h₀
  refine ⟨?_, fun i => ?_, ?_⟩
  · exact he ▸ ht (fun x => x.1 D.ℓ) (fun _ => Nat.cast_nonneg _) (hx D.ℓ).summable
  · exact (hx i).tsum_eq ▸ ht (fun x => x.1 i) (fun _ => Nat.cast_nonneg _) (hx i).summable
  · exact hz.tsum_eq ▸ ht (fun x => x.2.1) (fun _ => Nat.cast_nonneg _) hz.summable

end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted
