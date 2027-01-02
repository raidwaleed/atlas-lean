/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.FiniteNInterparticleDistanceWanted

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-- **Finite-particle law of one inter-particle distance.** Let $N\ge 2$. On a
probability space, take measurable particle positions and measurable draws for the
turnover steps. At each step the ordered pair is uniform on distinct indices, and
the offset is independent of the pair. Together they are independent of the
initial configuration and all previous draws. Almost surely, only the first
particle in the pair is replaced, at the position of the second plus the offset.
The initial positions $X_1^0,\ldots,X_N^0$ are independent and identically
distributed (locations in arXiv:2409.19175v1, §1).
The common offset law is symmetric and centered with finite second moment
$\sigma^2>0$.

Write $\bar X_k^n=(X_k^n-\langle X^n\rangle)/\sqrt N$, where $\langle X^n\rangle$
is the mean position. The signed difference $D_{12}^n=\bar X_1^n-\bar X_2^n$
converges in law to a probability measure $\mu_N$. If $\xi$ is the characteristic
function of the offset $\Delta$, then for every $s\in\mathbb R$,
$\psi_N(s)=\xi(s/\sqrt N)/\bigl((N-1)-(N-2)\xi(s/\sqrt N)\bigr)$ is the
characteristic function of $\mu_N$. For $N>2$,
$\mu_N=\frac{1}{N-2}\sum_{k\ge 1}\bigl(\frac{N-2}{N-1}\bigr)^k\lambda_N^{*k}$,
where $\lambda_N^{*k}$ is the law of the sum of $k$ independent copies of
$\Delta/\sqrt N$.

Source: Cecilia González-Tokman and Dietmar B. Oelz, “Asymptotic limits of
transient patterns in a continuous-space interacting particle system,”
Proceedings of the Royal Society A 480 (2024), 20230754; arXiv:2409.19175v1,
Sections 1–2 and Theorem 3.1. -/
theorem_wanted exists_interparticleDistance_limitLaw
    (N : ℕ) (hN : 2 ≤ N)
    {Ω : Type*} [_mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (ν : Measure ℝ) [_hν : IsProbabilityMeasure ν]
    (σ : ℝ) (_hpos : 0 < σ ^ 2)
    (_hsymm : Measure.map (fun x : ℝ => -x) ν = ν)
    (_hcenter : (∫ x : ℝ, x ∂ν) = 0)
    (_hsq : Integrable (fun x : ℝ => x ^ 2) ν)
    (_hvar : (∫ x : ℝ, x ^ 2 ∂ν) = σ ^ 2)
    (X : ℕ → Ω → Fin N → ℝ)
    (pair : ℕ → Ω → Fin N × Fin N) (offset : ℕ → Ω → ℝ)
    (_hX : ∀ n, Measurable (X n))
    (_hinitIndep : iIndepFun (fun (k : Fin N) (ω : Ω) => X 0 ω k) P)
    (_hinitLaw : ∀ i j : Fin N,
      Measure.map (fun ω => X 0 ω i) P = Measure.map (fun ω => X 0 ω j) P)
    (_hpair : ∀ n, Measurable (pair n))
    (_hoffset : ∀ n, Measurable (offset n))
    (_huniform : ∀ (n : ℕ) (i j : Fin N),
      P {ω | pair n ω = (i, j)} =
        if i = j then 0 else ((N * (N - 1) : ℕ) : ℝ≥0∞)⁻¹)
    (_hlaw : ∀ n, Measure.map (offset n) P = ν)
    (_hind : ∀ n, IndepFun (pair n) (offset n) P)
    (_hfresh : ∀ n : ℕ,
      IndepFun
        (fun ω => (X 0 ω, fun t : Fin n => (pair t.val ω, offset t.val ω)))
        (fun ω => (pair n ω, offset n ω)) P)
    (_hupdate : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ k : Fin N,
      X (n + 1) ω k =
        if k = (pair n ω).1 then X n ω (pair n ω).2 + offset n ω
        else X n ω k) :
    let r := Real.sqrt (N : ℝ)
    let barX (n : ℕ) (ω : Ω) (k : Fin N) : ℝ :=
      (X n ω k - (∑ j : Fin N, X n ω j) / (N : ℝ)) / r
    let D (n : ℕ) (ω : Ω) : ℝ :=
      barX n ω (Fin.castLE hN (0 : Fin 2)) -
        barX n ω (Fin.castLE hN (1 : Fin 2))
    let sumLaw (k : ℕ) : Measure ℝ :=
      Measure.map (fun x : Fin k → ℝ => ∑ i, x i / r)
        (Measure.pi (fun _ : Fin k => ν))
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ => ∫ ω, f (D n ω) ∂P) atTop
          (𝓝 (∫ x, f x ∂μ))) ∧
      (∀ s : ℝ, charFun μ s =
        charFun ν (s / r) /
          (((N : ℂ) - 1) - ((N : ℂ) - 2) * charFun ν (s / r))) ∧
      (2 < N → μ = Measure.sum (fun k : ℕ =>
        ENNReal.ofReal
          (((((N : ℝ) - 2) / ((N : ℝ) - 1)) ^ (k + 1)) / ((N : ℝ) - 2)) •
            sumLaw (k + 1)))

end WantedExt.Biology.FiniteNInterparticleDistanceWanted
