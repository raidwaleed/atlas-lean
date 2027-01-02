/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
import Domains.Biology.CancerGenomics.GoOrGrowEntropy
import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Positivity

/-!
# Positive regularized solutions of the go-or-grow model

A classical solution of the regularized go-or-grow problem that starts from positive data stays
positive on the closed domain. The bounds on these solutions in the global existence theorem of
`Domains.Biology.CancerGenomics.GoOrGrowEntropy` therefore hold without assuming positivity.

## References

* N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis:
  tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
  repellence", arXiv:2005.01444 (2020), Section 3: the regularized problem (3.9), Theorem 3.2,
  Lemma 3.4 and the bounds (3.13)–(3.15).
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open WantedExt.Biology.CancerGenomics.GoOrGrowHaptotaxisWanted

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

/-- **Positive data give positive regularized solutions.** Let `Ω ⊆ ℝⁿ` be a bounded smooth domain
with defining function `ρ` (`IsSmoothBoundedDomain`), let `P` be positive parameters, let `D`
satisfy assumption (3.5) (`DiffusivityAssumption`), and let `θ ≥ 1` and `ε ≥ 0`. Let `(m, p, v)` be
a classical solution of the regularized problem (3.9) (`IsClassicalSolutionReg`) whose initial
data `m₀`, `p₀`, `v₀` are positive on `Ω̄`. Then `m(x, t)`, `p(x, t)` and `v(x, t)` are positive
for all `x ∈ Ω̄` and `t ≥ 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the regularized problem (3.9). Positivity of its
classical solutions is proved here. -/
theorem IsClassicalSolutionReg.pos {n : ℕ} {Ω : Set (E n)} {ρ : E n → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω ρ) {P : Parameters} {D : ℝ → ℝ → ℝ → ℝ}
    (hD : DiffusivityAssumption D) {θ ε : ℝ} (hθ : 1 ≤ θ) (hε : 0 ≤ ε) {m₀ p₀ v₀ : E n → ℝ}
    {m p v : E n → ℝ → ℝ} (hs : IsClassicalSolutionReg Ω ρ P D θ ε m₀ p₀ v₀ m p v)
    (hi : ∀ x ∈ closure Ω, 0 < m₀ x ∧ 0 < p₀ x ∧ 0 < v₀ x) :
    ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → 0 < m x t ∧ 0 < p x t ∧ 0 < v x t := by
  -- The comparison is stated for an entropy model; only its domain matters here, so any
  -- sufficiently small repellence sensitivity will do.
  let f : ℝ → E n → ℝ := fun _ _ => 0
  have hA := pBound_pos P Ω f
  obtain ⟨_, _, C₂, _, hC₂, h⟩ := hD.2 _ _ hA (one_pos.trans_le (one_le_vBound Ω f))
  have hc : 0 < 4 * P.γ * C₂ / (P.μ * pBound P Ω f ^ 2) :=
    div_pos (mul_pos (mul_pos four_pos P.γ_pos) hC₂) (mul_pos P.μ_pos (pow_pos hA 2))
  let M : EntropyModel n := ⟨Ω, ρ, hΩ, { P with c₂ := _, c₂_pos := half_pos hc }, D, hD, f, f, C₂,
    hC₂, fun m p v hm hp hv => (h m p v hm hp hv).1, half_lt_self hc⟩
  exact M.classical_pos hD hθ hε hs hi

/-- **Global weak solutions and bounds for all regularized solutions.** Let `1 ≤ n ≤ 3`, let
`Ω ⊆ ℝⁿ` be a bounded smooth domain with defining function `ρ` (`IsSmoothBoundedDomain`), let `P`
be positive parameters (`Parameters`), and let the diffusivity `D` satisfy assumption (3.5)
(`DiffusivityAssumption`). Let `m₀`, `p₀`, `v₀` be initial data (`InitialData`), let
`θ > max {2, n}`, and let `m₀ε`, `p₀ε`, `v₀ε` be approximating families of these data
(`ApproxData`, (3.10)–(3.11)) whose values `p₀ε ε x` and `v₀ε ε x` (`ε ∈ (0, 1)`, `x ∈ Ω`) and
masses `∫_Ω m₀ε ε` (`ε ∈ (0, 1)`) form sets bounded above. Write `A = pBound P Ω p₀ε`,
`L = vBound Ω v₀ε` and `B = massBound P Ω p₀ε m₀ε`. Let `C₂ > 0` satisfy `C₂ ≤ D m p v` for all
`m ≥ 0`, `p ∈ [0, A]` and `v ∈ [0, L]`, and let `c₂ < 4γC₂/(μA²)`. Then:

* there is a global weak solution `(m, p, v)` (`IsGlobalWeakSolution`, Definition 3.1) with
  `m ∈ L^∞((0, ∞); L¹(Ω))` (for some `K`, almost every `t > 0` has `m(·, t) ∈ L¹(Ω)` with
  `∫_Ω |m(·, t)| ≤ K`) and `p, v ∈ L^∞(Ω × (0, ∞))`;
* for every `ε ∈ (0, 1)`, every classical solution `(m, p, v)` of the regularized problem (3.9)
  with initial data `m₀ε ε`, `p₀ε ε`, `v₀ε ε` (`IsClassicalSolutionReg`, with exponent `θ` and
  regularization `ε`) satisfies, for every `t ≥ 0`, `p(x, t) ≤ A` and `v(x, t) ≤ L` for all
  `x ∈ Ω̄`, and `∫_Ω m(·, t) ≤ B`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, Theorem 3.2 and Lemma 3.4 ((3.13)–(3.15)).
The positivity of the regularized solutions used here is `IsClassicalSolutionReg.pos`. -/
theorem exists_globalWeakSolution_and_regularized_bounds {n : ℕ} (hn1 : 1 ≤ n)
    (hn3 : n ≤ 3) {Ω : Set (E n)} {ρ : E n → ℝ} (hΩ : IsSmoothBoundedDomain Ω ρ)
    (P : Parameters) {D : ℝ → ℝ → ℝ → ℝ} (hD : DiffusivityAssumption D)
    {m₀ p₀ v₀ : E n → ℝ} (h₀ : InitialData Ω m₀ p₀ v₀) {θ : ℝ} (hθ : max 2 (n : ℝ) < θ)
    {m₀ε p₀ε v₀ε : ℝ → E n → ℝ} (hε : ApproxData Ω ρ m₀ p₀ v₀ m₀ε p₀ε v₀ε)
    (hpb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ω, p₀ε ε x = y})
    (hvb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ω, v₀ε ε x = y})
    (hmb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∫ x in Ω, m₀ε ε x = y})
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hDC₂ : ∀ m p v : ℝ, 0 ≤ m → p ∈ Icc 0 (pBound P Ω p₀ε) → v ∈ Icc 0 (vBound Ω v₀ε) →
      C₂ ≤ D m p v)
    (hc₂ : P.c₂ < 4 * P.γ * C₂ / (P.μ * pBound P Ω p₀ε ^ 2)) :
    (∃ m p v : E n → ℝ → ℝ, IsGlobalWeakSolution Ω P D m₀ p₀ v₀ m p v ∧
      (∃ K : ℝ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        MemLp (fun x => m x t) 1 (volume.restrict Ω) ∧ (∫ x in Ω, ‖m x t‖) ≤ K) ∧
      MemLp (fun z : E n × ℝ => p z.1 z.2) ⊤ (volume.restrict (Ω ×ˢ Ioi 0)) ∧
      MemLp (fun z : E n × ℝ => v z.1 z.2) ⊤ (volume.restrict (Ω ×ˢ Ioi 0))) ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ m p v : E n → ℝ → ℝ,
      IsClassicalSolutionReg Ω ρ P D θ ε (m₀ε ε) (p₀ε ε) (v₀ε ε) m p v →
      ∀ t : ℝ, 0 ≤ t →
        (∀ x ∈ closure Ω, p x t ≤ pBound P Ω p₀ε ∧ v x t ≤ vBound Ω v₀ε) ∧
          (∫ x in Ω, m x t) ≤ massBound P Ω p₀ε m₀ε := by
  obtain ⟨hw, hb⟩ := exists_globalWeakSolution_of_small_repellence hn1 hn3 hΩ P hD h₀ hθ hε hpb hvb
    hmb hC₂ hDC₂ hc₂
  refine ⟨hw, fun ε he m p v hs => hb ε he m p v hs ?_⟩
  exact hs.pos hΩ hD (by linarith only [hθ, le_max_left 2 (n : ℝ)]) he.1.le (hε.1 ε he).2.2.2.1

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
