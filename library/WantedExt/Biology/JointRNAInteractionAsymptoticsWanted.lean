/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import Domains.Biology.ComputationalBiology.RNAJointStructures

@[expose] public section

namespace WantedExt.Biology.JointRNAInteractionAsymptoticsWanted

open scoped BigOperators
open Domains.Biology.ComputationalBiology.RNAJointStructures (canonicalCount)

/-- **Asymptotic enumeration of joint RNA–RNA interaction structures.** For
$\sigma\ge 1$, let $J_\sigma(s)$ count canonical joint structures of total length
$s$, and let $\mathbf T_\sigma$ be the ordinary generating function for one strand.
Then $\mathbf J_\sigma(z)=\mathbf T_\sigma(z)^2\mathbf U(\zeta_\sigma(z))$, where
$\zeta_\sigma(z)=z^{2\sigma}\mathbf T_\sigma(z)^2/
(1-z^2-z^{2\sigma}(\mathbf T_\sigma(z)^2-1))$ and
$\mathbf U(w)=(1+3w+w^2-\sqrt{D(w)})/(2w(w+2))$, continued at zero, with
$D(w)=1-2w-9w^2-10w^3-3w^4$. The series $\mathbf J_\sigma$ is quadratic over
$\mathbb Q(z,\mathbf T_\sigma)$ and has degree at most four over $\mathbb Q(z)$.
For $1\le\sigma\le9$, there is a $c_\sigma>0$ such that
$J_\sigma(s)\sim c_\sigma s^{-3/2}\gamma_\sigma^{-s}$. Here $\gamma_\sigma$ is
the least positive solution of $\zeta_\sigma(z)=\rho$ on the domain of the
generating series and quotient, and $\rho\approx0.22144$ is the least positive
zero of $D$. The first three reciprocal growth radii are approximately $3.48766$,
$2.24338$, and $1.86724$; the first two amplitudes are approximately $1.6527921$
and $4.3011932$.

Source: Thomas J. X. Li and Christian M. Reidys, “Combinatorics of RNA-RNA
interaction” (2010), arXiv:1006.2924v1. -/
theorem_wanted jointStructureEnumeration :
    let D : ℝ → ℝ := fun x => 1 - 2*x - 9*x^2 - 10*x^3 - 3*x^4
    -- Rationalizing both radicals gives the required branches also at zero.
    let U : ℝ → ℝ := fun x =>
      2 * (1 + x)^2 / (1 + 3*x + x^2 + Real.sqrt (D x))
    let F : ℝ → ℝ := fun x => 2 / (1 + Real.sqrt (1 - 4*x))
    let sec : ℕ → ℝ → ℝ := fun σ x =>
      let u := x^(2*σ - 2) / (x^(2*σ) - x^2 + 1)
      let b := u*x^2 - x + 1
      F (u*x^2 / b^2) / b
    let den : ℕ → ℝ → ℝ → ℝ := fun σ x t =>
      1 - x^2 - x^(2*σ) * (t^2 - 1)
    let ζ : ℕ → ℝ → ℝ → ℝ := fun σ x t =>
      x^(2*σ) * t^2 / den σ x t
    ∃ ρ : ℝ, IsLeast {x : ℝ | 0 < x ∧ D x = 0} ρ ∧
      |ρ - 0.22144| < 0.00001 ∧
      ∀ σ : ℕ, 1 ≤ σ →
        let t : ℕ → ℕ := fun s => canonicalCount σ s 0
        let j : ℕ → ℕ := fun s =>
          ∑ m ∈ Finset.range (s + 1), canonicalCount σ m (s - m)
        let L := FractionRing (PowerSeries ℚ)
        let emb := algebraMap (PowerSeries ℚ) L
        let X := emb (PowerSeries.X (R := ℚ))
        let T := emb (PowerSeries.mk (fun s => (t s : ℚ)))
        let J := emb (PowerSeries.mk (fun s => (j s : ℚ)))
        let K₀ := IntermediateField.adjoin ℚ ({X} : Set L)
        let K := IntermediateField.adjoin ℚ ({X, T} : Set L)
        (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x| < r →
          HasSum (fun s : ℕ => (t s : ℝ) * x^s) (sec σ x) ∧
          HasSum (fun s : ℕ => (j s : ℝ) * x^s)
            ((sec σ x)^2 * U (ζ σ x (sec σ x)))) ∧
        IsIntegral (↥K) J ∧ (minpoly (↥K) J).natDegree = 2 ∧
        IsIntegral (↥K₀) J ∧ (minpoly (↥K₀) J).natDegree ≤ 4 ∧
        (σ ≤ 9 → ∃ γ c : ℝ,
          IsLeast {x : ℝ | 0 < x ∧ ∃ v : ℝ,
            HasSum (fun s : ℕ => (t s : ℝ) * x^s) v ∧
            den σ x v ≠ 0 ∧ ζ σ x v = ρ} γ ∧
          0 < c ∧
          Filter.Tendsto
            (fun s : ℕ =>
              (j s : ℝ) / (c * (s : ℝ)^(-(3 : ℝ) / 2) * (γ^s)⁻¹))
            Filter.atTop (nhds (1 : ℝ)) ∧
          (σ = 1 → |γ⁻¹ - 3.48766| < 0.00001 ∧
            |c - 1.6527921| < 0.0000001) ∧
          (σ = 2 → |γ⁻¹ - 2.24338| < 0.00001 ∧
            |c - 4.3011932| < 0.0000001) ∧
          (σ = 3 → |γ⁻¹ - 1.86724| < 0.00001))

end WantedExt.Biology.JointRNAInteractionAsymptoticsWanted
