/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumHallRayNLagrangeSpectrum
import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix
public import MathlibExt.NumberTheory.NLagrangeSpectrumIsClosedNLagrangeSpectrum
public import MathlibExt.NumberTheory.NLagrangeSpectrumMarkoffPointsMemNLagrangeSpectrumIff

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

/-- **Scaled classical spectra lie in the $n$-spectra.** Let $n \ge 1$ be a natural number and
write $L_k$ and $M_k$ for the $k$-Lagrange and $k$-Markoff spectra, so that $L_1$ and $M_1$
are the classical Lagrange and Markoff spectra. Then $n\alpha \in L_n$ for every
$\alpha \in L_1$ and $n\alpha \in M_n$ for every $\alpha \in M_1$; that is,
$n L_1 \subseteq L_n$ and $n M_1 \subseteq M_n$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 13 (`integers-2025-A47-prop-13`). -/
public theorem_wanted smul_spectrum_subset_nSpectrum (n : ℕ) (hn : 1 ≤ n) :
    (fun α => (n : ℝ) * α) '' nLagrangeSpectrum 1 ⊆ nLagrangeSpectrum n ∧
      (fun α => (n : ℝ) * α) '' nMarkoffSpectrum 1 ⊆ nMarkoffSpectrum n

/-- **Isolated minimum of the $p$-Lagrange spectrum for primes below 2000.** For every prime
$p < 2000$, the $p$-Lagrange spectrum $L_p$ has a least element $\alpha$ with the following
properties: $\alpha$ is an isolated point of $L_p$, that is, there is $\varepsilon > 0$ such that
every $\beta \in L_p$ with $|\beta - \alpha| < \varepsilon$ equals $\alpha$; $\alpha$ is
irrational; and $\alpha = \sqrt{r}$ for some rational number $r$.

This is Conjecture 1 of the source for primes below 2000.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Theorem 2 (`integers-2025-A47-thm-2`), with Conjecture 1. -/
public theorem_wanted min_nLagrangeSpectrum_isolated_sqrt_rat_of_prime_lt_2000 (p : ℕ)
    (hp : p.Prime) (hp2000 : p < 2000) :
    ∃ α : ℝ, IsLeast (nLagrangeSpectrum p) α ∧
      (∃ ε > 0, ∀ β ∈ nLagrangeSpectrum p, |β - α| < ε → β = α) ∧
      Irrational α ∧ ∃ r : ℚ, α = Real.sqrt r

/-- **The prime $67$ and continued fraction digits $1$ and $2$.** For an irrational real
number $\xi$, define its complete quotients by $\xi_0 = \xi$ and $\xi_{k+1} = 1/\{\xi_k\}$,
where $\{\cdot\}$ denotes the fractional part, and its continued fraction digits by
$a_k = \lfloor \xi_k \rfloor$. Let $p < 2000$ be a prime. Then there is no irrational $\xi$
such that the digits of both $\xi$ and $p\xi$ eventually all lie in $\{1, 2\}$ if and only
if $p = 67$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Theorem 3 (`integers-2025-A47-thm-3`). -/
public theorem_wanted no_eventually_one_two_contFrac_pair_iff_eq_67 (p : ℕ) (hp : p.Prime)
    (hp2000 : p < 2000) :
    (¬ ∃ ξ : ℝ, Irrational ξ ∧ ∀ᶠ k in atTop,
        ⌊(fun x : ℝ => (Int.fract x)⁻¹)^[k] ξ⌋ ∈ ({1, 2} : Set ℤ) ∧
          ⌊(fun x : ℝ => (Int.fract x)⁻¹)^[k] ((p : ℝ) * ξ)⌋ ∈ ({1, 2} : Set ℤ)) ↔
      p = 67

end

end MetaMathlibExt
