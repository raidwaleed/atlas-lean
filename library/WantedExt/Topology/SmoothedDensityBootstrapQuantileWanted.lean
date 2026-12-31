/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Probability.Quantile
public import MathlibExt.Probability.SampleEmpiricalMeasure
public import MathlibExt.Probability.Statistics.Resampling.BootstrapMeanCLT

@[expose] public section

namespace WantedExt.Topology.SmoothedDensityBootstrapQuantileWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.SampleEmpiricalMeasure

/-- **Smoothed density and its bootstrap quantile.** Let $P$ be a Borel probability law on
$\mathbb R^D$ and fix a bandwidth $h>0$. Suppose $0\le K(r)\le M$ for some finite $M$ and
every $r\ge 0$, and that $u\mapsto K(\|u\|_2)$ is Borel measurable with Lebesgue integral one.
For a probability law $\nu$, write
$S_h(\nu)(x)=\int h^{-D}K(\|x-u\|_2/h)\,d\nu(u)$.
The first component of the pair is the smoothed density $p_h=S_h(P)$.

On a probability space $(\Omega,\mathcal F,\mu)$, suppose the first $n\ge 1$ observations
are measurable, independent, and each has law $P$. At each outcome, let $P_n$ be their
empirical law and set $\widehat p_h=S_h(P_n)$. Holding these observations fixed, draw $n$
times independently from $P_n$. Let $P_n^*$ be the empirical law of those draws and set
$\widehat p_h^*=S_h(P_n^*)$.

For a nonempty compact set $X\subseteq\mathbb R^D$, put
$\|g\|_{\infty,X}=\sup_{x\in X}|g(x)|$. The second component assigns to each outcome the
conditional upper-tail quantile
$Z_\alpha=\inf\{t\in\mathbb R:\Pr^*(\sqrt{n h^D}\,
\|\widehat p_h^*-\widehat p_h\|_{\infty,X}>t)\le\alpha\}$,
where $0<\alpha<1$ and $\Pr^*$ is probability over the resampling draws alone.

Source: B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh,
*Confidence sets for persistence diagrams*, The Annals of Statistics 42 (2014),
arXiv:1303.7117v3, §4.4, (26)–(27) on p. 15, the density formulas on p. 17, and (37)
and the following quantile on p. 18. -/
def_wanted smoothedDensityBootstrapQuantile
    {D n : ℕ} (_hn : 0 < n)
    {Ω : Type*} [_mΩ : MeasurableSpace Ω] (μ : Measure Ω) [_hμ : IsProbabilityMeasure μ]
    (P : Measure (EuclideanSpace ℝ (Fin D))) [_hP : IsProbabilityMeasure P]
    (h : ℝ) (_hh : 0 < h) (K : ℝ → ℝ)
    (_hKrange : ∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → K r ∈ Set.Icc 0 M)
    (_hKmeas : Measurable (fun u : EuclideanSpace ℝ (Fin D) => K ‖u‖))
    (_hKmass : (∫ u : EuclideanSpace ℝ (Fin D), K ‖u‖) = 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D))
    (_hX : ∀ i : Fin n, Measurable (X i) ∧ Measure.map (X i) μ = P)
    (_hInd : iIndepFun (m := fun _ => inferInstance) (fun i : Fin n => X i) μ)
    (A : Set (EuclideanSpace ℝ (Fin D))) (_hAc : IsCompact A) (_hAne : A.Nonempty)
    (α : ℝ) (_hα : α ∈ Set.Ioo 0 1) :
    let E := EuclideanSpace ℝ (Fin D)
    let smooth (ν : Measure E) (x : E) : ℝ :=
      ∫ u, (h ^ D)⁻¹ * K (‖x - u‖ / h) ∂ν
    let observed (ω : Ω) (i : ℕ) := X i ω
    let estimate (s : ℕ → E) : E → ℝ :=
      smooth (sampleEmpiricalMeasure s n : Measure E)
    let statistic (ω : Ω) (b : ℕ → ℕ → E) : ℝ :=
      Real.sqrt ((n : ℝ) * h ^ D) *
        sSup ((fun x => |estimate (b n) x - estimate (observed ω) x|) '' A)
    {v : (E → ℝ) × (Ω → ℝ) //
      v.1 = smooth P ∧
        ∀ ω : Ω, v.2 ω =
          cdfQuantile ((bootstrapMeasure (observed ω)).map (statistic ω)) (1 - α)}

end WantedExt.Topology.SmoothedDensityBootstrapQuantileWanted
