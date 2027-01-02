# Well-posedness for continuous uniformly elliptic diffusion matrices without drift

Fix $d \ge 1$ and use the notation of the [Stroock–Varadhan martingale problem](stroock-varadhan-diffusion-martingale-problem.md). Let $a : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ be bounded and continuous, and suppose there is $\lambda > 0$ with $\langle \xi, a(t, y)\, \xi \rangle \ge \lambda |\xi|^2$ for all $(t, y) \in [0, \infty) \times \mathbb R^d$ and $\xi \in \mathbb R^d$. Then for every $(s, x) \in [0, \infty) \times \mathbb R^d$ the martingale problem for $(0, a)$, that is with zero drift, starting at $(s, x)$ has exactly one solution.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Existence for the Stroock–Varadhan martingale problem with bounded continuous coefficients](existence-for-continuous-coefficients-by-approximation.md): item 2 for the original and extended fields.
- [Uniqueness for diffusion matrices uniformly close to a constant positive definite matrix](uniqueness-of-the-law-for-nearly-constant-diffusions.md)
- [From a countable stopped-path test family to the full martingale problem](../../../markov-chains/martingale-problems/from-a-countable-stopped-path-test-family-to-the-full-martingale-problem.md)
- [Extending a diffusion matrix from a small cylinder](extending-a-diffusion-matrix-from-a-small-cylinder.md)
- [Centered continuation kernel for a diffusion](centered-continuation-kernel-for-a-diffusion.md)
- [Uniqueness up to the exit from a diffusion patch](uniqueness-up-to-the-exit-from-a-diffusion-patch.md)
- [Restarting the space-time process of a diffusion](restarting-the-space-time-process-of-a-diffusion.md)
- [Propagating equality of stopped diffusion laws](propagating-equality-of-stopped-diffusion-laws.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Take a common upper spectral bound and the perturbation tolerance
for that bound and $\lambda$. On each bounded cylinder use one radius
for all starting points. For each extended field apply the existence theorem
for bounded continuous coefficients and the uniqueness theorem near
a constant matrix. Use the resulting centered continuation kernels to
identify the original law up to one local exit.

**Localization.** If two coefficient pairs agree on an open set $U$ of
space-time, and the martingale problem for one of them has exactly one
solution from every starting point, then any two solutions of the other
started at the same point of $U$ agree on $\mathcal B_\tau$, where $\tau$
is the exit time from $U$ (uniqueness is determined locally).

Restart the original problem at successive exits, without assuming a
Markov property for it. Compare stopped histories up to time $T$ or
exit from the ball of radius $R$, then let $R$ increase at fixed $T$.
The remaining task is to formalize these reductions, including the
countable core for the space-time problem.

## Remarks

The source's claims beyond the statement above. The source states existence and uniqueness for zero drift when $a$ is bounded, continuous and nondegenerate at every point $(t, y)$ (Remark 4.14, p. 68), and notes that uniqueness is determined locally: if every point has a neighbourhood on which the coefficients coincide with a pair whose martingale problem has at most one solution from each starting point, then so does the original pair (Remark 4.18, p. 73).

## Sources

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7, Remark 4.14 (p. 68: existence by approximation with smooth coefficients, uniqueness by exit times from small space-time neighbourhoods and conditioning) and Section 4.9, Remark 4.18 (p. 73).
