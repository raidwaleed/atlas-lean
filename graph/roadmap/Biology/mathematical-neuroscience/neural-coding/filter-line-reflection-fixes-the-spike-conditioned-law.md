# Filter-line reflection fixes the spike-conditioned law

Let $S$ be a random stimulus in $\mathbb R^d$, $d\ge 1$, and let $Y\in\{0,1\}$ indicate a spike on the same probability space. Assume $E\|S\| < \infty$ and that $S$ is spherically symmetric about zero: $OS$ has the law of $S$ for every orthogonal matrix $O$. For a nonzero filter $w\in\mathbb R^d$ and a Borel function $N:\mathbb R\to[0,1]$, suppose

$$
E[Y\mid\sigma(S)]=N(w\cdot S)\quad\text{almost surely},\qquad p=E[N(w\cdot S)]>0.
$$

For $s\in\mathbb R^d$ define the projection onto the line $\mathbb R w$ and reflection in that line by

$$
P(s)=\frac{w\cdot s}{\|w\|^2}w,\qquad R(s)=2P(s)-s.
$$

Then $R$ is orthogonal and $w\cdot R(s)=w\cdot s$ for every $s$. In dimension one $R$ is the identity. The random vectors $R(S)$ and $S$ have the same law both before and after conditioning on a spike. Explicitly, for every Borel set $B\subseteq\mathbb R^d$,

$$
\begin{aligned}
\mathbb P(R(S)\in B)&=\mathbb P(S\in B),\\
\mathbb P(R(S)\in B\mid Y=1)&=\mathbb P(S\in B\mid Y=1).
\end{aligned}
$$

The spherical symmetry assumption concerns the original law of $S$. The conditional symmetry asserted here is invariance under $R$.

## Depends on

- [Spherical symmetry of a law](../consistency-of-the-spike-triggered-average/is-spherical.md) and [equality in distribution](../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) and [conditioning a measure on an event](../../../Probability/foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Reflection in a subspace](../../../Geometry/euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/the-affine-isometry-reflecting-in-a-subspace.md)

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md) and [criteria for a real matrix to be orthogonal](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/plane-symmetry-groups/criteria-for-a-real-orthogonal-matrix.md)
- [The stimulus law given a spike in a linear–nonlinear model](ln-spike-conditioned-stimulus-law.md) for the probability $p$ of a spike and the conditional probabilities of Borel sets
- [Change of variables for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)

## Sources

- E. J. Chichilnisky, A simple white noise analysis of neuronal light responses, Network: Comput. Neural Syst. 12 (2001), 199–213, equation (1) and the derivation that follows (not read; unverified). <https://doi.org/10.1080/713663221>
- The formulation in terms of the full conditional law is derived here.
