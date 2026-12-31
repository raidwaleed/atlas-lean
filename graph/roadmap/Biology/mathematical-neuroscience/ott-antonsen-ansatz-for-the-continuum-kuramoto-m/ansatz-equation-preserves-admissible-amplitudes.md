# The ansatz equation preserves the admissible amplitudes

Let $\Omega$ be real, let $F:[0,\infty)\to\mathbb C$ be continuous, and let $\alpha_0$ be an [admissible](admissible.md) amplitude: continuous and of modulus at most $1$ on the closed lower half-plane, holomorphic on the open lower half-plane, of modulus less than $1$ on the real axis, and tending to $0$ as $\operatorname{Im}w\to-\infty$, uniformly in $\operatorname{Re}w$. Then for every $w$ with $\operatorname{Im}w\le0$ the [ansatz equation](ansatz-field.md)

$$
\partial_t\alpha(w,t)=-\tfrac12\bigl(F(t)\alpha(w,t)^2-\overline{F(t)}\bigr)-i(w-\Omega)\,\alpha(w,t),\qquad \alpha(w,0)=\alpha_0(w),
$$

has exactly one solution on $[0,\infty)$, and for every $t\ge0$ the function $\alpha(\cdot,t)$ is admissible.

## Depends on

- [Admissible amplitudes](admissible.md)
- [Ansatz field](ansatz-field.md)

## Proof depends on

- [For continuous r and Im w ≤ 0, the open unit disk is forward invariant](exists-unique-ansatz-solution.md)
- [Variation of constants for time-varying linear systems](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Maximum-modulus theorem at a local maximum](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/maximum-modulus-at-a-local-maximum.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

The difference of the solutions for two frequencies solves a linear equation. Its solution formula gives continuity and the complex derivative in $w$. The formula for one solution, with the damping $e^{t\operatorname{Im}w}$, gives the decay.

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, <https://arxiv.org/abs/0806.0004>, Section III, for a class of this kind and the claim that the dynamics preserve it (not read; unverified). The bound on the whole closed lower half-plane is part of the definition used here, and it was not compared with the source. The proof for a general forcing is derived here.
