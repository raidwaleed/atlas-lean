# Coordinatewise convergence without weak convergence in $\ell^2$

In the complex sequence space $\ell^2(\mathbb N)$, index the coordinates starting at $1$. For each $n\ge 1$, let $e_n$ have entry $1$ at $n$ and $0$ elsewhere, and put $u_n=n e_n$. For each fixed $k$, the $k$-th entry of $u_n$ tends to $0$ as $n\to\infty$. Yet the sequence $(u_n)$ is unbounded in norm and has no weak limit.

Indeed, the single test vector $v=(k^{-3/4})_{k\ge1}$ belongs to $\ell^2(\mathbb N)$ and gives $\langle u_n,v\rangle=n^{1/4}$. These pairings do not converge. A weak limit $u$ would require $\langle u_n,y\rangle\to\langle u,y\rangle$ for every $y\in\ell^2(\mathbb N)$.

## Depends on

- [The sequence space $\ell^2(\mathbb{N}, \mathbb{K})$](../../operator-theory/integral-and-multiplication/ces-ro-operator/cesaro-space.md)
- [The unit vectors form a Schauder basis of ℓᵖ](../../banach-spaces/sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md)
- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded sequences](../../sequences-and-series/summability/permanent-summability-methods/is-bounded.md): applied to the sequence of norms.

## Proof depends on

- [Reciprocal real powers on the natural numbers](../../sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md): the $p$-series test at $p=3/2>1$ for the squared moduli $|v_k|^2=1/k^{3/2}$, $k\ge1$.
- [Square-summable sequences lie in ℓ²](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/mem-p-of-summable-norm-sq.md)
- [Bergman coefficients as inner products with monomials](../../complex-analysis/analytic-function-spaces/bergman-space/bergman-coeff-eq-inner.md): the sequence identity $\langle e_n,y\rangle=y_n$ applied to $y=v$, with coordinates numbered from $1$ here.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.6, Example 8.42, p. 206, for the rescaled vectors, coordinate limits and explicit test vector; opening definition and Example 8.38, p. 204, for weak convergence by inner products and the indexing of the coordinate vectors.
- Mathlib, [`Real.summable_one_div_nat_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/PSeries.lean#L315), for the series test; Hunter and Nachtergaele, *Applied Analysis*, §8.6, Example 8.38, p. 204, for the coordinate identity.

## Related topics

- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md)
- [Weakly convergent sequences are norm-bounded (weak topology form)](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/bdd-above-norm-range-of-tendsto-weak-spa.md)
