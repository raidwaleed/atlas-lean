# Mixtures of exponentials with disjoint rates and close Laplace transforms

Let $n\ge1$ be an integer and $0<\varepsilon\le\frac12$. For $0\le j\le n$ put

$$
T_j=1-\varepsilon+\frac{2\varepsilon j}n,\qquad p_j=2^{1-n}\binom nj .
$$

Let $\mu$ be the measure with the mass $p_j$ at $T_j$ for the even $j$, and $\nu$ the measure with the mass $p_j$ at $T_j$ for the odd $j$. Then $\mu$ and $\nu$ are probability measures with $\lfloor n/2\rfloor+1$ and $\lceil n/2\rceil$ atoms in $[1-\varepsilon,1+\varepsilon]$. They have no atom in common, so their total-variation distance $\sup_A|\mu(A)-\nu(A)|$ is $1$. For all $d\ge0$

$$
\int e^{-Td}\,\mu(dT)-\int e^{-Td}\,\nu(dT)=2^{1-n}\,e^{-(1-\varepsilon)d}\bigl(1-e^{-2\varepsilon d/n}\bigr)^n,
$$

and this number is between $0$ and $2\,(2\varepsilon/e)^n$.

For $n=2k-1$ both measures have $k$ atoms. So for each $k$ there are two mixtures of $k$ exponentials, with rates that are all different, whose curves differ by at most a constant times $\varepsilon^{2k-1}$ on the whole half-line. For $n=2$ the measures are $\frac12(\delta_{1-\varepsilon}+\delta_{1+\varepsilon})$ and $\delta_1$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Binomial theorem in a commutative semiring](../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md): use $(1+1)^n$ and $(1-1)^n$ for the masses, then $(1-z)^n$ for the transforms.
- Positivity of $\binom nj$ for $0\le j\le n$ (Mathlib, `Nat.choose_pos`).
- [Sum over a union of pairwise disjoint finite sets](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md): separate the even and odd indices.
- [Multiplying a finite sum by a constant](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): real singletons are Borel since their complements are open.
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): the even support is a finite disjoint union of Borel singletons.
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): each probability assigns any event mass at most one.
- [Weighted point evaluation for arbitrary nonnegative integrands](../../../../MeasureTheory/integration/weighted-point-masses/lintegral-weighted-point-masses.md): evaluate the transforms on the two finite supports.
- [Complex exponential in real coordinates](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): with imaginary part zero, the exponential laws below restrict to real inputs.
- [Value of the complex exponential at zero](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [The real exponential function is strictly positive](../../../../Biology/biochemistry/molecular-foundations/two-state-unfolding-model/equilibrium-constant-pos.md)
- [Order comparison of real exponentials](../../fourier-series/convergence-of-fourier-series/insulated-interval/order-comparison-of-real-exponentials.md)
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Natural powers of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md)
- [Linear lower bound for the exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): use $e^{-x}\ge 1-x$ and $e^{y-1}\ge y$.

## Expansion

The even and odd binomial sums add to $2^n$ and differ by zero since $n\ge1$. The normalization gives mass one on each side. The grid is strictly increasing; the even indices start at zero and the odd ones at one, both with step two. The even support witnesses total-variation distance one.

Set $a=1-\varepsilon$ and $z=e^{-2\varepsilon d/n}$. Factoring $2^{1-n}e^{-ad}$ from the signed sum leaves $\sum_{j=0}^n\binom nj(-z)^j=(1-z)^n$. Since $0\le1-z\le 2\varepsilon d/n$, the difference is nonnegative and, with $y=ad/n$, is bounded above by

$$2\left(\frac{\varepsilon}{a}y e^{-y}\right)^n\le2\left(\frac{\varepsilon}{ae}\right)^n\le2(2\varepsilon/e)^n.$$

For the matching direction, see [A lower bound for separated exponential mixtures](a-lower-bound-for-separated-exponential-mixtures.md). For $n=2k-1$ the smallest distance between rates from opposite supports here is $2\varepsilon/(2k-1)$. Thus for fixed $k$ and $0<\eta\le2/(2k-1)$, among pairs with this cross-support distance at least $\eta\varepsilon$, the smallest possible uniform error in the sense of an infimum is bounded above and below by positive multiples of $\varepsilon^{2k-1}$. The constants may depend on $k$ and $\eta$.

## Related topics

- [Sharp support separation for two exponential records on a grid](sharp-support-separation-for-two-exponential-records-on-a-grid.md): two different mixtures as here have different values at one of any $2k$ equally spaced points.

## Sources

- The statement and its proof are derived here.
- Mathlib, [`Nat.choose_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L119-L122 "Nat.choose_pos").
