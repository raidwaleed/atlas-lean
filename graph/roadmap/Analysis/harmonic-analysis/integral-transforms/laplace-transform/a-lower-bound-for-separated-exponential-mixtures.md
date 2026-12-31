# A lower bound for separated exponential mixtures

Let $k\ge1$ be an integer, $0<\varepsilon\le1/2$ and $0<\eta\le2$. Let $\mu,\nu$ be Borel probability measures on the real line, each supported on at most $k$ points of $[1-\varepsilon,1+\varepsilon]$. Assume that $|T-S|\ge\eta\varepsilon$ for every atom $T$ of $\mu$ and every atom $S$ of $\nu$. Write $L_\lambda(d)=\int e^{-Td}\,\lambda(dT)$. Then

$$\max_{1\le j\le 2k-1}|L_\mu(j)-L_\nu(j)|\ \ge\ 2\left(\frac{e^{-3/2}\eta\varepsilon}{4}\right)^{2k-1}.$$

The maximum is over integers. No spacing within either mixture or lower bound on its individual masses is required.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [A function on a nonempty finite set attains its maximum](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md)

## Proof depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): real singletons are Borel since their complements are open.
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): intersect a Borel set with the finite support to compute its mass as a sum of singleton masses.
- [Weighted point evaluation for arbitrary nonnegative integrands](../../../../MeasureTheory/integration/weighted-point-masses/lintegral-weighted-point-masses.md): write each transform as a finite sum over its positive masses.
- [Complex exponential in real coordinates](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): with imaginary part zero, the exponential laws below restrict to real inputs.
- [Value of the complex exponential at zero](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [The real exponential function is strictly positive](../../../../Biology/biochemistry/molecular-foundations/two-state-unfolding-model/equilibrium-constant-pos.md)
- [Order comparison of real exponentials](../../fourier-series/convergence-of-fourier-series/insulated-interval/order-comparison-of-real-exponentials.md): the map $T\mapsto e^{-T}$ is strictly decreasing and takes this rate interval into $(0,1)$.
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Linear lower bound for the exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): for $S>T$, $e^{S-T}-1\ge S-T$.
- [Natural powers of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md): at an integer $j$ the transform uses the powers of $e^{-T}$.
- [A function on a nonempty finite set attains its maximum](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md): repeatedly remove the largest remaining node, then reverse the list.
- [Reindexing a finite sum by a bijection](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md): ordering the nodes preserves the two sums.
- [Sum over a union of pairwise disjoint finite sets](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md): partition the signed sum by the two supports.
- [A moment bound from gaps at sign changes](a-moment-bound-from-gaps-at-sign-changes.md): only consecutive nodes of opposite signs need a gap.

## Expansion

At each rate $T$ put a node at $x=e^{-T}$, with weight its mass for $\mu$ or minus its mass for $\nu$. The two supports are disjoint. In increasing node order these weights have total absolute mass two and $1\le r\le2k-1$ sign changes. Across any change, writing the two rates as $T<S$ gives

$$e^{-T}-e^{-S}=e^{-S}(e^{S-T}-1)\ge e^{-3/2}\eta\varepsilon=:\delta,$$

since $S\le1+\varepsilon\le3/2$. The moments are $M_j=L_\mu(j)-L_\nu(j)$. Their zeroth term vanishes, so the positive lower bound $2(\delta/4)^r$ is attained or exceeded at a positive index at most $r$. Replacing $r$ by $2k-1$ weakens this bound since $0<\delta/4<1$.

## Sources

- The argument is derived here.
