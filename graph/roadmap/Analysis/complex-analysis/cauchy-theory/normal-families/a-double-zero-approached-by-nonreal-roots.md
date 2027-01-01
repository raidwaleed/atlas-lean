# A double zero approached by nonreal roots

For each positive integer $n$, let $P_n(z)=z^2+1/n$. On $\mathbb R$ these polynomials have no zeros, although they converge uniformly to $x\mapsto x^2$, which has a double zero at the origin.

On $\mathbb C$ the same polynomials converge uniformly to $z\mapsto z^2$, whose zero at the origin also has multiplicity two. Counted with multiplicity, the zeros of $P_n$ are exactly $i/\sqrt n$ and $-i/\sqrt n$; they are distinct and nonreal, and each has multiplicity one. Thus, for every $\varepsilon>0$, the open disc $|z|<\varepsilon$ contains both zeros for all sufficiently large $n$, and their multiplicities add up to the multiplicity of the limit at the origin.

## Proof sketch

The proof uses:

- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): the two distinct complex roots exhaust the roots of the quadratic.

## Remarks

- [Hurwitz’s theorem on zeros in a disc](hurwitz-zero-count.md): the example distinguishes real zeros from the nearby complex zeros.
- [Rouché's theorem on a disc](../isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): the complex count is consistent with the disc comparison of $z^2$ and $z^2+1/n$; the real line alone has no such disc count.

The statement uses:

- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): fixes the positive square root in the two complex roots.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=143), v1.10 (November 5, 2026), §5.4, Example 5.4.8, printed p. 143, following [Theorem 5.4.6, p. 142](https://www.jirka.org/ca/ca.pdf#page=142). The simple multiplicities of the two zeros and the sum of multiplicities are this formalization's computation.
