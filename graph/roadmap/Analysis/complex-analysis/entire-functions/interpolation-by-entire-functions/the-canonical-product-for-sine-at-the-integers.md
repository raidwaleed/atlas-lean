# The canonical product for sine at the integers

For each nonnegative integer $N$, put

$$P_N(z)=\pi z\prod_{n=1}^N\left(1-\frac{z^2}{n^2}\right),\qquad z\in\mathbb C.$$

On every compact subset of the plane, $P_N$ converges uniformly to $\sin(\pi z)$. For each compact $K$, the positive partial products $\prod_{n=1}^N(1+|z|^2/n^2)$ converge uniformly on $K$ to a finite function; this is uniform absolute convergence of the product. This includes compact sets containing integers. At $0$ the prefactor vanishes; at a nonzero integer $k$ the product vanishes once $N\geq |k|$.

## Depends on

- [Complex sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compact subsets of the complex plane, with no restriction on the integers they contain.

## Proof depends on

- [Uniform convergence of the sine product on compact sets](../../../sequences-and-series/trigonometric-and-harmonic-series/uniform-convergence-of-the-sine-product-on-compact-sets.md): uniform control of the products without the linear prefactor, on arbitrary compact sets.
- [Convergence along natural initial intervals](../../../../Topology/infinite-sums/initial-products-of-an-unconditional-product/convergence-along-natural-initial-intervals.md): pass to the first $N$ factors in the topology of uniform convergence on the compact set.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): boundedness of the prefactor $\pi z$ on compact sets.
- [Finite sine products converge at every complex argument](../../../sequences-and-series/trigonometric-and-harmonic-series/euler-s-infinite-product-for-the-sine/finite-sine-products-converge-at-every-complex-a.md): the pointwise limit with the prefactor, including at zero.
- [Uniqueness of a Hausdorff limit](../../../sequences-and-series/limits-of-real-sequences/unique-limit.md): identify the uniform limit at each point.
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): compactness of the set of values $i|z|$ for $z\in K$, used for the positive products.
- [Zeros of the complex sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-sine.md): the integer zeros of the limit match the zeros supplied by the prefactor and the finite factors.

## Sources

- [Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10 (5 November 2026)][lebl2026gcca], §8.2.2, [Proposition 8.2.6, pp. 203–204](https://www.jirka.org/ca/ca.pdf#page=204), and [Definition 8.1.6, p. 198](https://www.jirka.org/ca/ca.pdf#page=198), for the product and the meaning of uniform absolute convergence. Lebl pairs opposite zeros using Theorem 8.2.4, p. 201, and compares logarithmic derivatives. The rectangle argument for the cotangent expansion is Exercise 8.2.6(a–c), p. 204.
- [Robert Gardner, *Complex Variables*, East Tennessee State University, §3.34, revised 16 April 2024][gardner2024trigonometric], [Lemma 3.34.B, p. 4](https://faculty.etsu.edu/gardnerr/5337/notes/Chapter3-34.pdf#page=4) (not read; unverified), for the zeros of complex sine.
- Mathlib: [pointwise convergence with the prefactor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/EulerSineProd.lean#L275-L277), [uniform convergence without it](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L122-L127) and [the sine zero set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46-L54). The [normalized quotient formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L129-L140) excludes zero.

[lebl2026gcca]: https://www.jirka.org/ca/ca.pdf
[gardner2024trigonometric]: https://faculty.etsu.edu/gardnerr/5337/notes/Chapter3-34.pdf
