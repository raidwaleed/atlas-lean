# Trotter product formula for lower-semibounded operators

On a separable complex Hilbert space $H$, let $C$ be the sum of $A$ and $B$ on $D(A)\cap D(B)$. Assume that each of $A$, $B$ and $C$ is self-adjoint and bounded from below. For every $t\ge0$ and $x\in H$, the following limit holds in $H$-norm:

$$
\lim_{n\to\infty}\bigl(e^{-tA/n}e^{-tB/n}\bigr)^n x=e^{-tC}x.
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Sum of two partial semilinear maps](operator-sum-on-the-common-domain.md)
- [Lower bound for a symmetric Hilbert-space operator](lower-bound-of-a-symmetric-operator.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [The semigroup of a self-adjoint operator bounded from below](semigroup-of-a-self-adjoint-operator-bounded-from-below.md), for $A$, $B$ and $C$
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise](../../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md)

## Expansion

The norm bounds, the continuity and the right derivative of the exponentials have a page of their own, listed first under Proof depends on. After subtracting lower bounds from $A$ and $B$, all exponentials are contractions. The rest is one argument: the telescoping identity $X^n-Y^n=\sum_{j=0}^{n-1}X^{n-1-j}(X-Y)Y^j$ for $X=e^{-\tau A}e^{-\tau B}$ and $Y=e^{-\tau C}$ with $\tau=t/n$, uniform convergence of $(X-Y)/\tau$ to $0$ on the orbit $\{e^{-sC}x:0\le s\le t\}$, which is compact in the graph norm of $C$ for $x\in D(C)$, and the density of $D(C)$. No step of it needs a page. It remains to compare it with the source, which refers to the proof for unitary groups (Teschl, §5.3, pp. 155–156).

Teschl, §5.3, proof of Theorem 5.11, p. 155, states the telescoping identity for the unitary groups without proof; the sentence before Theorem 5.12 on p. 156 refers back to that argument.

## Related topics

- [Trotter product formula for unitary groups](trotter-product-for-unitary-groups.md) — the real-time unitary formula.
- [Trotter product formula](../../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-trotter-product.md) — the normed-algebra formula.
- [Trotter–Kato approximation theorem](../../../trotter-kato-approximation-theorem.md) — its discrete-time version, for contractions $V_n$ and $n(V_n-I)$, gives another proof.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.3, Theorem 5.12, (5.29), p. 156; §1.2, p. 48 (separability convention).
- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., read in the author's online copy of the second edition, SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917; §5.3, proof of Theorem 5.11, p. 155, and Theorem 5.12, p. 156.
