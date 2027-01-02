# Two orthonormal bases of a real or complex Hilbert space have the same cardinality

Let $H$ be a Hilbert space over $\mathbb R$ or $\mathbb C$, separable or not. An *orthonormal basis* of $H$ is here an orthonormal subset of $H$ whose linear span is dense in $H$. If $B$ and $C$ are orthonormal bases of $H$, then there is a bijection from $B$ onto $C$.

## Remarks

If $H$ has an orthonormal basis, the common cardinality of its orthonormal bases is called the *Hilbert dimension* of $H$. The statement above does not say that an orthonormal basis exists.

## Expansion

*A vector orthogonal to a basis is $0$.* Let $v\in H$ be orthogonal to every element of $B$. Then $v$ is orthogonal to the linear span of $B$. This span is dense and the inner product with $v$ is continuous, by the Cauchy–Schwarz inequality, so $v$ is orthogonal to every vector of $H$. In particular $\langle v,v\rangle=0$, so $v=0$.

*One of the bases is finite.* Suppose that $B$ is finite. Its linear span is finite-dimensional, so it is complete and therefore closed in $H$. As it is also dense, it is $H$. So $B$ is a finite set that spans $H$. The elements of $C$ are pairwise orthogonal and not $0$, so $C$ is linearly independent, and hence $C$ is finite with $|C|\le|B|$. Now the same argument with $B$ and $C$ exchanged gives $|B|\le|C|$. The case in which $C$ is finite is the same.

*Both bases are infinite.* For $b\in B$ let $C_b=\{c\in C:\langle c,b\rangle\ne0\}$. For every integer $m\ge1$ only finitely many $c\in C$ satisfy $|\langle c,b\rangle|\ge1/m$, so $C_b$ is countable. Every $c\in C$ has norm $1$, so it is not $0$, and by the first step it is not orthogonal to all elements of $B$. So $C$ is the union of the sets $C_b$ with $b\in B$. For each $b\in B$ choose an injection $\iota_b:C_b\to\mathbb N$, and for each $c\in C$ choose $b(c)\in B$ with $c\in C_{b(c)}$. The map $c\mapsto(b(c),\iota_{b(c)}(c))$ from $C$ to $B\times\mathbb N$ is injective. Since $B$ is infinite, $B\times\mathbb N$ has the cardinality of $B$, so there is an injection from $C$ into $B$. By symmetry there is an injection from $B$ into $C$, and the Schröder–Bernstein theorem gives a bijection. This proof is not part of the statement.

- Source-check: look in Conway's book for the result that two bases of a Hilbert space have the same cardinality, compare the statement with it, the definition of a basis included, and give the place.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Orthonormal family](orthonormal-family.md): a subset is orthonormal if the family of its elements, indexed by the subset itself, is orthonormal

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Finite-dimensional subspaces are complete](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Nonzero pairwise orthogonal vectors in a real or complex inner product space are linearly independent](../inner-product-spaces-and-their-completions/orthogonal-set-nonzero-linearly-independent.md)
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [Fourier coefficients along an orthonormal family tend to $0$](../weak-convergence-of-orthonormal-sequences/tendsto-inner-cofinite-zero.md): for a fixed $b$, only finitely many $c\in C$ satisfy $|\langle c,b\rangle|\ge1/m$
- [Multiplying two infinite sizes](../../../SetTheory/cardinal-arithmetic/products-of-infinite-cardinals/multiplying-two-infinite-sizes.md): the cardinality of $B\times\mathbb N$
- [Schröder–Bernstein theorem](../../../SetTheory/cardinal-arithmetic/cantor-schr-der-bernstein-theorem/schroeder-bernstein.md)

## Sources

- John B. Conway, *A Course in Functional Analysis*, 2nd edition, Graduate Texts in Mathematics, vol. 96, Springer-Verlag, 1990 (not read; unverified).
