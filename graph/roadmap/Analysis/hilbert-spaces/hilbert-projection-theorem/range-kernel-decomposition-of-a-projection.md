# Range–kernel decomposition of a projection

Let $X$ be a [linear space](../../../Algebra/modules/module.md) over $\mathbb R$ or $\mathbb C$, that is, a real or complex vector space, and let $P:X\to X$ be a [linear map](../../../Algebra/modules/linear-map.md) over the same field satisfying $P^2=P$. Write $\ker P=\{x\in X:Px=0\}$ for its [kernel](../../../GroupTheory/group-basics/group-homomorphism-kernel.md). Then $X$ is the direct sum of the [range](../../../Algebra/modules/range-linear-map.md) $\operatorname{ran}P$ and $\ker P$: every $x\in X$ can be written in exactly one way as $x=y+z$ with $y\in\operatorname{ran}P$ and $z\in\ker P$. In symbols,

$$
X=\operatorname{ran}P\oplus\ker P.
$$

## Depends on

- [Linear map](../../../Algebra/modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md)
- [Module over a semiring](../../../Algebra/modules/module.md): over the field $\mathbb R$ or $\mathbb C$, a real or complex vector space
- [Kernel of a homomorphism from a group](../../../GroupTheory/group-basics/group-homomorphism-kernel.md): the kernel for the underlying additive groups

## Proof depends on

None.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.1, Definition 8.1 and Theorem 8.2(a), pp. 187–188, with its proof on p. 188.
