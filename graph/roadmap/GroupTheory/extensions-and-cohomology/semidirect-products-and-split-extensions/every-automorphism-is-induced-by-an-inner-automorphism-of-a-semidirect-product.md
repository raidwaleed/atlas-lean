# Every automorphism is induced by an inner automorphism of a semidirect product with an infinite cyclic group

Let $N$ be a group and $\alpha$ an [automorphism](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md) of $N$. Let $C_\infty$ be an infinite [cyclic group](../../group-basics/cyclic-groups/cyclic-group.md) with generator $a$. There is exactly one homomorphism $\theta\colon C_\infty \to \operatorname{Aut}(N)$ with $\theta(a) = \alpha$.

Let $G = N \rtimes_\theta C_\infty$ be the [semidirect product](semidirect-product.md). The map $n \mapsto (n, 1)$ is an injective homomorphism $N \to G$, its image $\{(n, 1) : n \in N\}$ is a [normal subgroup](../../group-basics/normal-subgroup.md) of $G$, and the element $g = (1, a)$ of $G$ satisfies

$$
g\,(n, 1)\,g^{-1} = (\alpha(n), 1) \quad \text{for all } n \in N.
$$

Thus, when $N$ is identified with the normal subgroup $\{(n, 1) : n \in N\}$ of $G$, the automorphism $\alpha$ is the restriction to $N$ of the [inner automorphism](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md) $x \mapsto g x g^{-1}$ of $G$.

## Proof sketch

Every element of $C_\infty$ is $a^k$ for exactly one integer $k$, so $\theta(a^k) = \alpha^k$ defines a homomorphism, and it is the only one with $\theta(a) = \alpha$. The image of $N$ is the kernel of the homomorphism $G \to C_\infty$, $(n, c) \mapsto c$, so it is normal. By the multiplication in $G$,

$$
(1, a)(n, 1)(1, a)^{-1} = (\alpha(n), a)(1, a^{-1}) = (\alpha(n), 1).
$$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, 3.16, p. 49.
