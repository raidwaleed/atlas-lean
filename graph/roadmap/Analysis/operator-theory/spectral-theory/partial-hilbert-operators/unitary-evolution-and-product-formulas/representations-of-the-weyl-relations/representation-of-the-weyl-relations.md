# Representation of the Weyl relations

Fix $n\ge1$ and write $a\cdot b=\sum_{k=1}^na_kb_k$ for $a,b\in\mathbb{R}^n$. Let $H$ be a complex Hilbert space, that is, a complex inner product space that is complete for the norm $\|x\|=\langle x,x\rangle^{1/2}$. A *representation of the Weyl relations* for $n$ degrees of freedom on $H$ is a pair $(U,V)$ of strongly continuous unitary representations of the additive group $\mathbb{R}^n$ on $H$ such that

$$
U(a)V(b)=e^{-ia\cdot b}\,V(b)U(a)\qquad(a,b\in\mathbb{R}^n).
$$

Thus $U(0)=V(0)=I$, $U(a+a')=U(a)U(a')$ and $V(b+b')=V(b)V(b')$, every $U(a)$ and $V(b)$ is unitary, and for each $x\in H$ the maps $a\mapsto U(a)x$ and $b\mapsto V(b)x$ from $\mathbb{R}^n$ to $H$ are norm-continuous. The space $H$ need not be separable, and $H=\{0\}$ is allowed. These relations are the Weyl form of the canonical commutation relations.

## Depends on

- [Positive-definite real or complex inner product](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md), for the inner product of $H$.
- [Complete uniform space](../../../../../../Topology/uniform-spaces/complete-space.md), for the completeness of $H$.
- [Strongly Continuous Unitary Representation](../../../../../operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md)

## Related topics

- [Hilbert space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Stone's theorem on one-parameter unitary groups](../stone-theorem-unitary-groups.md) — for separable $H$, it gives each of the groups $t\mapsto U(ta)$ and $t\mapsto V(tb)$, $t\in\mathbb{R}$, a self-adjoint generator.
- [No finite-dimensional canonical commutation relation](../../../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/no-finite-dim-canonical-commutator.md)

## Sources

- Jan Dereziński, "Introduction to Representations of the Canonical Commutation and Anticommutation Relations", in *Large Coulomb Systems*, Lecture Notes in Physics 695, Springer, 2006, 63–143, cited from Preprint ESI 1741 (2005), §3.2, (19)–(20) and the relation following them, with $U(a)=W^\pi(a,0)$ and $V(b)=W^\pi(0,b)$.
- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.1, (4.1) and Theorem (Stone–von Neumann–Mackey), part (2), for $L=\mathbb{R}^n$: there a representation is a continuous homomorphism $\rho$ of the Heisenberg group, scalar on its centre, with $U(a)=\rho(T_a)$ and $V(b)=\rho(M_{b/(2\pi)})$.
