# Direct sums of copies of a representation of the Weyl relations

Let $(U,V)$ be a representation of the Weyl relations for $n\ge1$ degrees of freedom on a complex Hilbert space $H$, and let $J$ be a set, which may be empty or uncountable. Let $\bigoplus_{j\in J}H$ be the Hilbert direct sum of copies of $H$ indexed by $J$: the families $x=(x_j)_{j\in J}$ in $H$ with $\sum_{j\in J}\|x_j\|^2<\infty$, with the inner product $\langle x,y\rangle=\sum_{j\in J}\langle x_j,y_j\rangle$. For $a,b\in\mathbb{R}^n$ let $\bigoplus_{j\in J}U(a)$ and $\bigoplus_{j\in J}V(b)$ be the operators on this space that act on each coordinate as $U(a)$ and $V(b)$:

$$
\Bigl(\bigoplus_{j\in J}U(a)\Bigr)x=(U(a)x_j)_{j\in J},\qquad\Bigl(\bigoplus_{j\in J}V(b)\Bigr)x=(V(b)x_j)_{j\in J}.
$$

The families on the right lie in $\bigoplus_{j\in J}H$ because $U(a)$ and $V(b)$ preserve norms. The *direct sum of copies of $(U,V)$ indexed by $J$* is the pair of the maps $a\mapsto\bigoplus_{j\in J}U(a)$ and $b\mapsto\bigoplus_{j\in J}V(b)$. For $J=\emptyset$ the space is $\{0\}$.

## Depends on

- [Representation of the Weyl relations](representation-of-the-weyl-relations.md)
- [Hilbert direct sum of a family of inner product spaces](../../../../../hilbert-spaces/hilbert-direct-sum-of-a-family.md)

## Related topics

- [Hilbert direct sum of representations](../../../../../operator-algebras/representations-and-states/hilbert-direct-sum/hilbert-direct-sum-2.md) — the direct sum of a family of representations of a C\*-algebra.
- [Domain of a countable orthogonal sum of operators](../../graph-closure-under-orthogonal-decomposition/domain-of-a-countable-orthogonal-sum-of-operators.md) — sequences of possibly unbounded operators.

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.1, Theorem (Stone–von Neumann–Mackey), part (2), for copies of the canonical representation of the Heisenberg group, which gives the Schrödinger representation when $L=\mathbb{R}^n$.
- Jan Dereziński, "Introduction to Representations of the Canonical Commutation and Anticommutation Relations", in *Large Coulomb Systems*, Lecture Notes in Physics 695, Springer, 2006, 63–143, cited from Preprint ESI 1741 (2005), §3.2, Theorem 4, for copies of the Schrödinger representation, written as a tensor product with a second Hilbert space on which the operators act trivially.
