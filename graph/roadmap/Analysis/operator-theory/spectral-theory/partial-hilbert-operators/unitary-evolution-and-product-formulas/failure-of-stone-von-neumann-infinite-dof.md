# Failure of Stone–von Neumann uniqueness for infinitely many degrees of freedom

Bratteli and Robinson (§5.2 (not read; unverified)) and Penrose (§26.3 (not read; unverified)) state that for countably infinitely many degrees of freedom, the Weyl CCR have uncountably many pairwise unitarily inequivalent irreducible regular representations on separable Hilbert spaces.

Let $\mathbb{R}^{(\mathbb{N})}$ be the real vector space of real sequences $a=(a_k)_{k\ge1}$ with only finitely many nonzero terms, and put $a\cdot b=\sum_ka_kb_k$, a finite sum. A regular representation of the Weyl relations over $\mathbb{R}^{(\mathbb{N})}$ on a complex Hilbert space $H$ is a pair of maps $U,V$ from $\mathbb{R}^{(\mathbb{N})}$ to the unitary operators on $H$ such that $U(0)=V(0)=I$, $U(a+a')=U(a)U(a')$, $V(b+b')=V(b)V(b')$,

$$
U(a)V(b)=e^{-ia\cdot b}\,V(b)U(a)\qquad(a,a',b,b'\in\mathbb{R}^{(\mathbb{N})}),
$$

and $t\mapsto U(ta)x$ and $t\mapsto V(tb)x$ are norm-continuous on $\mathbb{R}$ for all $a$, $b$ and $x\in H$. It is irreducible when $\{0\}$ and $H$ are the only closed subspaces invariant under every $U(a)$ and $V(b)$. Two representations $(U,V)$ on $H$ and $(U',V')$ on $H'$ are unitarily equivalent when some unitary $W:H\to H'$ satisfies $WU(a)=U'(a)W$ and $WV(b)=V'(b)W$ for all $a,b$.

The theorem states that there is a family $(U^{(s)},V^{(s)})_{s>0}$ of irreducible regular representations of the Weyl relations over $\mathbb{R}^{(\mathbb{N})}$, each on a separable complex Hilbert space, such that $(U^{(s)},V^{(s)})$ and $(U^{(s')},V^{(s')})$ are not unitarily equivalent whenever $s\ne s'$. One such family uses the Gaussian unit vectors $\Omega_s(x)=(s/\pi)^{1/4}e^{-sx^2/2}$ in $L^2(\mathbb{R})$. The representation $(U^{(s)},V^{(s)})$ acts on von Neumann's incomplete infinite tensor product $\bigotimes_{k\ge1}(L^2(\mathbb{R}),\Omega_s)$ by the Schrödinger representation of one degree of freedom in each factor,

$$
U^{(s)}(a)=\bigotimes_{k\ge1}U_S(a_k),\qquad V^{(s)}(b)=\bigotimes_{k\ge1}V_S(b_k),
$$

where $(U_S(\alpha)\psi)(x)=\psi(x-\alpha)$ and $(V_S(\beta)\psi)(x)=e^{i\beta x}\psi(x)$ on $L^2(\mathbb{R})$, and all but finitely many factors are the identity. Inequivalence for $s\ne s'$ reflects $\prod_{k\ge1}|\langle\Omega_s,\Omega_{s'}\rangle|=0$, equivalently $\sum_{k\ge1}\bigl(1-|\langle\Omega_s,\Omega_{s'}\rangle|\bigr)=\infty$, since $|\langle\Omega_s,\Omega_{s'}\rangle|=\bigl(2\sqrt{ss'}/(s+s')\bigr)^{1/2}<1$ is the same in every factor.

## Depends on

- [Stone–von Neumann uniqueness theorem](stone-von-neumann-uniqueness-weyl-ccr.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Incomplete infinite tensor product of Hilbert spaces along unit vectors](../../../../hilbert-spaces/separable-hilbert-spaces/product-and-sum-models-for-hilbert-tensors/incomplete-infinite-tensor-product-along-unit-vectors.md)

## Proof depends on

- [Irreducibility of the Schrödinger representation](representations-of-the-weyl-relations/irreducibility-of-the-schrodinger-representation.md)
- [Stone–von Neumann uniqueness theorem](stone-von-neumann-uniqueness-weyl-ccr.md)
- [Irreducibility of finitely supported product actions on an incomplete tensor product](../../../bounded-operators/adjoints-projections-and-block-operators/operators-on-hilbert-tensor-products/irreducible-product-action-on-an-incomplete-tensor-product.md)
- [Equivalence criterion for product actions along two sequences of unit vectors](../../../bounded-operators/adjoints-projections-and-block-operators/operators-on-hilbert-tensor-products/equivalence-of-product-actions-along-two-unit-vector-sequences.md)

## Expansion

The incomplete infinite tensor product, the irreducibility of finitely supported product actions on it and the equivalence criterion for two reference sequences are linked. What remains: the one-degree-of-freedom case of the irreducibility of the Schrödinger representation, from its linked page, applied to the set of all $U_S(\alpha)$ and $V_S(\beta)$ in each factor; the strong continuity of $t\mapsto U^{(s)}(ta)$ and $t\mapsto V^{(s)}(tb)$, which act on finitely many factors; the Gaussian integral giving $|\langle\Omega_s,\Omega_{s'}\rangle|$; and a check of the statement against a published source with an exact locator.

## Sources

- Ola Bratteli and Derek W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2: Equilibrium States. Models in Quantum Statistical Mechanics*, 2nd ed., Texts and Monographs in Physics, Springer, 1997, §5.2 (not read; unverified).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §26.3 (not read; unverified).
