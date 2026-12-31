# The affine right action and height character of a Baumslag–Solitar group

Let $m,n$ be positive integers, put $r=n/m$ in $\mathbb R$, and use the presentation

$$
G=BS(m,n)=\langle a,t\mid t a^m t^{-1}=a^n\rangle.
$$

Write $b=t^{-1}$, so that $a^m b=b a^n$. There is a unique pair consisting of a homomorphism $h:G\to(\mathbb Z,+)$ and a right action of $G$ on the real line by bijections $T_g:\mathbb R\to\mathbb R$ with

$$
h(a)=0,\quad h(b)=1,\qquad T_a(x)=x+1,\quad T_b(x)=r x.
$$

Here $T_1$ is the identity and $T_{gu}=T_u\circ T_g$ for $g,u\in G$. In terms of the displayed presentation, $h(t)=-1$ and $T_t(x)=x/r$.

For every $g\in G$, the height $h(g)$ is the exponent sum of $b$ in any word for $g$ in $a,b$ and their inverses. The action is affine with

$$
T_g(x)=r^{h(g)}x+T_g(0)\qquad(x\in\mathbb R).
$$

This includes $m=n$, when all slopes are one but $h(b)=1$. No faithfulness of the action is asserted.

## Depends on

- [Baumslag–Solitar groups](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/baumslag-solitar-group.md)
- [Baumslag–Solitar generators](../../../../GroupTheory/presentations-and-decision-problems/baumslag-solitar-presentation-api/of.md): the two generators in order are $a,t$.
- [Group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md): the height satisfies $h(gu)=h(g)+h(u)$.
- [Group actions](../../../../GroupTheory/permutation-groups/group-actions/group-action.md): in the left-action convention the map for $g$ is $T_{g^{-1}}$.
- [Symmetric group of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md): permutations of $\mathbb R$ with ordinary function composition.

## Proof depends on

- [Homomorphisms from a Baumslag–Solitar group](../../../../GroupTheory/presentations-and-decision-problems/baumslag-solitar-presentation-api/exists-unique-hom.md): existence and uniqueness for prescribed generator images satisfying the relation.
- [Actions and homomorphisms to the symmetric group](../../../../GroupTheory/permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md): the permutation representation for the left-action convention.
- [Groups given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md): each element has a representative word in the generators and their inverses.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022, version of 29 July 2022, Example 1.2.22, p. 27 (not read; unverified), for the presentation, whose conjugating generator is denoted here by $t$.
- The statement in this form, including the right-action convention and the slope formula, is derived here.
