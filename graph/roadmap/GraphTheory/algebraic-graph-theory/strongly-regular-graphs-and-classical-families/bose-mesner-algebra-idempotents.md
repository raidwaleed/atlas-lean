# The Bose–Mesner algebra of a symmetric association scheme and its primitive idempotents

Let $X$ be a finite nonempty set with $n$ elements, and let $d \ge 0$ be an integer. A *symmetric association scheme* with $d$ classes on $X$ is a partition of $X \times X$ into $d + 1$ nonempty symmetric relations $R_0, \dots, R_d$, where $R_0 = \{(x, x) : x \in X\}$, for which there are numbers $p_{ij}^l$, the *intersection numbers*, such that for all $i, j, l$ and all $(x, y) \in R_l$ exactly $p_{ij}^l$ elements $z \in X$ satisfy $(x, z) \in R_i$ and $(z, y) \in R_j$.

Let $A_i$ be the matrix with rows and columns indexed by $X$ whose entry at $(x, y)$ is $1$ if $(x, y) \in R_i$ and $0$ otherwise, and let $\mathcal{A}$ be the real vector space spanned by $A_0, \dots, A_d$. Let $I$ be the identity matrix and $J$ the matrix with all entries $1$.

Then $\mathcal{A}$ is closed under matrix multiplication. It is a commutative algebra of dimension $d + 1$ that consists of symmetric matrices and contains $I$ and $J$, the *Bose–Mesner algebra* of the scheme. It has a basis $E_0, \dots, E_d$ with $E_0 = \frac{1}{n} J$ and

$$E_i E_j = \begin{cases} E_i & \text{if } i = j, \\ 0 & \text{if } i \ne j, \end{cases} \qquad \sum_{i=0}^{d} E_i = I.$$

The matrices $E_0, \dots, E_d$ are exactly the primitive idempotents of $\mathcal{A}$, that is, the nonzero idempotents of $\mathcal{A}$ that are not the sum of two nonzero idempotents of $\mathcal{A}$ with product $0$. So this basis is unique up to the order of $E_1, \dots, E_d$.

## Expansion

The definition says that $A_i A_j = \sum_l p_{ij}^l A_l$, so $\mathcal{A}$ is closed under multiplication. The product $A_i A_j$ is again symmetric, hence $A_i A_j = (A_i A_j)^{\mathsf T} = A_j A_i$. Commuting real symmetric matrices have a common orthogonal eigenbasis, so $\mathbb{R}^X$ is the orthogonal sum of the joint eigenspaces of $A_0, \dots, A_d$. The orthogonal projections onto these joint eigenspaces are polynomials in the matrices $A_i$, so they lie in $\mathcal{A}$. They are linearly independent, and each $A_i$ is a combination of them, so they are a basis. The idempotents of $\mathcal{A}$ are the sums of some of these projections, which identifies the primitive ones; $\frac{1}{n} J$ is one of them, because it is an idempotent of rank one. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the thesis of Delsarte for the Bose–Mesner algebra of an association scheme and its minimal idempotents, compare the statement for symmetric schemes with it and give the place.

## Depends on

- [Relation matrix of a color class](../../../LinearAlgebra/special-matrices/coherent-algebra/relation-matrix.md)

## Proof depends on

None.

## Related topics

- [Adjacency algebra of a coherent configuration](../../../LinearAlgebra/special-matrices/coherent-algebra/is-coherent-configuration-iff-span.md)

## Sources

- R. C. Bose and D. M. Mesner, "On linear associative algebras corresponding to association schemes of partially balanced designs", *Annals of Mathematical Statistics* 30 (1959), 21–38 (not read; unverified).
- P. Delsarte, "An algebraic approach to the association schemes of coding theory", *Philips Research Reports Supplements* 10 (1973) (not read; unverified).
