# Jordan–Hölder theorem

Let $G$ be a finite group with two [composition series](../../orders-and-spectra/recognition-of-alternating-groups-by-spectrum/is-composition-series.md)

$$
1 = s_0 \trianglelefteq s_1 \trianglelefteq \cdots \trianglelefteq s_m = G \quad\text{and}\quad 1 = t_0 \trianglelefteq t_1 \trianglelefteq \cdots \trianglelefteq t_n = G.
$$

Then $m = n$, and there is a permutation $\sigma$ of $\{0, \ldots, m - 1\}$ such that the [quotients](../../group-basics/quotient-group.md) $s_{i+1}/s_i$ and $t_{\sigma(i)+1}/t_{\sigma(i)}$ are [isomorphic](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) for every $i$. So the composition factors of $G$, counted with multiplicity, do not depend on the composition series.

The same conclusion holds for any group that has a finite composition series.

## Proof sketch

Call a subgroup $x$ maximal in a subgroup $z$ if $x$ is a normal subgroup of $z$ and $z/x$ is simple. Two properties hold.

- If $x\ne y$ are both maximal in $z$, then $xy=z$: the product $xy$ is a [normal subgroup](../../group-basics/normal-subgroup.md) of $z$ that contains $x$ or $y$ strictly, and a normal subgroup of $z$ that strictly contains one of the two equals $z$.
- If $x$ and $y$ are maximal in $xy$, then $x\cap y$ is maximal in $x$, since $x/(x\cap y)\cong xy/y$ by the [second isomorphism theorem](../../group-basics/homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md).

Induct on $m$. If $m=0$, then $G$ is trivial and $n=0$. Otherwise $n\ge1$; put $x=s_{m-1}$ and $y=t_{n-1}$. If $x=y$, apply the induction hypothesis to the two series of $x$. If $x\ne y$, then $xy=G$ and $x\cap y$ is maximal in $x$ and in $y$. Intersecting the terms of $s_0,\ldots,s_{m-1}$ with $y$ and leaving out repetitions gives a composition series of $x\cap y$. Indeed, for $i+1\le m-1$ the natural map from $s_{i+1}\cap y$ to $s_{i+1}/s_i$ has a normal image, since $y$ is normal in $G$, and its kernel is $s_i\cap y$. So its image is trivial or the whole simple quotient, and after the repetitions are left out the factors are simple. The induction hypothesis for $x$ compares $s_0,\ldots,s_{m-1}$ with the series of $x$ through $x\cap y$. So the series of $x\cap y$ has length $m-2$, and the series of $y$ through $x\cap y$ has length $m-1$. The induction hypothesis for $y$ compares the latter with $t_0,\ldots,t_{n-1}$. The two series of $G$ through $x\cap y$ have the same factors, since $G/x\cong y/(x\cap y)$ and $G/y\cong x/(x\cap y)$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 6.2 and its proof, pp. 88–89, and Remark 6.3(a), p. 89 (groups with a finite composition series) (not read; unverified).
- R. Gardner, *Modern Algebra*, lecture slides for Section II.8, Normal and Subnormal Series: Proofs of Theorems (February 1, 2018), <http://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf>, numbered after Section II.8 of T. W. Hungerford, *Algebra*, Theorem II.8.11 (a second proof, from Schreier's theorem and Lemma II.8.8) (not read; unverified).
