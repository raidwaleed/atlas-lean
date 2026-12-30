# When separation requires lower degree than generation

Let $F$ be an algebraically closed field and $G$ a noncyclic finite abelian group. Assume that $F$ has characteristic zero or has prime characteristic not dividing $|G|$. Write the invariant factors in descending order:

$$
G\cong C_{n_1}\times\cdots\times C_{n_r},\qquad n_r\mid n_{r-1}\mid\cdots\mid n_1,\qquad n_r>1,
$$

where $C_m$ denotes a cyclic group of order $m$. Let $s$ be the integer determined by $r=2s$ or $r=2s-1$.

For a finite-dimensional $F$-representation $V$ of $G$, write $F[V]^G$ for the invariant polynomials on $V$. A set in this ring *separates* if, for each pair of points in distinct $G$-orbits, some member takes different values at those points. Define two least positive integers:

- $\beta_{\mathrm{sep}}(G,V)$ is the least degree bound for a separating set of homogeneous invariants.
- $\beta(G,V)$ is the least degree bound for homogeneous invariants that generate $F[V]^G$ as an $F$-algebra.

In each case the bound is on the total degree of every member of the set. With $F$ fixed, take the supremum in each definition over all such representations:

$$
\beta_{\mathrm{sep}}(G)=\sup_V\beta_{\mathrm{sep}}(G,V),\qquad
\beta(G)=\sup_V\beta(G,V).
$$

Then

$$n_{s+1}\ne 2\quad\Longrightarrow\quad\beta_{\mathrm{sep}}(G)<\beta(G).$$

The strict inequality compares the two group bounds, not the two degrees for each individual representation.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) and [Representations of groups and monoids](../../../../RepresentationTheory/representations-of-groups/README.md), here with a finite group acting linearly over the fixed field $F$.
- [Invariant factor decomposition of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md), with the cyclic orders written in reverse divisibility order here.
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md), for the hypothesis on $F$.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), for the hypothesis that the characteristic of $F$ is zero or prime to $|G|$.
- [The fixed subring of a group action](../../invariants-of-finite-groups/fixed-subring.md): $F[V]^G$ is the fixed subring of the action of $G$ on the polynomial functions on $V$ given by $(g\cdot f)(v)=f(g^{-1}v)$.
- [Separating degree bound of a finite group](separating-degree-bound-of-a-finite-group.md), for $\beta_{\mathrm{sep}}(G)$.
- [Noether numbers for a representation and its group over a fixed field](../../hilbert-ideal-and-top-degree-of-coinvariants/noether-numbers.md), for $\beta(G)$.
- Domokos, §1, pp. 1–3: the invariant ring consists of polynomial functions constant on orbits; for a finite group, separation by invariants is separation of distinct orbits. The degree bounds use the grading by total degree.

## Proof depends on

- [Upper bound for the separating degree of an abelian group](upper-bound-for-the-separating-degree.md), for $\beta_{\mathrm{sep}}(G)\le\sum_{j=1}^r(n_j-1)$; Domokos, Theorem 3.10 (p. 12).
- [Lower bound for the Noether number of an abelian group](lower-bound-for-the-noether-number-of-an-abelian-group.md), for $1+\sum_{j=1}^r(n_j-1)\le\beta(G)$. Domokos recalls this lower bound for $D(G)$ in (3), p. 6, and $D(G)=\beta(G)$ in (2), p. 3, where $D(G)$ is the ordinary Davenport constant, that is, the [weighted Davenport constant](../../../../Combinatorics/additive-combinatorics/zero-sum-subset-sums/weighted-davenport-constant/part-01/weighted-davenport.md) with weight set $\{1\}$.

## Related results

- [When the Noether number reaches half the group order](https://github.com/facebookresearch/atlas-lean/blob/9e51770be99fe71666a989f9499b71cc64e25e48/graph/roadmap/RingTheory/invariant-theory/finiteness-of-rings-of-invariants/groups-with-large-noether-number/half-the-group-order.md) compares the generating degree with the order of the group.
- [Separating degrees for cyclic groups of prime order over the rationals](https://github.com/facebookresearch/atlas-lean/blob/c8899adbe3dfa79405afde916deb929e39182f52/graph/roadmap/RingTheory/invariant-theory/separating-rational-cyclic-orbits-by-polynomial/prime-order-cyclic-groups.md) concerns a cyclic group over the rationals rather than a noncyclic group over an algebraically closed field.

## Sources

- Mátyás Domokos, [*Degree bound for separating invariants of abelian groups*](https://doi.org/10.1090/proc/13534), *Proceedings of the American Mathematical Society* **145** (2017), no. 9, 3695–3708. Locators refer to [arXiv:1602.06597v1](https://arxiv.org/pdf/1602.06597v1): §1, pp. 1–3 (definitions, field assumptions and (2)); §3, p. 6 (invariant factors and (3)); Theorem 3.10 and Corollary 3.11, p. 12.
