# Separating degree bound of a finite group

Let $F$ be an algebraically closed field, $G$ a finite group and $V$ a finite-dimensional $F$-representation of $G$. The group acts on the polynomial functions on $V$ by $(g\cdot f)(v)=f(g^{-1}v)$, and $F[V]^G$ is the ring of the fixed functions. A subset of $F[V]^G$ is *separating* if for any two points of $V$ in different $G$-orbits some member of the subset takes different values at them.

The *separating degree bound* $\beta_{\mathrm{sep}}(G,V)$ is the least positive integer $d$ such that the homogeneous invariants of degree at most $d$ form a separating set. The separating degree bound of $G$ over $F$ is

$$
\beta_{\mathrm{sep}}(G)=\sup_V\beta_{\mathrm{sep}}(G,V),
$$

the supremum, in $\mathbb N\cup\{\infty\}$, over all finite-dimensional $F$-representations $V$ of $G$. The integer $\beta_{\mathrm{sep}}(G,V)$ exists for every $V$, also when the characteristic of $F$ divides $|G|$: invariants separate any two different orbits, and for the [least generating degree bound](../../hilbert-ideal-and-top-degree-of-coinvariants/noether-numbers.md) $\beta_F(G,V)$ the homogeneous invariants of degree at most $\beta_F(G,V)$ generate $F[V]^G$ as an algebra. So

$$
\beta_{\mathrm{sep}}(G,V)\le\max\{1,\beta_F(G,V)\}.
$$

The maximum is needed because $\beta_F(G,V)$ may be $0$, for example for $V=0$, while $\beta_{\mathrm{sep}}(G,V)$ is positive by definition.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [The fixed subring of a group action](../../invariants-of-finite-groups/fixed-subring.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)

## Proof depends on

- [Finiteness over a subring containing the invariants](../../module-finite-and-finite-type-of-finite.md), for the finite generation of $F[V]^G$ and hence the finiteness of $\beta_F(G,V)$
- [Noether numbers for a representation and its group over a fixed field](../../hilbert-ideal-and-top-degree-of-coinvariants/noether-numbers.md), for $\beta_F(G,V)$

## Expansion

First compare the definition with the cited section, in particular the convention that the least degree is a positive integer.

## Sources

- Mátyás Domokos, [*Degree bound for separating invariants of abelian groups*](https://doi.org/10.1090/proc/13534), *Proceedings of the American Mathematical Society* **145** (2017), no. 9, 3695–3708. Locators refer to [arXiv:1602.06597v1](https://arxiv.org/pdf/1602.06597v1): §1, pp. 1–3.
