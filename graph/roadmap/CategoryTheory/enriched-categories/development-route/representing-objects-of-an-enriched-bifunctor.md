# Representing objects of an enriched bifunctor form an enriched functor

Let $V$ be symmetric monoidal closed with locally small underlying category $V_0$, unit $I$ and internal hom $[U,W]$. Let $P$ and $C$ be $V$-categories and $H:P^{\mathrm{op}}\otimes C\to V$ a $V$-functor. Suppose that for every object $p$ of $P$ an object $Kp$ of $C$ and an isomorphism

$$
\varphi_{p,c}:C(Kp,c)\longrightarrow H(p,c),
$$

$V$-natural in $c\in C$, are given.

1. There is exactly one $V$-functor $K:P\to C$ with these objects for which the $\varphi_{p,c}$ are $V$-natural in $p$ as well.
2. Let $K'p$ and $\varphi'_{p,c}$ be another such choice. There is exactly one family of maps $k_p:I\to C(Kp,K'p)$ such that composition with $k_p$ is the map $\varphi_{p,c}^{-1}\circ\varphi'_{p,c}:C(K'p,c)\to C(Kp,c)$ for all $p$ and $c$. It is a $V$-natural isomorphism from $K$ to $K'$.

For a $V$-functor $H:P\otimes C^{\mathrm{op}}\to V$ and isomorphisms $C(c,Kp)\cong H(p,c)$, $V$-natural in $c$, the same holds: this is the statement for $P^{\mathrm{op}}$ and $C^{\mathrm{op}}$, and $K$ is again a $V$-functor from $P$ to $C$.

## Depends on

- [Enriched functor](enriched-functor.md)
- [Enriched naturality and ordinary naturality](naturality-comparison.md)
- [The enriched hom bifunctor](enriched-hom-bifunctor.md)

## Proof depends on

- [When two families of partial enriched functors fit together](partial-functors.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Reprints in Theory and Applications of Categories 10 (2005), Section 1.10 (not read; unverified): background, for representable $V$-functors with parameters.
- The statement in this form and its proof are derived here.
