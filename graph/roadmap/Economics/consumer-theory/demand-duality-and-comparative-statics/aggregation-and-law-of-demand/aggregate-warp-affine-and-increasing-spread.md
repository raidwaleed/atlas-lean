# Aggregate weak axiom for affine Engel curves and increasing spread

Let $f(p,m)$ be a $C^1$, unique-maximizer Marshallian demand for
$p\in\mathbb R^n_{++}$ and $m$ in an open interval $I\subseteq(0,\infty)$,
with fixed incomes $m^1,\dots,m^H\in I$, total income $M=\sum_h m^h$, and
aggregate demand $F(p)=\sum_h f(p,m^h)$.

1. (Affine case.) If Engel curves are affine, $f(p,m)=a(p)+b(p)\,m$ on $I$,
   then for every income distribution aggregate demand satisfies the weak
   axiom. Indeed, $F(p)=H\,f(p,M/H)$, so if $u$ generates $f$, then
   $X\mapsto u(X/H)$ makes $F(p)$ the unique optimum at total income $M$.
2. (Increasing spread; derived here.) Assume $v^{\top}S(p,m^h)v<0$ for all
   $p$, all $h$, and all $v$ not proportional to $p$. If for every $p$ and
   every $v$ with $v\cdot F(p)=0$ the spread
   $\sum_{h=1}^H\bigl(v\cdot f(p,m^h+t)\bigr)^2$ has a nonnegative derivative
   in $t$ at $t=0$, then $F$ satisfies the weak axiom. Indeed, that derivative
   equals $2\sum_h (v\cdot f_m(p,m^h))(v\cdot f(p,m^h))$, so the
   [local Jacobian criterion](aggregate-demand-local-weak-axiom-criterion.md)
   applies.

## Depends on

- [Local Jacobian criterion for the aggregate weak axiom](aggregate-demand-local-weak-axiom-criterion.md)
- [Revealed preference relations and GARP](../demand-systems-and-integrability/revealed-preference-relations.md)

## Proof depends on

- [Local Jacobian criterion for the aggregate weak axiom](aggregate-demand-local-weak-axiom-criterion.md)

## Sources

- [Freixas and Mas-Colell (1987), Engel curves leading to the weak axiom in the aggregate, Econometrica 55](https://doi.org/10.2307/1913598):
  background context on aggregate weak axiom conditions.
- Part 2 is derived here; compare the average income effect matrix in
  [Hildenbrand's increasing dispersion theorem](hildenbrand-increasing-dispersion.md).
