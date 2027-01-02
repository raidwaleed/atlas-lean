# Local Jacobian criterion for the aggregate weak axiom

All households share a $C^1$, unique-maximizer Marshallian demand $f(p,m)$ for
$p\in\mathbb R^n_{++}$ and $m$ in an open interval $I\subseteq(0,\infty)$.
Fix incomes $m^1,\dots,m^H\in I$ independent of prices, set
$M=\sum_{h=1}^H m^h$, and define aggregate demand
$F(p)=\sum_{h=1}^H f(p,m^h)$, so $p\cdot F(p)=M$.

1. Letting $S(p,m)$ be the Slutsky matrix of $f$ and $f_m$ its income
   derivative, for every $p\in\mathbb R^n_{++}$ and every $v\in\mathbb R^n$
   with $v\cdot F(p)=0$,

$$
v^{\top}DF(p)v
=\sum_{h=1}^H v^{\top}S(p,m^h)v
-\sum_{h=1}^H \bigl(v\cdot f_m(p,m^h)\bigr)\bigl(v\cdot f(p,m^h)\bigr).
$$

2. If $v^{\top}DF(p)v<0$ for every $p\in\mathbb R^n_{++}$ and every nonzero
   $v$ satisfying $v\cdot F(p)=0$, then $F$ satisfies the weak axiom at fixed
   total income: $p\cdot F(q)\le M$ and $F(p)\ne F(q)$ imply $q\cdot F(p)>M$.

Indeed, for $p\ne q$, the function $g(t)=(q-p)\cdot F(p+t(q-p))$ on $[0,1]$
has derivative $g'(t)=(q-p)^{\top}DF(p+t(q-p))(q-p)<0$ at every zero of $g$
in $[0,1]$, ruling out $g(0)\le 0\le g(1)$.

## Depends on

- [Revealed preference relations and GARP](../demand-systems-and-integrability/revealed-preference-relations.md)
- [Rank of a demand system](demand-system-rank.md)

## Proof depends on

- [Revealed preference relations and GARP](../demand-systems-and-integrability/revealed-preference-relations.md)

## Sources

- Derived here as the local sufficient condition supporting the planar-curve
  and increasing-spread parts of the Freixas-Mas-Colell weak axiom theorem.
