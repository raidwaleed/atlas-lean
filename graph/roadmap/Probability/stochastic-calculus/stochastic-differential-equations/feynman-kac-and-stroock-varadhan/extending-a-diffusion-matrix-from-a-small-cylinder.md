# Extending a diffusion matrix from a small cylinder

Let $a$ be a bounded continuous symmetric positive semidefinite matrix
field on $[0,\infty)\times\mathbb R^d$, $d\ge1$. Fix $T,R,\varepsilon>0$.
There is a single $h>0$ such that for each $z=(u,y)$ with $0\le u\le T$
and $|y|\le R$ there is a bounded continuous field $a_z$ on the whole
half-space taking values in the range of $a$, with

$$
a_z(t,x)=a(t,x)\quad\text{if }\max(|t-u|,|x-y|)\le h,
\qquad \sup_{t,x}\|a_z(t,x)-a(u,y)\|_{\rm op}\le\varepsilon.
$$

Here the vector norm is Euclidean.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)

## Expansion

Enlarge both compact bounds by one. Retract the half-space along
segments towards $z$ onto the closed cylinder of radius $h\le1$,
then evaluate $a$ there. This keeps the original ellipticity bounds.

## Sources

The argument is derived here.
