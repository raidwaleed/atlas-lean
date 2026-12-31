# Hartogs pseudoconvexity by a continuous exhaustion

A domain $U\subseteq\mathbb C^n$, that is, a nonempty connected open set, is **Hartogs pseudoconvex** if it admits a continuous function $u:U\to\mathbb R$ with both properties below.

- It is [plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md): for every $a,b\in\mathbb C^n$, the function $\zeta\mapsto u(a+b\zeta)$ on the open set of complex $\zeta$ with $a+b\zeta\in U$ satisfies the submean inequality. That is, on every disc whose closure lies in that open set, its value at the center is at most its average over the boundary circle.
- It is an exhaustion: for every real $r$, the [closure](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) in $\mathbb C^n$ of $\{z\in U:u(z)\lt r\}$ is [compact](../../../../../Topology/topological-spaces/compact-space.md) and is contained in $U$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.4, Proposition 2.4.3(ii), p. 81, states the submean equivalence; completing its proof is posed as an exercise in Exercise 2.4.8. Definition 2.4.8, pp. 83–84, supplies the line test. For the continuous real-valued exhaustion and relatively compact strict sublevels, see §2.5, Definition 2.5.3, p. 92, and p. 90.

## Related topics

- [Pseudoconvex domains](../is-pseudoconvex-domain.md): the existing page defines pseudoconvexity by compact holomorphic hulls rather than by an exhaustion.
