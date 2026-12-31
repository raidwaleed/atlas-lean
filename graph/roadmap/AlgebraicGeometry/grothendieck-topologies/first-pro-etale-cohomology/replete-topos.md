# Replete topos

A Grothendieck topos $\mathcal{X}$ is **replete** if, for every inverse system

$$\cdots \to F_{n+1} \to F_n \to \cdots \to F_1$$

of objects of $\mathcal{X}$ in which every transition map $F_{n+1} \to F_n$ is an epimorphism, the
projection $\varprojlim_m F_m \to F_n$ is an epimorphism for every $n \ge 1$.

For the topos of sheaves of sets on a site, a map is an epimorphism exactly when it is locally
surjective, so the condition says that a section of $F_n$ lifts, after passing to a covering, to a
compatible family of sections of all the $F_m$.

## Expansion

Write $d_m:F_{m+1}\to F_m$ for the transitions. Fix $n$, an object $U$ of the site and a section $s\in F_n(U)$. The sieve to test for the projection to $F_n$ consists of the arrows $u:V\to U$ for which there are sections $x_m\in F_m(V)$ satisfying

$$x_n=s|_u,\qquad (d_m)_V(x_{m+1})=x_m\quad(m\ge1).$$

The terms below $n$ are forced by $x_n$. All the terms above $n$ must exist together over the same $V$. A separate cover for each finite stretch of the sequence does not by itself supply such a covering sieve.

The comparison of the definition with the cited source remains pending.

## Depends on

- [Is Locally Surjective to Concrete Sheafify large](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/local-injectivity-and-surjectivity-of-presheaf-m/is-locally-surjective-to-concrete-sheafi.md),
  for local surjectivity of a map of presheaves
- [Grothendieck topos](../../../CategoryTheory/topos-theory/grothendieck-topos.md)
- [Limit of a diagram: a cone with the universal property](../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)
- [Balanced categories: definition](../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/balanced-categories/statement.md): only the convention for epimorphisms, cancellation on the right in function notation. No balancedness assumption is needed.

## Proof depends on

- [Testing sheaf epimorphisms by closed sieves](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/testing-sheaf-epimorphisms-by-closed-sieves.md): items 1 and 3 apply both to the transition maps and to each projection.
- [Sections of the limit of an inverse sequence of sheaves](../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/sections-of-an-inverse-sequence-of-sheaves.md): the lift on each member of the covering is one compatible tuple.

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201,
  arXiv:1309.1198v2, <https://arxiv.org/abs/1309.1198v2>, Definition 3.1.1, p. 16 of the arXiv
  version (not read; unverified).
