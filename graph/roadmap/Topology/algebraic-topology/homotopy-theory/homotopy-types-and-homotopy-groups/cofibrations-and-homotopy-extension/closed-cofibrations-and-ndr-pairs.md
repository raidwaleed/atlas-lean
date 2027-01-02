# Closed cofibrations and neighbourhood deformation retract pairs

Let $X$ be a topological space, let $A \subseteq X$ be a closed subspace, which may be empty, and let $I = [0, 1]$. The following three conditions are equivalent.

1. The inclusion $A \to X$ is a cofibration, that is, it has the homotopy extension property with respect to all spaces.
2. The pair $(X, A)$ is a *neighbourhood deformation retract pair*: there are continuous maps $u : X \to I$ and $h : X \times I \to X$ such that $A = u^{-1}(0)$, $h(x, 0) = x$ for all $x \in X$, $h(a, t) = a$ for all $a \in A$ and $t \in I$, and $h(x, 1) \in A$ for all $x \in X$ with $u(x) < 1$.
3. There are continuous maps $u : X \to I$ and $h : X \times I \to X$ such that $A = u^{-1}(0)$, $h(x, 0) = x$ for all $x \in X$, $h(a, t) = a$ for all $a \in A$ and $t \in I$, and $h(x, t) \in A$ for all $x \in X$ and $t \in I$ with $t > u(x)$.

## Expansion

The first condition is equivalent to the existence of a retraction $r$ of $X \times I$ onto the union of $X \times \{0\}$ and $A \times I$. If $r = (r_1, r_2)$ is one, put $h = r_1$ and let $u(x)$ be the largest value of $t - r_2(x, t)$ for $t \in I$. If $t > u(x)$, then $r_2(x, t) > 0$, so $r(x, t)$ lies in $A \times I$. This gives the third condition; $u(x) = 0$ implies $x \in A$, because $A$ is closed. The third condition implies the second with the same maps, by the choice $t = 1$. If $u$ and $h$ are as in the second condition, a retraction sends $(x, t)$ to $(h(x, 1), t - u(x))$ for $t \ge u(x)$ and to $(h(x, t / u(x)), 0)$ for $t \le u(x)$ and $u(x) > 0$. It is continuous at the points of $A \times \{0\}$, because $h$ is continuous, $I$ is compact and $h(a, s) = a$ for all $a \in A$ and $s \in I$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Strøm for the characterisation of cofibrations by a function and a homotopy, and in the article of Steenrod for the definition of a neighbourhood deformation retract pair, compare the statement with them, for spaces that are not compactly generated as well, and give the places.

## Depends on

- [Cofibrations and homotopy extension](../../cofibration.md)
- [Closed set](../../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Subspace topology](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Product topology](../../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)

## Proof depends on

- [Cylinder retraction criterion](../../../../not-yet-classified/cofibration-retraction/iff-cylinder-retraction.md)

## Sources

- A. Strøm, *Note on cofibrations*, Mathematica Scandinavica 19 (1966), 11–14 (not read; unverified).
- N. E. Steenrod, *A convenient category of topological spaces*, Michigan Mathematical Journal 14 (1967), 133–152 (not read; unverified).
