# Albert's theorem on loops isotopic to a group

A *loop* is a set $L$ with a binary operation $(x, y) \mapsto xy$ and an element $e \in L$ such that $ex = xe = x$ for every $x \in L$, and such that for all $a, b \in L$ each of the equations $ax = b$ and $ya = b$ has exactly one solution in $L$.

Let $L$ be a loop with identity $e$ and $G$ a group, and suppose that $L$ is isotopic to $G$: there are bijections $\alpha, \beta, \gamma \colon L \to G$ with $\gamma(xy) = \alpha(x) \beta(y)$ for all $x, y \in L$. Then the map

$$\varphi \colon L \to G, \qquad \varphi(x) = \gamma(e)^{-1} \gamma(x),$$

is a bijection with $\varphi(xy) = \varphi(x) \varphi(y)$ for all $x, y \in L$. So $L$ is isomorphic to $G$, and the operation of $L$ is associative.

## Expansion

Put $u = \alpha(e)$ and $v = \beta(e)$. The products $xe = x$ and $ey = y$ give $\gamma(x) = \alpha(x) v$ and $\gamma(y) = u \beta(y)$. So $\gamma(xy) = \gamma(x) v^{-1} u^{-1} \gamma(y) = \gamma(x) \gamma(e)^{-1} \gamma(y)$, because $\gamma(e) = uv$. Multiplication by $\gamma(e)^{-1}$ from the left gives the formula for $\varphi$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Albert's article for the theorem on loops that are isotopic to a group, compare the statement with it and give the place.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Equational quasigroups](../../../../GroupTheory/varieties-and-equations/varieties-of-groups/varieties-of-quasigroups-isotopic-to-groups/quasigroup-ops.md)
- [Quasigroups isotopic to a group](../../../../GroupTheory/varieties-and-equations/varieties-of-groups/varieties-of-quasigroups-isotopic-to-groups/is-isotopic-to-group.md)

## Proof depends on

None.

## Sources

- A. A. Albert, *Quasigroups. I*, *Transactions of the American Mathematical Society* 54 (1943), 507–519 (not read; unverified).
- R. H. Bruck, *A Survey of Binary Systems*, Ergebnisse der Mathematik und ihrer Grenzgebiete 20, Springer, 1958 (not read; unverified).
