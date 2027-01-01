# Farber's topological complexity of a configuration space

Let $X$ be a topological space and let $\pi : PX \to X \times X$, $\pi(\gamma) = (\gamma(0), \gamma(1))$, be the endpoint evaluation map on the path space $PX = C([0, 1], X)$ with the compact-open topology.

The **topological complexity** $\mathrm{TC}(X) \in \mathbb{N}_{\ge 1} \cup \{\infty\}$ (in Farber's unreduced convention) is the minimal positive integer $k$ for which there exist an open cover $U_1, \dots, U_k$ of $X \times X$ and continuous local sections $s_i : U_i \to PX$ satisfying $\pi(s_i(a, b)) = (a, b)$ for all $(a, b) \in U_i$ and each $i = 1, \dots, k$ (with $\mathrm{TC}(X) = \infty$ if no finite such cover exists).

## Remarks

The map $\pi$ is a fibration, the endpoint evaluation fibration of $X$: it has the homotopy lifting property for every topological space, since the pair $\{0,1\}\subset[0,1]$ has the homotopy extension property.

Some authors use the **reduced topological complexity** $\mathrm{TC}(X) - 1$. Under the unreduced convention used here, a nonempty path-connected space $X$ satisfies $\mathrm{TC}(X) = 1$ if and only if it admits a single global continuous motion planner, equivalently, if and only if $X$ is contractible. See [Continuous motion planners and contractibility](continuous-motion-planners-and-contractibility.md) for these planners. This is not part of the formal statement.

## Sources

- M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry 29(2) (2003), 211–221, [doi:10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9), definition of topological complexity $\mathrm{TC}(X)$.
- M. Farber, *Invitation to Topological Robotics*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/054](https://doi.org/10.4171/054), topological complexity of motion planning.
