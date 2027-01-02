# The freeze-tag problem

Let $R = \{v_0, v_1, \dots, v_{n-1}\}$ be $n$ robots at points of a metric space with distance $d$, several robots possibly at one point. At the start only the robot at $v_0$, the *source*, is awake, and every other robot is asleep. An awake robot moves at unit speed, so travelling from $u$ to $v$ takes time $d(u, v)$, and it awakens a sleeping robot by reaching that robot's position; from then on the awakened robot can awaken others too.

A *wake-up tree* is a directed spanning tree of $R$ rooted at $v_0$. The root has at most one child; all other vertices have at most two. At a wake-up each of the two available robots, the newly awakened one and the one that reached it, can perform one next wake-up; the robots they wake next are the children of the newly awakened one. The **freeze-tag problem** minimizes the *makespan*: the maximum, over root-to-leaf paths, of the sum of the distances $d$ along the path. This is the depth of the tree, and the time at which the last robot wakes up. In graph terms, the problem asks for such a tree of least depth in the complete graph on $R$ in which the edge between $u$ and $v$ has weight $d(u, v)$.

## Depends on

- [Metric cost function](../../../approximation-algorithms/double-tree-approximation-for-metric-tsp/is-metric-cost.md)

## Sources

- E. M. Arkin, M. A. Bender, S. P. Fekete, J. S. B. Mitchell and M. Skutella, "The freeze-tag problem: how to wake up a swarm of robots", *Algorithmica* 46 (2006), 193–221, doi:[10.1007/s00453-006-1206-1](https://doi.org/10.1007/s00453-006-1206-1); author copy arXiv:cs/0402045v2, Section 1.2 (the source robot; wake-up trees; their depth, or makespan, as the quantity to minimize; the form with a complete weighted graph).
- [The Open Problems Project, problem 35](https://topp.openproblem.net/p35), source file `Problems/P.000035` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (one awake robot at the start; a robot can wake another only at the same place; the $n$ starting positions are points in a metric space).
