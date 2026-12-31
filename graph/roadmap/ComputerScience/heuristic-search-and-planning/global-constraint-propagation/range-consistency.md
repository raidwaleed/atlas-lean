# Range consistency of a constraint

Let $V$ be a linearly ordered set in which every interval $[a,b]=\{v\in V:a\le v\le b\}$ is finite, for example $\mathbb Z$. Let $(x_i)_{i\in I}$ be a family of variables with values in $V$, let $C\subseteq V^I$ be a constraint on them, given as the set of its allowed tuples, and let $D$ give each variable $x_i$ a nonempty finite set $D(x_i)\subseteq V$.

The constraint $C$ is **range consistent** (RC) on $D$ when, for every $i\in I$, every value $v\in D(x_i)$ has an [interval support](interval-support.md) in $C$ on $D$, that is, some $t\in C$ has $t_i=v$ and $\min D(x_j)\le t_j\le\max D(x_j)$ for every $j\in I$.

See [Bounds consistency of a constraint](bounds-and-range-consistency.md) for the notion that tests only the least and the greatest value of each domain, and [Range consistency and generalized arc consistency on interval domains](range-consistency-on-interval-domains.md) for domains that are intervals.

## Remarks

The constraint $C$ is [generalized arc consistent](generalized-arc-consistency.md) on $D$, also called domain consistent (DC), when for every $i\in I$ and every $v\in D(x_i)$ some $t\in C$ has $t_i=v$ and $t_j\in D(x_j)$ for every $j\in I$. If $C$ is domain consistent on $D$, then it is range consistent on $D$. If $C$ is range consistent on $D$, then it is bounds consistent on $D$, since $\min D(x_i)$ and $\max D(x_i)$ belong to $D(x_i)$. This is not part of the definition.

Suppose that $C$ is bounds consistent on some family of nonempty sets $D'(x_i)\subseteq D(x_i)$. Then there is a largest such family, and enforcing bounds consistency means passing to it. This only moves the bounds: the largest family has the form $D(x_i)\cap[a_i,b_i]$ with $a_i,b_i\in D(x_i)$. Enforcing range consistency in the same sense may also delete values between the bounds. For example, let $V=\mathbb Z$ with its usual order, and take one variable with $D(x_1)=\{1,2,3\}$ and the constraint $x_1\ne2$. This constraint is bounds consistent on $D$, and enforcing range consistency deletes the value $2$. Both notions depend on the order of $V$, and generalized arc consistency does not.

## Sources

- A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, "A fast and simple algorithm for bounds consistency of the alldifferent constraint", *Proceedings of the Eighteenth International Joint Conference on Artificial Intelligence (IJCAI 2003)*, 245–250, [https://www.ijcai.org/Proceedings/03/Papers/036.pdf](https://www.ijcai.org/Proceedings/03/Papers/036.pdf). Definitions 1 and 2, §2, pp. 245–246.
- C.-G. Quimper, A. López-Ortiz, P. van Beek and A. Golynski, "Improved algorithms for the global cardinality constraint", *Principles and Practice of Constraint Programming – CP 2004*, Lecture Notes in Computer Science 3258 (2004), 542–556, doi:10.1007/978-3-540-30201-8_40. Definitions 1 and 2, §2.
- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, "Decompositions of all different, global cardinality and related constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 419–423, [https://www.ijcai.org/proceedings/2009/77](https://www.ijcai.org/proceedings/2009/77). §2 (DC, BC, RC), arXiv:0905.3755v1, [https://arxiv.org/abs/0905.3755v1](https://arxiv.org/abs/0905.3755v1).
