# Bounds consistency of a constraint

Let $V$ be a linearly ordered set in which every interval $[a,b]=\{v\in V:a\le v\le b\}$ is finite, for example $\mathbb Z$. Let $(x_i)_{i\in I}$ be a family of variables with values in $V$, let $C\subseteq V^I$ be a constraint on them, given as the set of its allowed tuples, and let $D$ give each variable $x_i$ a nonempty finite set $D(x_i)\subseteq V$.

The constraint $C$ is **bounds consistent** (BC) on $D$ when, for every $i\in I$, both values $\min D(x_i)$ and $\max D(x_i)$ of $x_i$ have an [interval support](interval-support.md) in $C$ on $D$. That is, for each $v\in\{\min D(x_i),\max D(x_i)\}$ some $t\in C$ has $t_i=v$ and $\min D(x_j)\le t_j\le\max D(x_j)$ for every $j\in I$.

See [Range consistency of a constraint](range-consistency.md) for the notion that tests every value of each domain.

## Remarks

The source's claims beyond the statement above. Example 1 of López-Ortiz, Quimper, Tromp and van Beek (after Puget) has integer variables $x_1\in[3,4]$, $x_2\in[2,4]$, $x_3\in[3,4]$, $x_4\in[2,5]$, $x_5\in[3,6]$, $x_6\in[1,6]$ and the constraint that $x_1,\dots,x_6$ are pairwise different. Enforcing bounds consistency reduces these domains to $[3,4],\{2\},[3,4],\{5\},\{6\},\{1\}$, in this order.

## Sources

- A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, "A fast and simple algorithm for bounds consistency of the alldifferent constraint", *Proceedings of the Eighteenth International Joint Conference on Artificial Intelligence (IJCAI 2003)*, 245–250, [https://www.ijcai.org/Proceedings/03/Papers/036.pdf](https://www.ijcai.org/Proceedings/03/Papers/036.pdf). Definitions 1 and 2 and Example 1, §2, pp. 245–246.
- C.-G. Quimper, A. López-Ortiz, P. van Beek and A. Golynski, "Improved algorithms for the global cardinality constraint", *Principles and Practice of Constraint Programming – CP 2004*, Lecture Notes in Computer Science 3258 (2004), 542–556, doi:10.1007/978-3-540-30201-8_40. Definitions 1 and 2, §2.
- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, "Decompositions of all different, global cardinality and related constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 419–423, [https://www.ijcai.org/proceedings/2009/77](https://www.ijcai.org/proceedings/2009/77). §2 (DC, BC, RC), arXiv:0905.3755v1, [https://arxiv.org/abs/0905.3755v1](https://arxiv.org/abs/0905.3755v1).
