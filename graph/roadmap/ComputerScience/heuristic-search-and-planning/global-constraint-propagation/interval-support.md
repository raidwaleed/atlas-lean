# Interval support of a value in a constraint

Let $V$ be a linearly ordered set in which every interval $[a,b]=\{v\in V:a\le v\le b\}$ is finite, for example $\mathbb Z$. Let $(x_i)_{i\in I}$ be a family of variables with values in $V$, let $C\subseteq V^I$ be a constraint on them, given as the set of its allowed tuples, and let $D$ give each variable $x_i$ a nonempty finite set $D(x_i)\subseteq V$.

For $i\in I$, a value $v\in V$ of the variable $x_i$ has an **interval support** in $C$ on $D$ when some $t\in C$ has $t_i=v$ and

$$
\min D(x_j)\le t_j\le\max D(x_j)\qquad\text{for every }j\in I.
$$

The value $v$ need not belong to $D(x_i)$.

See [Range consistency of a constraint](range-consistency.md) and [Bounds consistency of a constraint](bounds-and-range-consistency.md) for consistency notions defined by interval supports.

## Remarks

A value $v$ of $x_i$ has a [support](has-support.md), also called a domain support, when some $t\in C$ has $t_i=v$ and $t_j\in D(x_j)$ for every $j\in I$. Such a value has an interval support, since every element of $D(x_j)$ lies between $\min D(x_j)$ and $\max D(x_j)$. This is not part of the definition.

## Sources

- A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek, "A fast and simple algorithm for bounds consistency of the alldifferent constraint", *Proceedings of the Eighteenth International Joint Conference on Artificial Intelligence (IJCAI 2003)*, 245–250, [https://www.ijcai.org/Proceedings/03/Papers/036.pdf](https://www.ijcai.org/Proceedings/03/Papers/036.pdf). Definition 1 (domain and interval support), §2, pp. 245–246.
- C.-G. Quimper, A. López-Ortiz, P. van Beek and A. Golynski, "Improved algorithms for the global cardinality constraint", *Principles and Practice of Constraint Programming – CP 2004*, Lecture Notes in Computer Science 3258 (2004), 542–556, doi:10.1007/978-3-540-30201-8_40. Definitions 1 and 2, §2.
- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, "Decompositions of all different, global cardinality and related constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 419–423, [https://www.ijcai.org/proceedings/2009/77](https://www.ijcai.org/proceedings/2009/77). §2 (DC, BC, RC), arXiv:0905.3755v1, [https://arxiv.org/abs/0905.3755v1](https://arxiv.org/abs/0905.3755v1).
