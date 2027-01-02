# Maximal elements of an acyclic relation with open lower sections on a compact space

Let $K$ be a nonempty compact topological space, for example a nonempty compact subset of a topological space with the subspace topology; no separation axiom is assumed. Let $P$ be a binary relation on $K$, where $y \mathrel{P} x$ means that $y$ is strictly preferred to $x$. Suppose that:

- $P$ is acyclic: there are no integer $n \ge 1$ and elements $x_1, \dots, x_n$ of $K$ such that $x_i \mathrel{P} x_{i+1}$ for $1 \le i < n$ and $x_n \mathrel{P} x_1$ (for $n = 1$ this says that no $x$ satisfies $x \mathrel{P} x$);
- $P$ has open lower sections: for every $y \in K$ the set $\{x \in K : y \mathrel{P} x\}$ is open in $K$.

Then $P$ has a maximal element: there is $x^* \in K$ such that no $y \in K$ satisfies $y \mathrel{P} x^*$.

## Expansion

If there were no maximal element, the lower sections would cover $K$, and by compactness finitely many of them, those of $y_1, \dots, y_m$, would cover it. Each $y_j$ would then lie in the lower section of some $y_i$, so that $y_i \mathrel{P} y_j$. Going from each element to one that is preferred to it, inside a finite set, one must come back to an earlier element, which gives a cycle of $P$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Bergstrom's article for the existence of maximal elements of acyclic relations on compact sets, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. C. Bergstrom, "Maximal elements of acyclic relations on compact sets", *Journal of Economic Theory* 10 (1975), 403–404 (not read; unverified).
- M. Walker, "On the existence of maximal elements", *Journal of Economic Theory* 16 (1977), 470–474 (not read; unverified).
