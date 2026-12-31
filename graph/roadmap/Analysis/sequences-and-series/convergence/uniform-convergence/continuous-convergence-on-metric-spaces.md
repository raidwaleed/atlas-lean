# A sequence of maps between metric spaces converges continuously if and only if it converges uniformly on compact sets to a continuous limit

Let $(X, d)$ and $(Y, \rho)$ be metric spaces, and let $f_n : X \to Y$ for $n \in \mathbb{N}$ and $f : X \to Y$ be functions. No continuity of the $f_n$ is assumed. These two conditions are equivalent:

1. For every $x \in X$ and every sequence $(x_n)$ in $X$ with $x_n \to x$, one has $f_n(x_n) \to f(x)$. (The sequence $(f_n)$ *converges continuously* to $f$.)
2. The function $f$ is [continuous](../../../../Topology/topological-spaces/continuous-map.md), and for every nonempty [compact](../../../../Topology/compactness/compact-subsets/compact-subset.md) set $K \subseteq X$ one has $\sup_{x \in K} \rho(f_n(x), f(x)) \to 0$ as $n \to \infty$, with the suprema taken in $[0, \infty]$.

## Expansion

*From 2 to 1.* Let $x_n \to x$. The set $K = \{x\} \cup \{x_n : n \in \mathbb{N}\}$ is compact: every sequence in $K$ either takes one value infinitely often or has a subsequence that converges to $x$. Then

$$\rho(f_n(x_n), f(x)) \le \sup_{y \in K} \rho(f_n(y), f(y)) + \rho(f(x_n), f(x)),$$

and both terms on the right tend to $0$.

*From 1 to 2.* First, condition 1 passes to subsequences: if $n_0 < n_1 < n_2 < \cdots$ and $y_k \to x$, then $f_{n_k}(y_k) \to f(x)$ as $k \to \infty$. To see this, put $x_n = y_k$ if $n = n_k$, and $x_n = x$ if $n$ is none of the $n_k$. Then $x_n \to x$, so $f_n(x_n) \to f(x)$, and the values $f_{n_k}(y_k)$ form a subsequence of the sequence $(f_n(x_n))$.

*Continuity of $f$.* Let $y_k \to x$. Condition 1 for the constant sequence $y_k, y_k, \dots$ gives $f_n(y_k) \to f(y_k)$ as $n \to \infty$, for each $k$. So there is $n_0$ with $\rho(f_{n_0}(y_0), f(y_0)) < 1$, and when $n_{k-1}$ has been chosen, there is $n_k > n_{k-1}$ with $\rho(f_{n_k}(y_k), f(y_k)) < 1/(k+1)$. Then

$$\rho(f(y_k), f(x)) \le \frac{1}{k+1} + \rho(f_{n_k}(y_k), f(x)) \longrightarrow 0.$$

*Uniform convergence on $K$.* Suppose that it fails for a nonempty compact set $K$. Then there are $\varepsilon > 0$, indices $n_0 < n_1 < \cdots$ and points $y_k \in K$ with $\rho(f_{n_k}(y_k), f(y_k)) \ge \varepsilon$ for every $k$. After passing to a subsequence, $y_k \to x$ for some $x \in K$. Then $f_{n_k}(y_k) \to f(x)$, and $f(y_k) \to f(x)$ because $f$ is continuous. So $\rho(f_{n_k}(y_k), f(y_k)) \to 0$, a contradiction. This proof is not part of the statement.

- Source-check: look in Remmert's book for continuous convergence and its relation to compact convergence, compare the statement with it and give the place.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md)

## Sources

- R. Remmert, *Theory of Complex Functions*, Graduate Texts in Mathematics 122, Springer, 1991 (not read; unverified).
