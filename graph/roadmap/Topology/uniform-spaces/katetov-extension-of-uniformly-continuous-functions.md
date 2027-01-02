# Katětov's extension theorem for bounded uniformly continuous real-valued functions

Let $X$ be a uniform space; no separation axiom is assumed. Let $A$ be any subset of $X$, let $a \le b$ be real numbers, and let $f \colon A \to [a, b]$ be uniformly continuous for the uniformity that $A$ inherits from $X$, that is, for every $\varepsilon > 0$ there is an entourage $V$ of $X$ such that $|f(x) - f(y)| \le \varepsilon$ for all $x, y \in A$ with $(x, y) \in V$. Then there is a uniformly continuous function $F \colon X \to [a, b]$ with $F(x) = f(x)$ for all $x \in A$.

## Expansion

If $A$ is empty or $a = b$, let $F$ be constantly equal to $a$. Otherwise change the scale so that $[a, b] = [0, 1]$. Choose symmetric entourages $V_0 = X \times X$, $V_1$, $V_2$, … such that $V_{n+1} \circ V_{n+1} \circ V_{n+1} \subseteq V_n$ and $|f(x) - f(y)| \le 2^{-n}$ for all $x, y \in A$ with $(x, y) \in V_n$. Let $g(x, y)$ be the infimum of the numbers $2^{-n}$ with $(x, y) \in V_n$, and let $d(x, y)$ be the infimum of the sums $g(x_0, x_1) + \dots + g(x_{k-1}, x_k)$ over all finite sequences with $x_0 = x$ and $x_k = y$. Then $d$ is a pseudometric with $d \le g$.

If the sum for a sequence is less than $2^{-n}$, then its ends satisfy $(x_0, x_k) \in V_n$. This is shown by induction on $k$. For $k = 0$ it holds because the diagonal lies in $V_n$. For $k > 0$ take the first step at which the partial sum reaches half of the whole sum, or any step if the whole sum is $0$. The sums before it and after it are at most half of the whole sum. Then both are less than $2^{-n-1}$, and the value of $g$ at the step is $0$ or a power of $2$ that is less than $2^{-n}$. So all three parts give pairs in $V_{n+1}$, and $(x_0, x_k) \in V_n$. Now let $g(x, y) = 2^{-k} > 0$. Then $(x, y) \notin V_{k+1}$, and so $d(x, y) \ge 2^{-k-1}$. Hence $|f(x) - f(y)| \le g(x, y) \le 2 d(x, y)$ for all $x, y \in A$. Put

$$
F(x) = \min\Bigl(1,\ \inf_{y \in A} \bigl(f(y) + 2 d(x, y)\bigr)\Bigr).
$$

Then $F$ has values in $[0, 1]$ and agrees with $f$ on $A$, because $f(x) \le f(y) + 2 d(x, y)$ for $x, y \in A$. By the triangle inequality $|F(x) - F(x')| \le 2 d(x, x')$ for all $x, x' \in X$, and $d \le 2^{-n}$ on $V_n$, so $F$ is uniformly continuous. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Katětov's article for the extension of bounded uniformly continuous functions, compare the statement with it, take the correction to the article into account, and give the place.

## Depends on

- [Uniform continuity of a function on a subset](uniform-continuity-real.md), for the condition on $f$

## Proof depends on

- [Triangle inequality for pseudometric distance](../metric-spaces/triangle-inequality-for-pseudometric-distance.md), for the estimate of $F$

## Related topics

- [Tietze extension theorem for functions into a closed interval](../general-topology/tietze-extension.md), for continuous functions on closed subsets of a normal space

## Sources

- M. Katětov, *On real-valued functions in topological spaces*, Fundamenta Mathematicae 38 (1951), 85–91; correction in 40 (1953), 203–205 (not read; unverified).
