# Double limit theorem for uniformly convergent sequences of maps into a complete metric space

Let $X$ be a metric space, let $S \subseteq X$, and let $a \in X$ be a limit point of $S$: every neighbourhood of $a$ contains a point of $S$ other than $a$. Let $(Y, \rho)$ be a [complete](../../../../Topology/uniform-spaces/complete-space.md) metric space, and let $f_n : S \to Y$ for $n \in \mathbb{N}$ and $f : S \to Y$ be functions such that, with the suprema taken in $[0, \infty]$,

$$\sup_{x \in S} \rho(f_n(x), f(x)) \longrightarrow 0 \qquad (n \to \infty).$$

Suppose that for every $n$ the limit $L_n = \lim_{x \to a,\, x \in S \setminus \{a\}} f_n(x)$ exists in $Y$. Then the sequence $(L_n)$ converges in $Y$, the limit of $f(x)$ as $x \to a$ with $x \in S \setminus \{a\}$ exists in $Y$, and the two are equal:

$$\lim_{\substack{x \to a \\ x \in S \setminus \{a\}}}\ \lim_{n \to \infty} f_n(x) = \lim_{n \to \infty}\ \lim_{\substack{x \to a \\ x \in S \setminus \{a\}}} f_n(x).$$

## Remarks

See [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md) for uniform limits of continuous functions.

## Expansion

Let $\varepsilon > 0$. There is $N$ with $\rho(f_n(x), f(x)) \le \varepsilon$ for all $n \ge N$ and $x \in S$, so

$$\rho(f_m(x), f_n(x)) \le 2\varepsilon \qquad (m, n \ge N,\ x \in S).$$

Let $x \to a$ with $x \in S \setminus \{a\}$; such points exist in every neighbourhood of $a$. By the continuity of the metric, $\rho(L_m, L_n) \le 2\varepsilon$ for $m, n \ge N$. So $(L_n)$ is a Cauchy sequence, and it converges to some $L \in Y$, because $Y$ is complete. Letting $m \to \infty$ gives $\rho(L, L_N) \le 2\varepsilon$.

For $x \in S \setminus \{a\}$,

$$\rho(f(x), L) \le \rho(f(x), f_N(x)) + \rho(f_N(x), L_N) + \rho(L_N, L) \le 3\varepsilon + \rho(f_N(x), L_N).$$

The last term is at most $\varepsilon$ when $x$ is close enough to $a$, so $\rho(f(x), L) \le 4\varepsilon$ for these $x$. As $\varepsilon > 0$ was arbitrary, $f(x) \to L$ as $x \to a$ with $x \in S \setminus \{a\}$. This proof is not part of the statement.

- Source-check: look in Rudin's book for the theorem on uniform convergence and limits of functions, compare the statement with it and give the place.

## Depends on

- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

None.

## Sources

- W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976 (not read; unverified).
