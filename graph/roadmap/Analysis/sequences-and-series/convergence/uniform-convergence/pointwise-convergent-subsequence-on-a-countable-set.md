# A pointwise bounded sequence of functions from a countable set to a normed abelian group with compact closed balls has a pointwise convergent subsequence

Let $X$ be a countable set, possibly finite or empty, and let $E$ be a normed abelian group in which every closed ball is compact. Let $f_n : X \to E$ for $n \in \mathbb{N}$ be functions such that for every $x \in X$ there is a real number $M_x$ with $\|f_n(x)\| \le M_x$ for all $n$. Then there are a strictly increasing map $\varphi : \mathbb{N} \to \mathbb{N}$ and a function $g : X \to E$ such that $f_{\varphi(k)}(x) \to g(x)$ as $k \to \infty$ for every $x \in X$.

## Remarks

The real numbers and the complex numbers with the absolute value are such groups, so the statement covers pointwise bounded sequences of real or complex functions. This is not part of the formal statement.

## Proof sketch

If $X$ is empty, take $\varphi(k) = k$. Otherwise write $X = \{x_0, x_1, x_2, \dots\}$, with repetitions if $X$ is finite. A bounded sequence in $E$ lies in a closed ball with centre $0$, which is a compact metric space, so it has a convergent subsequence. This gives strictly increasing maps $\sigma_j : \mathbb{N} \to \mathbb{N}$ for $j \ge 0$ such that $(f_{\sigma_j(k)}(x_j))_k$ converges and, for $j \ge 1$, $\sigma_j = \sigma_{j-1} \circ \tau_j$ with a strictly increasing map $\tau_j$: choose $\sigma_0$ for the sequence $(f_n(x_0))_n$, and when $\sigma_{j-1}$ has been chosen, choose $\tau_j$ for the sequence $(f_{\sigma_{j-1}(k)}(x_j))_k$.

Put $\varphi(k) = \sigma_k(k)$. A strictly increasing map $\tau : \mathbb{N} \to \mathbb{N}$ satisfies $\tau(m) \ge m$ for every $m$, so $\varphi(k+1) = \sigma_k(\tau_{k+1}(k+1)) \ge \sigma_k(k+1) > \varphi(k)$. Fix $j \ge 0$. For $k \ge j$ the map $\sigma_k$ is $\sigma_j$ composed with a strictly increasing map, so $\varphi(k) = \sigma_j(m_k)$ with $m_k \ge k$. Hence $f_{\varphi(k)}(x_j)$ tends to the limit of $(f_{\sigma_j(m)}(x_j))_m$ as $k \to \infty$. So $(f_{\varphi(k)}(x))_k$ converges for every $x \in X$, and $g(x)$ is its limit.

## Sources

- J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, version 6.3, 2026, §11.6, Proposition 11.6.5, p. 172, for complex-valued functions, <https://www.jirka.org/ra/>.
