# Inverse contraction principle

Let $X$ and $Y$ be Hausdorff topological spaces with their Borel $\sigma$-algebras, let $g : Y \to X$ be continuous and injective, and let $(a_n)$ be real numbers with $a_n \to \infty$. Let $(\mu_n)$ be a sequence of Borel probability measures on $Y$ that is exponentially tight at speed $a_n$: for every real $b$ there is a compact set $K \subseteq Y$ with

$$
\limsup_{n \to \infty} \frac{1}{a_n} \log \mu_n(Y \setminus K) \le -b ,
$$

where $\log 0 = -\infty$. Let $\nu_n = g_* \mu_n$ be the image measures on $X$, so that $\nu_n(B) = \mu_n(g^{-1}(B))$ for every Borel set $B \subseteq X$. Suppose that $(\nu_n)$ satisfies the [large deviation principle at speed $a_n$](../large-deviation-principle/satisfies-ldpat-speed.md) with a [rate function](../large-deviation-principle/is-rate-function.md) $I : X \to [0, \infty]$.

Then $(\mu_n)$ satisfies the large deviation principle on $Y$ at speed $a_n$ with the rate function $y \mapsto I(g(y))$, and this is a [good rate function](../large-deviation-principle/is-good-rate-function.md).

## Remarks

Let $X$ and $Y$ be the same set with two Hausdorff topologies, that of $Y$ finer than that of $X$, and let $g$ be the identity map. The statement then says that a large deviation principle for the coarser topology also holds for the finer one, at the same speed and with the same rate function, if the measures are Borel probability measures for the finer topology and are exponentially tight at this speed for the finer topology. This is not part of the statement.

For a family $(\mu_\varepsilon)_{\varepsilon > 0}$ of Borel probability measures on $Y$ with speed $1/\varepsilon$ as $\varepsilon \downarrow 0$, apply the statement to $(\mu_{\varepsilon_n})$ and $a_n = 1/\varepsilon_n$ for each sequence of positive numbers $\varepsilon_n \to 0$: an upper bound on an upper limit, or a lower bound on a lower limit, holds as $\varepsilon \downarrow 0$ exactly when it holds along each of these sequences. This is not part of the statement.

See [Contraction principle](../contraction-principle/satisfies-ldp-map.md) for the transfer of a large deviation principle with a good rate function, at speed $n$, from the measures on the domain of a continuous map to their images.

## Expansion

Only the $n$ with $a_n > 0$ matter for the limits. Compact subsets of $X$ and of $Y$ are closed, and $g^{-1}(g(A)) = A$ for every $A \subseteq Y$, because $g$ is injective.

*Good rate function.* The function $I \circ g$ is lower semicontinuous on $Y$. Let $a \ge 0$ be real, and let $K$ be a compact set as above for $b = a + 1$. The set $X \setminus g(K)$ is open and its preimage is $Y \setminus K$, so the lower bound for $(\nu_n)$ gives $\inf_{X \setminus g(K)} I \ge a + 1$. Hence $\{I \le a\} \subseteq g(K)$, and $\{I \circ g \le a\}$ is a closed subset of $K$, so it is compact.

*Lower bound.* Let $G \subseteq Y$ be open and $y \in G$ with $I(g(y)) < \infty$. Take a real $b > I(g(y))$ and a compact set $K$ as above for it. The set $V = X \setminus g(K \setminus G)$ is open, it contains $g(y)$, and $g^{-1}(V) = G \cup (Y \setminus K)$. So $\nu_n(V) \le \mu_n(G) + \mu_n(Y \setminus K)$, and

$$
-I(g(y)) \le \liminf_{n \to \infty} \frac{1}{a_n} \log \nu_n(V) \le \max\Bigl( \liminf_{n \to \infty} \frac{1}{a_n} \log \mu_n(G),\ -b \Bigr) .
$$

As $-b < -I(g(y))$, the maximum is its first term. Take the supremum over the points $y \in G$ with $I(g(y)) < \infty$; if there is none, the lower bound for $G$ is trivial.

*Upper bound.* Let $F \subseteq Y$ be closed, let $b$ be real, and let $K$ be a compact set as above for $b$. The set $g(F \cap K)$ is compact, so it is closed, and $\mu_n(F) \le \nu_n(g(F \cap K)) + \mu_n(Y \setminus K)$. The upper bound for $(\nu_n)$ on $g(F \cap K)$ gives

$$
\limsup_{n \to \infty} \frac{1}{a_n} \log \mu_n(F) \le \max\Bigl( -\inf_{y \in F \cap K} I(g(y)),\ -b \Bigr) \le \max\Bigl( -\inf_{y \in F} I(g(y)),\ -b \Bigr) .
$$

Let $b \to \infty$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dembo and Zeitouni's book for the inverse contraction principle, compare the statement with it and give the place.

## Depends on

- [Large deviation principle at speed $a_N$](../large-deviation-principle/satisfies-ldpat-speed.md)
- [Rate function](../large-deviation-principle/is-rate-function.md)
- [Good rate function](../large-deviation-principle/is-good-rate-function.md)

## Proof depends on

None.

## Sources

- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), <https://doi.org/10.1007/978-1-4612-5320-4> (not read; unverified).
