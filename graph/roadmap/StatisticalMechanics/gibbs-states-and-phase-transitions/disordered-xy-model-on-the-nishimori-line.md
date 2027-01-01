# The disordered XY model on the Nishimori line

Let $d \ge 1$ and let $\Lambda \subset \mathbb Z^d$ be a finite set. Write $E(\Lambda)$ for the set of oriented nearest-neighbour edges of $\Lambda$: the ordered pairs $(i, j)$ of points $i, j \in \Lambda$ at Euclidean distance $1$, so that each nearest-neighbour pair of $\Lambda$ gives two oriented edges, $(i, j)$ and $(j, i)$. A spin configuration assigns an angle $\theta(i) \in [0, 2\pi)$ to each $i \in \Lambda$.

**Disorder.** Fix $u > 0$. A quenched disorder is a random family $\omega = (\omega_{i,j})_{(i,j) \in E(\Lambda)}$ of real numbers such that

- $\omega_{i,j} = -\omega_{j,i}$ for every $(i, j) \in E(\Lambda)$;
- for every choice of one orientation of each nearest-neighbour pair, the variables $\omega_{i,j}$ so chosen are independent;
- for each $(i, j) \in E(\Lambda)$, the law of $\omega_{i,j}$ is supported on $[-\pi, \pi)$ with density

    $$
    \rho_u(w) = \frac{e^{u \cos w}}{Z_{\rho_u}}, \qquad Z_{\rho_u} = \int_{-\pi}^{\pi} e^{u \cos w}\, dw .
    $$

So $\omega$ has the product law, of $\rho_u$ over the nearest-neighbour pairs; write $\mathbb P^{XY}_u$ and $\mathbb E^{XY}_u$ for this law of $\omega$ and its expectation.

**Quenched Gibbs measure.** For a fixed disorder $\omega$ and an inverse temperature $\beta > 0$, the quenched Gibbs measure $\langle \cdot \rangle_{\omega, \beta, \Lambda}$ with free boundary conditions is the probability measure on $[0, 2\pi)^\Lambda$ with density proportional to

$$
\exp\Big(\frac{\beta}{2} \sum_{(i,j) \in E(\Lambda)} \cos\big(\theta(i) - \theta(j) + \omega_{i,j}\big)\Big)
$$

with respect to the product $\prod_{i \in \Lambda} d\theta(i)$ of Lebesgue measures; its partition function, the integral of this exponential, is $Z_{\omega, \beta, \Lambda}$.

**The Nishimori line** is the case $u = \beta$. Along it, the averaged quenched expectation of a real function $F$ of the spins is $\mathbb E^{XY}_\beta \langle F \rangle_{\omega, \beta, \Lambda}$: the integral over $\omega$, with respect to $\mathbb P^{XY}_\beta$, of the integral of $F$ with respect to the quenched Gibbs measure. In both integrals, the integral of a function that is not integrable is read as $0$.

## Remarks

For a complex function $F$ of the spins with integrable real and imaginary parts, the averaged quenched expectation is that of the real part plus $i$ times that of the imaginary part. For a nonnegative $F$ the usual quenched and averaged expectations, with values in $[0,+\infty]$, can be $+\infty$ where the convention above gives $0$. This is not part of the formal statement.

The source's claims beyond the statement above. Garban and Spencer state Definition 1.1 for a finite box $\Lambda \subset \mathbb Z^d$ and apply it to every finite $\Lambda \subset \mathbb Z^d$ in their Theorem 1.3. The classical XY model in their (1.1) has no factor $\frac12$ in the weight. They explain it in footnote 1 (p. 3): in this less symmetric case the sum is over oriented edges, and one may equivalently choose a direction for each edge and remove $\frac12$; both definitions match when $u \to \infty$. They also note (p. 3) that $\mathbb P^{XY}_u$ converges in law to the case of no disorder, $\omega \equiv 0$, as $u \to \infty$. The source states the independence for any two edges; the law it denotes $\mathbb P^{XY}_u$, and its Lemma 2.1, are the product law. This is not part of the formal statement.

## Sources

- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", *Journal of Mathematical Physics* 63(9) (2022), 093302, <https://doi.org/10.1063/5.0087024>, read in [arXiv:2109.01617v3](https://arxiv.org/abs/2109.01617v3) (March 27, 2023): §1.2.1, Definition 1.1, (1.3)–(1.5), Definition 1.2 and footnote 1, p. 3; §2, Lemma 2.1, p. 7.
