# Invariant compact set and attractor of the Yoccoz–Birkeland integral equation

**Setting.** The **Yoccoz–Birkeland model** describes the number $N(t)$ of sexually mature females (time in years) of a species with maturation age $A_0 > 0$, maximal age $A_1 > A_0$, density-dependent fertility $m(N)$ (female offspring per female per year in good conditions), seasonal reproduction fraction $\rho(t) \in [0,1]$ (measurable and 1-periodic) and the linear survival function $\varsigma(a) = 1 - a/A_1$ on $[0,A_1]$ (the source's choice (2.2), on which $N_{max}$ and $L$ below depend):

$$N(t) = \int_{A_0}^{A_1} N(t-a)\,m\big(N(t-a)\big)\,\rho(t-a)\,\varsigma(a)\,da.$$

Taking the season phase $t_0 \pmod 1$ together with a continuous nonnegative history $N$ on $[-A_1, 0]$ satisfying the endpoint compatibility condition $N(0) = \int_{A_0}^{A_1} N(-a)\,m(N(-a))\,\rho(t_0 - a)\,\varsigma(a)\,da$ (the phase-labelled history space $Y^\sharp$ of Section 2), this determines $N$ for all later times and defines a semiflow $T^s$ on $Y^\sharp$.

**Theorem (Theorem 2.1, from Arlot).** Assume $N \mapsto Nm(N)$ is uniformly continuous on $[0,\infty)$ and
1. $m_0/2 \le m(N) \le m_0$ for $N \le 1$ and $\min\{1/2, N^{-\gamma}\}m_0 \le m(N) \le m_0N^{-\gamma}$ for $N \ge 1$, with $\gamma \ge 1$;
2. $0 \le \rho \le 1$ and $\rho = 1$ on an interval of length $1 - \rho_w$ each year, with $0 < \rho_w < 1$ (a positive winter length);
3. $A_1 \ge \max\{2A_0, A_0 + 1\}$ and $c_0m_0 > 2$, where $c_0 = \int_{A_0+\rho_w}^{A_0+1}\varsigma(a)\,da$.

Let $N_{max} = m_0\frac{A_1}{2}\big(1 - \frac{A_0}{A_1}\big)$, $L = m_0\big(3 - \frac{A_0}{A_1}\big)$ and $\mathcal K \subset Y^\sharp$ the set of phase-labelled, endpoint-compatible histories $(t_0, N) \in Y^\sharp$ with $\frac{c_0m_0}{2}N_{max}^{1-\gamma} \le N \le N_{max}$ on $[-A_1, 0]$ that are $L$-Lipschitz. Then $\mathcal K$ is compact and forward invariant ($T^s(\mathcal K)\subseteq\mathcal K$ for all $s\ge0$), and $\Lambda = \bigcap_{n\ge0}T^n(\mathcal K)$ is compact and invariant ($T^s(\Lambda)=\Lambda$ for all $s\ge0$).

## Remarks

In the source, Theorem 2.1 also prints clause (2), that every $(t_{0},N)\in Y^{\sharp}$ has some $s_{0}\geq 0$ with $T^{s}(t_{0},N)\in\mathcal{K}$ whenever $s\geq s_{0}$, clause (4), that for every neighbourhood $U$ of $\Lambda$ and every $(t_{0},N)\in Y^{\sharp}$ some $s_{0}\geq 0$ gives $T^{s}(t_{0},N)\in U$ whenever $s\geq s_{0}$, and clause (5), that $\Lambda$ is a global attractor of $\left((T^{s})_{s\geq 0},Y^{\sharp}\right)$. Clauses (2), (4) and (5) fail: the zero history stays zero and never enters $\mathcal K$, an open set containing $\Lambda$ misses its whole orbit, and so $\Lambda$ is not globally attracting.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Check (derived, not stated in the source) that the zero history stays zero and that, with the source's seasonal choice (2.2), where $\rho = 0$ on $[0, \rho_w)$ modulo $1$, so does a continuous non-zero history that vanishes outside the set where $\rho = 0$ (in particular $N(0) = 0$), because every birth term $N(t-a)\,m(N(t-a))\,\rho(t-a)$ is zero; neither enters $\mathcal K$, whose histories are bounded below by $\frac{c_0m_0}{2}N_{max}^{1-\gamma} \gt 0$, nor approaches $\Lambda \subseteq \mathcal K$.

## Related results

- [Attractor and periodic solutions of the Yoccoz–Birkeland model coupled with prices](attractor-and-periodic-solutions-of-the-model-coupled-with-prices.md): the coupled livestock–market model of the same article.

## Sources

- Sylvain Arlot, Stefano Marmi and Duccio Papini, "Coupling the Yoccoz–Birkeland population model with price dynamics: chaotic livestock commodities market cycles", arXiv:1803.05404 (2018), Section 2 (model with the choices (2.2)–(2.3), and Theorem 2.1), <https://doi.org/10.48550/arXiv.1803.05404>. Published version: Nonlinearity, Volume 32 (2019), Number 7, 2564-2592, <https://doi.org/10.1088/1361-6544/ab0eb7>.
