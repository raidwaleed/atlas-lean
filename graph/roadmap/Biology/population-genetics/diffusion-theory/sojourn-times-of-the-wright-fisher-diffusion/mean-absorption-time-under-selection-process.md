# Mean absorption time under selection, process form

Let $\sigma$ and $p$ be real, $\mu$ a probability measure and $(X_t)_{t \ge 0}$ a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$ under $\mu$, with $X_0 = p$ almost surely. Then the [absorption time](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md) $\tau$ of $X$ is integrable and

$$\mathbb{E}_\mu[\tau] = T_\sigma(p),$$

where $T_\sigma$ is the [mean absorption time under selection](selection-mean-absorption-time.md) and time is in units of $2N$ generations. The initial frequency satisfies $p \in [0, 1]$; at $p = 0$ or $p = 1$ both sides are $0$.

## Proof sketch

This is the case $f = 1$ of Durrett's Theorem 7.12. For $0<p<1$, write $L_\sigma$ for the generator. On $(0, 1)$, $T_\sigma$ is twice continuously differentiable, as the solution formula (7.35) in the proof of Durrett's Theorem 7.16 shows, and $L_\sigma T_\sigma = -1$, so $T_\sigma(X_t) + t$ is a martingale while $X$ stays in a compact subinterval of $(0, 1)$; the derivatives of $T_\sigma$ are unbounded at $0$ and $1$, so the argument first stops $X$ on leaving $[\varepsilon, 1 - \varepsilon]$, at the exit time $\tau_\varepsilon$, and optional stopping at the bounded time $\tau_\varepsilon \wedge t$ gives $\mathbb{E}[\tau_\varepsilon \wedge t] = T_\sigma(p) - \mathbb{E}[T_\sigma(X_{\tau_\varepsilon \wedge t})]$, which is bounded since $T_\sigma$ is continuous on $[0, 1]$. Letting $t \to \infty$ and $\varepsilon \to 0$, $\tau_\varepsilon$ increases to $\tau$, by continuity of the paths of $X$; monotone convergence makes $\tau$ integrable, and $T_\sigma(X_\tau) = 0$ with bounded convergence gives $\mathbb{E}[\tau] = T_\sigma(p)$.

## Remarks

The source's claims beyond the statement above.

Durrett computes the right side as the integral of the Green's function over the interval (the corollary (7.37) of Theorem 7.16); for additive selection that Green's function, (7.48) for $\sigma \ne 0$ and (7.43) for $\sigma = 0$, is the [sojourn density](../allele-age-and-the-maruyama-effect/selection-green.md) whose integral defines $T_\sigma$. Without selection $T_0$ is the [Kimura–Ohta time](selection-mean-absorption-time-zero.md), and the statement is the [Kimura–Ohta mean absorption time, process form](../fixation-and-absorption-in-the-wright-fisher-dif/integral-absorption-time.md). The [occupation-time formula](occupation-time-formula-under-selection.md) extends the statement from the constant $1$ to bounded Borel functions of the path.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, §7.6, Theorem 7.12 (with $f = 1$); §7.7, Theorem 7.16, (7.35) and the corollary (7.37); §7.8, Example 7.26, (7.48), and, for $\sigma = 0$, §7.8, Example 7.23, (7.43); Durrett's $\gamma$ is $\sigma$ here (the generator is $\frac12 x(1 - x) f'' + \gamma x(1 - x) f'$, §7.2, (7.5) and (7.6), p. 256) (not read; unverified).
