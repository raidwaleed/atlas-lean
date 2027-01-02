# Transition of the Steindl model from an exponential initial density

In the [Steindl model of random income growth](steindl-model-of-random-income-growth.md) with growth rate $\mu > 0$, reset rate $\delta > 0$ and $\zeta = \delta/\mu$, start from the stationary density of an earlier economy, $p_0(x) = \zeta_0 e^{-\zeta_0 x}$ for $x \ge 0$, with $\zeta_0 > 0$. Then:

1. there is a transition from $p_0$, and every transition $p$ from $p_0$ satisfies, for $x \ge 0$ and $t \ge 0$ with $x \ne \mu t$,

    $$p(x, t) = \begin{cases} \zeta e^{-\zeta x}, & 0 \le x < \mu t, \\ \zeta_0\, e^{-\zeta_0 x + (\zeta_0 - \zeta)\mu t}, & x > \mu t; \end{cases}$$

    the function given by these two branches, with the first one also on the line $x = \mu t$, is a transition from $p_0$;

2. for every transition $p$ from $p_0$ and every $x > 0$, $p(x, t) = p_\infty(x) = \zeta e^{-\zeta x}$ for all $t > x/\mu$;

3. for every transition $p$ from $p_0$, the local exponent $-\partial_x \log p(x, t)$ is $\zeta_0$ for $t \ge 0$ and $x > \mu t$, and it is $\zeta$ for $0 < x < \mu t$. So the local exponent at $x > 0$ keeps its old value $\zeta_0$ until time $x/\mu$ and has the value $\zeta$ after it;

4. for every transition $p$ from $p_0$ and every $t \ge 0$, $-\partial_x \log p(x, t) \to \zeta_0$ as $x \to \infty$: the exponent of the far tail does not change in finite time.

## Remarks

For $t > 0$, the two branches tend to $\zeta e^{-\zeta \mu t}$ and $\zeta_0 e^{-\zeta \mu t}$ at the line $x = \mu t$. So if $\zeta_0 \ne \zeta$, every transition from $p_0$ has a jump there, which moves outward at speed $\mu$. If $\zeta_0 = \zeta$, the two branches agree and there is no such jump: the density is the stationary one off the line. This is not part of the formal statement.

## Sources
- X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality", *Econometrica* 84(6):2071–2111, 2016, <https://doi.org/10.3982/ECTA13569> (version read: the typeset journal article): Section 4.2.3, Lemma 1 with the formula (23), and the discussion after it of the traveling discontinuity and the slow convergence of the tail exponent. The source states the lemma.
