# Countdown process–sequence pathwise bijection

This page compares two event-based descriptions of a stochastic spiking network. One is the continuous-time countdown process, which tracks each neuron's time to its next spike. The other is the discrete countdown sequence, which samples that process at the start and just after each spike.

**Countdown process.** In a network of $N$ spiking neurons, let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime, and let $X(t) = (X^{(1)}(t), \dots, X^{(N)}(t))$. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state if no spike is received meanwhile);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$, whose law depends only on the current countdown value $X^{(j)}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The spike times $t_1 < t_2 < \dots$ are the times at which some countdown reaches $0$. Put $t_0 = 0$ and $X_0 = X(0)$, the vector of initial countdowns. On this page the embedded *countdown sequence* $(X_n, t_n)_{n \ge 0}$ starts with this initial record. For $n \ge 1$ it records the countdowns $X_n = X(t_n^+)$ just after the $n$-th spike time $t_n$.

**Proposition.** For a network of $N$ spiking neurons with countdown process $X(t)$ and countdown sequence $(X_n, t_n)_{n \ge 0}$, the continuous-time countdown process and the discrete countdown sequence are in pathwise one-to-one correspondence. If infinitely many spikes accumulate at a finite time, this concerns the process before that time.

## Proof

The spike times and the records are read off the path of $X$ by their definition. Conversely, the records determine the path. A neuron that would never fire has an infinite countdown, which stays infinite between spikes, so take $\infty - s = \infty$. After the record $(X_n, t_n)$ every countdown falls at unit rate until the next spike. Hence

$$
X(t) = X_n - (t - t_n)(1, \dots, 1) \quad (t_n < t < t_{n+1}), \qquad t_{n+1} = t_n + \min_j X_n^{(j)}.
$$

The value just before the next spike is this expression at $t = t_{n+1}$, and the value just after it is $X_{n+1}$. If $\min_j X_n^{(j)} = \infty$, there is no further spike, the sequence ends with $X_n$, and the formula holds for all $t > t_n$. Together with $X(0) = X_0$, this gives the process at all times before the spikes accumulate, and at all times if they do not.

The initial record cannot be left out. For two neurons, the initial countdowns $(1, 2)$ and $(1, 3)$ both give a first spike at $t_1 = 1$. If the new countdowns are then $(5, 4)$ in both cases and the later draws agree, all records from $t_1$ on are the same, but the two paths differ before $t_1$. The initial record was added on this page and is not attributed to the source.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 1 (definition of the countdown process, Proposition 1.1), <https://doi.org/10.48550/arXiv.0911.3462>.
