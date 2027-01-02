# Macro reproduction number under sideward tracing

This page concerns the early phase of an SIR epidemic that spreads at mixing events, with sideward contact tracing of people infected at the same event as a diagnosed case. It asks for the mean number of new sibling groups that one sibling group of co-infected individuals produces.

**Model (SIR epidemic with mixing groups).** In a population of size $n$, mixing events occur at rate $n\beta$; each gathers $C^{(n)}$ individuals chosen uniformly at random, with $C^{(n)} \to C$ in distribution, $P(C = c) = p_C(c)$ for $c \ge 2$, and finite mean $\mu_C$. In an event of size $c$ each infective infects each susceptible present independently with probability $\pi_c$. Infectives recover at rate $\gamma$ and are diagnosed (and isolated) at rate $\delta$. **Sideward tracing:** when an individual is diagnosed, the event at which they were infected is detected, and each other individual infected at that same event is traced independently with probability $p \in [0,1]$ and removed if still infectious (the infector and the index case's own infectees are not traced). This page also assumes that $E[C^{(n)}] \to \mu_C$, and that $\gamma + \delta > 0$ because the jump probabilities below divide by it.

**Early-phase approximation.** As $n \to \infty$ with a fixed number $m$ of initial infectives, an infective joins mixing events at rate $\beta\mu_C$, the size of such an event is size-biased, $P(\tilde C = c) = c\,p_C(c)/\mu_C$, and the number infected at it is $\tilde Z \sim \mathrm{MixBin}(\tilde C - 1, \pi_{\tilde C})$. The rate and the size-biased law need $E[C^{(n)}] \to \mu_C$: at population size $n$ they are $\beta E[C^{(n)}]$ and $c\,P(C^{(n)} = c)/E[C^{(n)}]$, and convergence in distribution alone does not make the means converge. Without tracing the basic reproduction number is $R_0 = \frac{\beta}{\gamma+\delta}\,E[C(C-1)\pi_C]$. With tracing, individuals infected at the same event (a *sibling group*) have dependent lifetimes, so the infective process is a branching process with sibling dependence.

**Sibling-group (macro) process.** The number $Y(t)$ of still-infectious members of a sibling group, $Y(0) \sim \tilde Z$, is a Markov jump process absorbed at $0$ with rates, for $i \ge 1$,

$$q_{i,i-1} = i\gamma + i\delta(1-p)^{i-1}, \qquad q_{i,j} = i\delta\binom{i-1}{i-j-1}(1-p)^{j}p^{\,i-j-1}\quad (0 \le j \le i-2).$$

Its jump chain has transition probabilities $p_{i,j} = q_{i,j}/(i(\gamma+\delta))$. Let $m_{00} = 0$ and define recursively

$$m_{i0} = 1 + \sum_{j=1}^{i-1} p_{i,j}\, m_{j0}\qquad (i \ge 1),$$

the expected number of jumps to absorption from $i$. Sibling groups are independent and form a Crump–Mode–Jagers process $\mathcal M$ in which a group of current size $Y(t)$ produces new groups at rate $\beta\mu_C Y(t)$.

**Theorem.** The mean number of sibling groups produced by one sibling group is

$$R_e = \frac{\beta}{\gamma+\delta}\sum_{c=2}^{\infty} c\,p_C(c)\sum_{i=1}^{c-1} m_{i0}\binom{c-1}{i}\pi_c^{\,i}(1-\pi_c)^{c-i-1}.$$

When $p = 0$, $m_{i0} = i$ and $R_e = R_0$.

## Proof sketch

While a sibling group has size $i > 0$, its next jump comes after an $\mathrm{Exp}(i(\gamma+\delta))$ time, and until then the group produces new groups at rate $i\beta\mu_C$. The number $X$ produced before that jump is therefore geometric on $\{0, 1, \ldots\}$ with mean $\beta\mu_C/(\gamma+\delta)$. Its law does not depend on $i$, and $X$ is independent of the size that the group jumps to.

Let $N$ be the number of jumps until the group reaches $0$. Given the jump chain, each of its $N$ stays at a positive size produces $\beta\mu_C/(\gamma+\delta)$ new groups on average, so

$$R_e = E[X]\,E[N] = \frac{\beta\mu_C}{\gamma+\delta}\,E[N]$$

(Wald's identity; all terms are nonnegative, so this holds in $[0, \infty]$). Conditioning on the first jump gives the recursion above for $m_{i0} = E[N \mid Y(0) = i]$. Averaging over $Y(0) \sim \tilde Z$ and over the size-biased event size gives

$$E[N] = \sum_{c=2}^{\infty} \frac{c\,p_C(c)}{\mu_C} \sum_{i=1}^{c-1} m_{i0}\binom{c-1}{i}\pi_c^{\,i}(1-\pi_c)^{c-i-1},$$

and with it the formula for $R_e$. When $p = 0$, every jump removes exactly one member, so $m_{i0} = i$. The inner sum is then the binomial mean $(c-1)\pi_c$, and $R_e = \frac{\beta}{\gamma+\delta}\,E[C(C-1)\pi_C] = R_0$.

## Remarks

The source's claims beyond the statement above. Tracing has no effect when all mixing events have size 2, since no one is then traced (Zhang and Favero 2024, Section 2). When the infection probability per event is fixed, the effect of tracing grows with the variance of the event size, so higher-variance event-size distributions make sideward tracing most effective (Zhang and Favero 2024, Section 6, discussion of Figure 6.2).

## Sources

- Dongni Zhang and Martina Favero, "Sideward Contact Tracing in an Epidemic Model with Mixing Groups", *Methodology and Computing in Applied Probability* 27 (2025), 33, <https://doi.org/10.1007/s11009-025-10160-y>. Preprint version: arXiv:2407.11622 (2024), Section 2 (model), Section 3 (early epidemic approximation), Section 4 (macro branching process), Theorem 5.1, Remark 5.3, Section 6, <https://doi.org/10.48550/arXiv.2407.11622>.
