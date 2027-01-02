# Threshold and extinction under sideward tracing

This page concerns whether the early phase of an SIR epidemic with mixing events and sideward contact tracing can lead to a major outbreak. It also asks with what probability the approximating branching process with sibling dependence survives.

**Model (SIR epidemic with mixing groups).** In a population of size $n$, mixing events occur at rate $n\beta$; each gathers $C^{(n)}$ individuals chosen uniformly at random, with $C^{(n)} \to C$ in distribution, $P(C = c) = p_C(c)$ for $c \ge 2$, and finite mean $\mu_C$. In an event of size $c$ each infective infects each susceptible present independently with probability $\pi_c$. Infectives recover at rate $\gamma$ and are diagnosed (and isolated) at rate $\delta$. **Sideward tracing:** when an individual is diagnosed, the event at which they were infected is detected, and each other individual infected at that same event is traced independently with probability $p \in [0,1]$ and removed if still infectious (the infector and the index case's own infectees are not traced). This page also assumes that $E[C^{(n)}] \to \mu_C$, and that $\gamma + \delta > 0$ because the jump probabilities below divide by it.

**Early-phase approximation.** As $n \to \infty$ with a fixed number $m$ of initial infectives, an infective joins mixing events at rate $\beta\mu_C$, the size of such an event is size-biased, $P(\tilde C = c) = c\,p_C(c)/\mu_C$, and the number infected at it is $\tilde Z \sim \mathrm{MixBin}(\tilde C - 1, \pi_{\tilde C})$. The rate and the size-biased law need $E[C^{(n)}] \to \mu_C$: at population size $n$ they are $\beta E[C^{(n)}]$ and $c\,P(C^{(n)} = c)/E[C^{(n)}]$, and convergence in distribution alone does not make the means converge. With tracing, individuals infected at the same event (a *sibling group*) have dependent lifetimes, so the infective process is a branching process with sibling dependence.

**Sibling-group (macro) process.** The number $Y(t)$ of still-infectious members of a sibling group, $Y(0) \sim \tilde Z$, is a Markov jump process absorbed at $0$ with rates, for $i \ge 1$,

$$q_{i,i-1} = i\gamma + i\delta(1-p)^{i-1}, \qquad q_{i,j} = i\delta\binom{i-1}{i-j-1}(1-p)^{j}p^{\,i-j-1}\quad (0 \le j \le i-2).$$

Its jump chain has transition probabilities $p_{i,j} = q_{i,j}/(i(\gamma+\delta))$. Sibling groups are independent and form a Crump–Mode–Jagers process $\mathcal M$ in which a group of current size $Y(t)$ produces new groups at rate $\beta\mu_C Y(t)$. The macro reproduction number $R_e$ is the mean number of sibling groups produced by one sibling group.

**Theorem.** Let $f_X(s) = \frac{\gamma+\delta}{\gamma+\delta+\beta\mu_C(1-s)}$ and let $N$ be the absorption time of the jump chain started from $Y(0) \sim \tilde Z$. Let $z_{\mathcal M}$ be the smallest root in $[0,1]$ of $s = E[f_X(s)^N]$. Then the early-epidemic process with $m \ge 1$ initial infectives dies out almost surely if $R_e \le 1$; if $R_e > 1$ it grows without bound with probability $1 - z^m$, where

$$z = \frac{\gamma+\delta}{\gamma+\delta+\beta\mu_C(1 - z_{\mathcal M})} < 1 .$$

Thus a major outbreak has positive probability in the large-population limit if and only if $R_e > 1$.

## Proof sketch

By the [calculation between jumps](macro-reproduction-number-under-sideward-tracing.md), a group of positive size produces a geometric number of new groups before its next jump, with generating function $f_X$, whatever its size and wherever it jumps next. Given the jump chain, these numbers are independent over its $N$ stays at a positive size, so the number of new groups that one group produces has generating function $E[f_X(s)^N]$. The groups form a branching process with this offspring law. Started from one group, it dies out with probability $z_{\mathcal M}$, the smallest root of $s = E[f_X(s)^N]$ in $[0, 1]$.

An initial infective was not infected at any of these events, so it cannot be traced. It stays infectious for an $\mathrm{Exp}(\gamma+\delta)$ time and starts new groups at rate $\beta\mu_C$ meanwhile. The number $J$ of groups that it starts is therefore geometric with parameter $(\gamma+\delta)/(\gamma+\delta+\beta\mu_C)$, and its generating function is again $f_X$. The process started from this infective dies out if and only if it does so from each of the $J$ groups, which has probability $E[z_{\mathcal M}^J] = f_X(z_{\mathcal M}) = z$. The $m$ initial infectives are independent, so the whole process dies out with probability $z^m$.

A group produces no new group with positive probability, so by the extinction criterion for branching processes $z_{\mathcal M} < 1$ if and only if $R_e > 1$. If $\beta > 0$, then $z < 1$ if and only if $z_{\mathcal M} < 1$. If $\beta = 0$, no one else is infected, so $R_e = 0$ and the process dies out.

## Sources

- Dongni Zhang and Martina Favero, "Sideward Contact Tracing in an Epidemic Model with Mixing Groups", *Methodology and Computing in Applied Probability* 27 (2025), 33, <https://doi.org/10.1007/s11009-025-10160-y>. Preprint version: arXiv:2407.11622 (2024), Section 2 (model), Section 3 (early epidemic approximation), Section 4 (macro branching process), Theorem 5.4, <https://doi.org/10.48550/arXiv.2407.11622>.
