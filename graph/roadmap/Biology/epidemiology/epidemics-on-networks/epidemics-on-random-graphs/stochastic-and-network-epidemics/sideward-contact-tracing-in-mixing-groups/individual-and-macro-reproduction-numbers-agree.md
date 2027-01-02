# Individual and macro reproduction numbers agree

In an SIR epidemic that spreads at mixing events, with sideward contact tracing, two reproduction numbers can be defined. One counts the offspring of single infectives in the sibling-dependent branching process, and the other counts the offspring of sibling groups as macro-individuals. This page compares the two.

**Model (SIR epidemic with mixing groups).** In a population of size $n$, mixing events occur at rate $n\beta$; each gathers $C^{(n)}$ individuals chosen uniformly at random, with $C^{(n)} \to C$ in distribution, $P(C = c) = p_C(c)$ for $c \ge 2$, and finite mean $\mu_C$. In an event of size $c$ each infective infects each susceptible present independently with probability $\pi_c$. Infectives recover at rate $\gamma$ and are diagnosed (and isolated) at rate $\delta$. **Sideward tracing:** when an individual is diagnosed, the event at which they were infected is detected, and each other individual infected at that same event is traced independently with probability $p \in [0,1]$ and removed if still infectious (the infector and the index case's own infectees are not traced). This page also assumes that $E[C^{(n)}] \to \mu_C$.

**Early-phase approximation.** As $n \to \infty$ with a fixed number $m$ of initial infectives, an infective joins mixing events at rate $\beta\mu_C$, the size of such an event is size-biased, $P(\tilde C = c) = c\,p_C(c)/\mu_C$, and the number infected at it is $\tilde Z \sim \mathrm{MixBin}(\tilde C - 1, \pi_{\tilde C})$. The rate and the size-biased law need $E[C^{(n)}] \to \mu_C$: at population size $n$ they are $\beta E[C^{(n)}]$ and $c\,P(C^{(n)} = c)/E[C^{(n)}]$, and convergence in distribution alone does not make the means converge. With tracing, individuals infected at the same event (a *sibling group*) have dependent lifetimes, so the infective process is a branching process with sibling dependence.

**Sibling-group (macro) process.** The number $Y(t)$ of still-infectious members of a sibling group, $Y(0) \sim \tilde Z$, is a Markov jump process absorbed at $0$ with rates, for $i \ge 1$,

$$q_{i,i-1} = i\gamma + i\delta(1-p)^{i-1}, \qquad q_{i,j} = i\delta\binom{i-1}{i-j-1}(1-p)^{j}p^{\,i-j-1}\quad (0 \le j \le i-2).$$

Sibling groups are independent and form a Crump–Mode–Jagers process $\mathcal M$ in which a group of current size $Y(t)$ produces new groups at rate $\beta\mu_C Y(t)$. Write $Y_0 = Y(0)$ for the initial size of a sibling group and $H$ for the number of sibling groups that one sibling group produces. The macro reproduction number $R_e = E[H]$ is the mean number of sibling groups produced by one sibling group.

**Proposition.** Assume $0 < E[\tilde Z] < \infty$. If $G_{CT}$ is the number of mixing events a typical infective (in the traced process) attends while infectious, the individual reproduction number $R_e^{(ind)} = E[G_{CT}]\,E[\tilde Z]$ equals $R_e$.

Here a typical infective is a uniformly chosen initial member of a sibling group whose initial size $\tilde Y_0$ is size-biased: $P(\tilde Y_0 = i) = i\,P(Y_0 = i)/E[Y_0]$ for $i \ge 1$. The assumption is this page's own, and this law needs it: $E[Y_0] = E[\tilde Z] = E[C(C-1)\pi_C]/\mu_C$ can be infinite although $\mu_C$ is finite (take $\pi_c = 1$ and $p_C(c)$ proportional to $c^{-3}$), and it is zero if no mixing event ever infects anyone.

## Proof sketch

Each event that a member of a sibling group attends while infectious starts one new group, so the members of a group together attend $H$ events. By symmetry each of its $i$ initial members attends the same number on average, hence $i\,E[G_{CT} \mid \tilde Y_0 = i] = E[H \mid Y_0 = i]$ for $i \ge 1$. A group with $Y_0 = 0$ produces no groups, so

$$E[G_{CT}] = \sum_{i \ge 1} \frac{i\,P(Y_0 = i)}{E[Y_0]} \cdot \frac{E[H \mid Y_0 = i]}{i} = \frac{E[H]}{E[\tilde Z]}.$$

Multiplying by $E[\tilde Z]$ gives $R_e^{(ind)} = E[H] = R_e$.

## Sources

- Dongni Zhang and Martina Favero, "Sideward Contact Tracing in an Epidemic Model with Mixing Groups", *Methodology and Computing in Applied Probability* 27 (2025), 33, <https://doi.org/10.1007/s11009-025-10160-y>. Preprint version: arXiv:2407.11622 (2024), Section 2 (model), Section 3 (early epidemic approximation), Section 4 (macro branching process), Proposition 5.2, <https://doi.org/10.48550/arXiv.2407.11622>.
