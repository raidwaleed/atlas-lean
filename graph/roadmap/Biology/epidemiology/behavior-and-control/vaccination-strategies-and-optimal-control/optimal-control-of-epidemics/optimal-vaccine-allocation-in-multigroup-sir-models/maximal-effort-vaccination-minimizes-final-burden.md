# Maximal vaccination effort in a multigroup SIR model

**Model.** A population of total size $1$ is split into finitely many groups $i$ of sizes $N_i$. In group $i$, $S_i, I_i, R_i$ are the masses of the susceptible unvaccinated people, of the infected people who were unvaccinated when infected, and of those of them who have been removed; $S_i^V, I_i^V, R_i^V$ are the masses of the susceptible vaccinated people, of the infected people who were vaccinated when infected, and of those of them who have been removed. At time $0$ the state is $(S_i^0, I_i^0, 0, 0, 0, 0)$ with $S_i^0, I_i^0 \ge 0$ and $S_i^0 + I_i^0 = N_i$.

Doses are given at rate $U_i(t)$ to group $i$, and $W_i(t) = \int_0^t U_i$ is the number of doses given up to time $t$. They are assigned at random among the members of the group who are not yet vaccinated, so that susceptible people are vaccinated at the rate $U_i S_i/(N_i - W_i)$, which is read as $0$ when $W_i(t) = N_i$. For $t \ge 0$,

$$\dot S_i = -\sum_j (\beta^1_{ij} I_j + \beta^2_{ij} I_j^V) S_i - \frac{U_i S_i}{N_i - W_i},\qquad \dot S_i^V = -\sum_j (\beta^3_{ij} I_j + \beta^4_{ij} I_j^V) S_i^V + \frac{U_i S_i}{N_i - W_i},$$

$$\dot I_i = \sum_j (\beta^1_{ij} I_j + \beta^2_{ij} I_j^V) S_i - \mu^1_i I_i,\quad \dot I_i^V = \sum_j (\beta^3_{ij} I_j + \beta^4_{ij} I_j^V) S_i^V - \mu^2_i I_i^V,\quad \dot R_i = \mu^1_i I_i,\quad \dot R_i^V = \mu^2_i I_i^V .$$

The equations are meant in integrated form, with right sides integrable on every $[0, t]$, and all six masses are nonnegative. Vaccination is locally effective: for all $i, j$,

$$0 \le \beta^4_{ij} \le \beta^2_{ij} \le \beta^1_{ij}, \qquad \beta^4_{ij} \le \beta^3_{ij} \le \beta^1_{ij}, \qquad 0 < \mu^1_i \le \mu^2_i .$$

**Policies.** A *policy* consists of integrable and bounded rates $U_i \ge 0$ on $[0, \infty)$ with $W_i(t) \le N_i$ for every $t \ge 0$, for which the equations have exactly one solution and the limits $R_i(\infty)$, $R_i^V(\infty)$ and $W_i(\infty)$ exist. Let $A(t)$ be the rate at which doses can be given and $B(t)$ the supply up to time $t$. A policy is *feasible* if $\sum_i U_i(t) \le A(t)$ and $\sum_i W_i(t) \le B(t)$ for every $t \ge 0$. For weights $p_i \ge 0$ and $0 \le \kappa_i \le 1$, the final burden is

$$H(U) = \sum_i p_i\big(R_i(\infty) + \kappa_i R_i^V(\infty)\big),$$

and a policy is *optimal* if it is feasible and has the least final burden of all feasible policies.

**Maximal effort.** Assume that $A, B \ge 0$ on $[0, \infty)$ and that $B$ is nondecreasing and differentiable there, with the one-sided derivative at $0$. Let $\chi:[0,\infty)\to\mathbb R$ be bounded on the whole half-line and Lebesgue integrable on each $[0,t]$, and let $X(t)=\int_0^t\chi(s)\,ds$. Assume that for every $t \ge 0$

$$\chi(t) = \begin{cases} A(t) & \text{if } X(t) < B(t), \\ \min(A(t), B'(t)) & \text{if } X(t) \ge B(t). \end{cases}$$

**Theorem.** Suppose that an optimal policy exists.

1. There is an optimal policy with $\sum_i W_i(t) = \min(X(t), 1)$ for every $t \ge 0$.
2. If $\chi$ is continuous at almost every $t \ge 0$, there is an optimal policy with $\sum_i U_i(t) = \chi(t)$ for every $t \ge 0$ with $X(t) < 1$, and $\sum_i U_i(t) = 0$ for every $t \ge 0$ with $X(t) \ge 1$.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

Monotonicity is proved by comparing the two solutions componentwise: with more cumulative vaccination, at every time the counts $I_i + R_i$ of people infected while unvaccinated and the combined "ever infected" counts $I_i + I_i^V + R_i + R_i^V$ are no larger, although at a fixed finite time the better policy can transiently show more infections (people infected at that time) or deaths, which is why intuition alone does not settle the claim. The random-allocation model is what makes cumulative doses, rather than instantaneous rates, the natural control: giving a dose earlier raises $W_i$ from the new time of the dose up to the old one and never lowers it. Optimality of maximal effort then follows by building, from an optimal policy, a full-effort policy whose cumulative doses are at least as large in every group, which by monotonicity is no worse. The result covers both mortality and infection objectives, but leaves open which group should receive the doses.

## Remarks

**People already removed at time $0$.** The theorem also holds without the condition $S_i^0 + I_i^0 = N_i$: for $R_i(0) \ge 0$ and $S_i(0) + I_i(0) + R_i(0) = N_i$, if nobody is vaccinated at time $0$. To see this, let $a_i = (S_i(0) + I_i(0))/N_i$, with $a_i = 1$ if $N_i = 0$. Where $a_i > 0$, divide $S_i, I_i, R_i - R_i(0), S_i^V, I_i^V, R_i^V$ by $a_i$. Where $a_i = 0$, nobody in the group is ever infected; let it start with $S_i^0 = N_i$ instead. Replace all four coefficients $\beta_{ij}$ by $a_j\beta_{ij}$, and $p_i$ by $a_i p_i$. This gives the model above with the same policies, and $H$ changes only by the constant $\sum_i p_i R_i(0)$.

**Supply.** The theorem also holds if $B$ is differentiable but not nondecreasing, provided that $\chi \ge 0$ on $[0, \infty)$. Where $X > B$, the rule gives $B' \ge \chi \ge 0$, so $X \le B$ throughout; and where the total of a feasible policy exceeds $X$, we have $X < B$, so that this total grows at most at the rate $A = \chi$. The condition $A, B \ge 0$ holds whenever some policy is feasible.

**Conditions on policies.** For bounded integrable rates $U_i \ge 0$ with $W_i \le N_i$ the equations always have exactly one solution, and the three limits exist, so these conditions exclude no such policy. For $N_i > 0$ the reason is that $S_i = S_i^0 (1 - W_i/N_i) e^{-\Lambda_i}$, where $\Lambda_i(t)$ is the integral over $[0,t]$ of the factor of $S_i$ in the first sum, so the vaccination term stays bounded when $W_i$ reaches $N_i$. If $N_i = 0$, all masses of the group are $0$.

The source's claims beyond the statement above (not read; unverified).

- **Cost of doses,** for the theorem above. The same holds when a cost $F(W(\infty))$ of the doses used is added to the objective, with vaccination at full effort up to a stopping time $\tau$ and none afterwards. Here a policy that minimizes the sum is assumed to exist. Let $T$ be the total of its final doses. Then there is a minimizer with the same final doses in every group whose cumulative doses have the total $\min(X(t), T)$, and $\tau$ is the first time at which $X$ reaches $T$, or $\infty$.
- **Comparison of two policies.** If two feasible policies satisfy $\int_0^t U_i \le \int_0^t \tilde U_i$ for every group $i$ and all $t \ge 0$, then $H(U) \ge H(\tilde U)$: vaccinating more, sooner, in every group never increases the final weighted burden.
- **Standard model.** The classical model with vaccination term $U_i^* S_i$ is the special case $W_i = N_i(1 - e^{-\int_0^t U_i^*})$.

## Sources

- M. J. Penn, C. A. Donnelly, "Optimality of maximal-effort vaccination", Bulletin of Mathematical Biology (2023), model (1)–(5) and its reduction to the standard model (Eq 4), optimization problem (6), Theorems 1–3 and Propositions 1–2, <https://doi.org/10.1007/s11538-023-01179-8>, PMCID PMC10290047 (not read; unverified).
