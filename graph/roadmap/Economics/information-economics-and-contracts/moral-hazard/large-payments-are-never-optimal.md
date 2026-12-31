# An upper bound on the payments of an optimal screening mechanism

In the [screening model](screening-moral-hazard/screening-model.md) with $N \ge 1$ outputs $x_1 < \cdots < x_N$, let the type set $\Theta$ be a nonempty topological space carrying a probability measure $\mu$ on its Borel sets, and let the effort space $E$ be a nonempty compact metric space. Assume that output probabilities are bounded away from zero: there is $\underline p > 0$ with $p^\theta_{e,i} \ge \underline p$ for all $\theta \in \Theta$, $e \in E$ and $i$. Let $\Delta x = x_N - x_1$, which is $0$ when $N = 1$.

A [mechanism](screening-moral-hazard/mechanisms-with-limited-liability.md) $(w, e)$ is incentive compatible and has nonnegative payments; it need not depend measurably on the type. Its profit at the type $\theta$ is the [principal's payoff](screening-moral-hazard/principal-payoff.md) $u^\theta_{e(\theta)}(w^\theta)$. A mechanism is called *optimal* when its profit is $\mu$-integrable and its expected profit $\int u^\theta_{e(\theta)}(w^\theta)\, d\mu(\theta)$ is at least that of every mechanism whose profit is $\mu$-integrable.

**Lemma.**

1. There is a map $e_0 : \Theta \to E$ that chooses a least-costly effort for each type, $c^\theta_{e_0(\theta)} \le c^\theta_{e'}$ for all $\theta \in \Theta$ and $e' \in E$, and the zero contract offered to all types with the efforts $e_0(\theta)$ is a mechanism that [offers a single contract](screening-moral-hazard/single-contract-mechanisms.md).
2. Let $e_0$ be any map that chooses a least-costly effort for each type and for which $\theta \mapsto p^\theta_{e_0(\theta),i}$ is measurable for each $i$. Then the zero contract offered to all types with the efforts $e_0(\theta)$ is a mechanism whose profit is $\mu$-integrable. If $(w, e)$ is a mechanism with $\mu$-integrable profit and $w^{\theta_0}_{i_0} > \Delta x / \underline p^{\,2}$ for some type $\theta_0$ and output $i_0$, then its expected profit is strictly smaller than that of the zero-contract mechanism, so $(w, e)$ is not optimal. Every optimal mechanism pays at most $\Delta x / \underline p^{\,2}$ to every type on every output, so it is [bounded](screening-moral-hazard/bounded-mechanisms.md).

## Remarks

The lemma does not say that an optimal mechanism exists. Part 2 assumes that the probabilities under the chosen efforts are measurable; part 1 does not provide this. The costs and the probabilities are continuous in the effort, as in the screening model; the source's Assumption 1 also has them continuous in the effort and the type together, which the lemma does not need. This is not part of the formal statement.

## Proof sketch

For part 1, $e' \mapsto c^\theta_{e'}$ is continuous on the nonempty compact space $E$, so it has a minimizer. Under the zero contract the payoff of a type $\theta$ with effort $e'$ is $-c^\theta_{e'}$ whatever type it reports, so a least-costly effort is a best choice and incentive compatibility holds.

For part 2, let $(w, e)$ be a mechanism with $w^{\theta_0}_{i_0} > \Delta x / \underline p^{\,2}$. The comparison with the zero contract holds type by type: for every type $\theta$,

$$
u^\theta_{e(\theta)}(w^\theta) \ <\ x_1 \ \le\ u^\theta_{e'}(0) \quad \text{for every } e' \in E .
$$

To see this, fix $\theta$ and write $e = e(\theta)$. Incentive compatibility against the contract $w^{\theta_0}$ at the same effort gives

$$
\sum_i p^\theta_{e,i} w^\theta_i \ge \sum_i p^\theta_{e,i} w^{\theta_0}_i \ge \underline p\, w^{\theta_0}_{i_0} > \Delta x / \underline p,
$$

using $w^{\theta_0} \ge 0$. Hence $\max_i w^\theta_i > \Delta x / \underline p$, and since the payments are nonnegative and each probability is at least $\underline p$,

$$
u^\theta_e(w^\theta) = \sum_i p^\theta_{e,i}(x_i - w^\theta_i) \ \le\ x_N - \underline p \max_i w^\theta_i \ <\ x_N - \Delta x = x_1 .
$$

Under the zero contract the principal gets $\sum_i p^\theta_{e',i} x_i \ge x_1$ whatever effort $e'$ is taken. This comparison uses neither the measure $\mu$ nor a choice of efforts.

The profit of the zero-contract mechanism is $\sum_i p^\theta_{e_0(\theta),i} x_i$, which is measurable in $\theta$ and lies between $x_1$ and $x_N$, so it is integrable. It exceeds the profit of $(w, e)$ at every type, so its expectation is strictly larger. The bound on an optimal mechanism follows.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Assumption 1 (measurable type space, continuity in $(e, \theta)$, the bound $\underline p$) and Lemma 1 with its proof in Appendix A (Steps 1 and 2). The argument uses a least-costly effort, $e_0 \in \arg\min_e c^\theta_e$. The measurability of $\theta \mapsto p^\theta_{e_0(\theta),i}$ for each $i$ is an added hypothesis; the source obtains feasibility of the zero contract from its Assumption 1. Read in the published version (open access, CC BY-NC 4.0).
