# Relations between STAT and VSTAT oracles and their simulation from samples

Let STAT$(\tau)$ answer a query $h : \mathcal{X} \to [0,1]$ with any $v$ satisfying $|v - \mathbb{E}_D[h]| \le \tau$. Then for every $t > 0$ every valid answer of STAT$(1/t)$ is a valid answer of VSTAT$(t)$, and for every $t \ge 1$ every valid answer of VSTAT$(t)$ is a valid answer of STAT$(1/\sqrt{t})$. Hence, for every $t > 0$, lower bounds against STAT$(1/t)$ imply lower bounds against VSTAT$(t)$; and for $t \ge 1$, lower bounds against VSTAT$(t)$ imply lower bounds against STAT$(1/\sqrt{t})$, and upper bounds with STAT$(1/\sqrt t)$ imply upper bounds with VSTAT$(t)$. Moreover, let 1-STAT be the oracle that, given $h : \mathcal{X} \to \{0,1\}$, draws a fresh sample $x \sim D$ and returns $h(x)$. For all integers $t, q > 0$ and every $\delta > 0$ there is an algorithm that, for every input distribution $D$ and every algorithm asking at most $q$ queries to VSTAT, with probability at least $1 - \delta$ gives answers to all of its queries that are valid for VSTAT$(t)$, using $O(qt\log(q/\delta))$ queries to 1-STAT on $D$, that is, $O(t\log(q/\delta))$ fresh samples per query.

## Proof sketch

Since $p(1-p) \le 1/4$, the VSTAT tolerance $\max\{1/t, \sqrt{p(1-p)/t}\}$ is at most $\max\{1/t, 1/(2\sqrt t)\} \le 1/\sqrt{t}$ when $t \ge 1$, and it is at least $1/t$ for every $t > 0$. The restriction $t \ge 1$ is needed: at $t = 1/4$ and $p = 0$ the answer $3$ is within VSTAT's tolerance $4$ but not within STAT's tolerance $2$. For the simulation, a query $h : \mathcal{X} \to [0,1]$ with $p = \mathbb{E}_D[h]$ is turned into Boolean queries $h_\theta(x) = \mathbf{1}[\theta \le h(x)]$ with a fresh uniform $\theta \in [0,1]$ each time, so that each 1-STAT answer is a Bernoulli variable with bias $p$. The deviation of the mean $v$ of $m$ such answers from $p$ is controlled by the [multiplicative Chernoff bound](../../../concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md) (for $p \le 1/2$, and symmetrically otherwise); for any positive integer $m \ge 6t\ln(2q/\delta)$, $m$ answers per query make each answer valid except with probability $\delta/q$. A union bound over the $q$ queries then makes all answers valid with probability at least $1-\delta$, and for $q/\delta \ge 2$ the least such $m$ has the stated order $O(t\log(q/\delta))$.

## Depends on

- [VSTAT oracle](vstat-oracle.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Sources

- V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala, Y. Xiao, "Statistical Algorithms and a Lower Bound for Detecting Planted Cliques", Journal of the ACM 64 (2017), arXiv:1201.1214v6, Definitions 2.3 and 2.4 and Theorem 3.18.
