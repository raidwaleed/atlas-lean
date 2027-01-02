# Order preservation and nested convex hulls in one-dimensional Hegselmann–Krause dynamics

Let $n \ge 1$ and $\varepsilon > 0$, and let $(x(t))_{t \ge 0}$, with $x(t) = (x_1(t), \dots, x_n(t)) \in \mathbb{R}^n$, be any trajectory of the $n$-agent [synchronous Hegselmann–Krause model](hegselmann-krause-opinion.md) in $\mathbb{R}$ (opinions of dimension $d = 1$) with confidence radius $\varepsilon$, at integer times $t$. Thus $x_i(t + 1)$ is the mean of the opinions $x_j(t)$ over the agents $j$ in $N_i(t) = \{j : |x_j(t) - x_i(t)| \le \varepsilon\}$, and $i \in N_i(t)$.

1. (**Convex-hull nesting.**) For every $t \ge 0$,

    $$
    \operatorname{conv}\bigl\{x_1(t + 1), \dots, x_n(t + 1)\bigr\} \subseteq \operatorname{conv}\bigl\{x_1(t), \dots, x_n(t)\bigr\}.
    $$

2. (**Permanent separation of distant components.**) Let $t \ge 0$, and let $\{1, \dots, n\} = C_1 \sqcup C_2$ be a partition into two nonempty sets whose convex hulls $K_1(t) = \operatorname{conv}\{x_i(t) : i \in C_1\}$ and $K_2(t) = \operatorname{conv}\{x_j(t) : j \in C_2\}$ satisfy $\operatorname{dist}(K_1(t), K_2(t)) > \varepsilon$, where the distance is the infimum of $|a - b|$ over $a \in K_1(t)$ and $b \in K_2(t)$ (for instance, $\max_{i \in C_1} x_i(t) + \varepsilon < \min_{j \in C_2} x_j(t)$). Then for every $s \ge t$, $k \in \{1, 2\}$ and $i \in C_k$, the set $N_i(s)$ is contained in $C_k$, and $x_i(s + 1)$ is the mean of the opinions $x_j(s)$ over the agents $j \in C_k$ with $|x_j(s) - x_i(s)| \le \varepsilon$.
3. (**Order preservation.**) If $x_i(t) \le x_j(t)$ at a time $t \ge 0$, then $x_i(s) \le x_j(s)$ for all $s \ge t$.

## Proof sketch

Each updated point $x_i(t + 1)$ is a convex combination of $\{x_j(t) : j \in N_i(t)\}$, which gives convex-hull nesting. For the separation, induction on $s \ge t$ shows that the opinions at time $s$ of the agents of $C_1$ lie in $K_1(t)$ and those of the agents of $C_2$ in $K_2(t)$, so that no agent has a neighbor in the other set.

For the order, it suffices to treat one step. Assume $x_i(t) \le x_j(t)$ and partition $N_i(t) \cup N_j(t)$ into $L = N_i(t) \setminus N_j(t)$, $M = N_i(t) \cap N_j(t)$, and $R = N_j(t) \setminus N_i(t)$. Every $a \in L$ satisfies $x_a(t) \lt x_j(t) - \varepsilon$ and $x_a(t) \le x_i(t) + \varepsilon$, every $b \in M$ has $x_b(t)$ in $[x_j(t) - \varepsilon, x_i(t) + \varepsilon]$, and every $c \in R$ satisfies $x_c(t) > x_i(t) + \varepsilon$. So $x_a(t) \lt x_b(t) \lt x_c(t)$ and $x_a(t) \lt x_c(t)$ for all $a \in L$, $b \in M$ and $c \in R$. Here $x_i(t + 1)$ averages over $L \cup M$ and $x_j(t + 1)$ averages over $M \cup R$. If $M$ is not empty, the mean over $M$ lies between the two. If $M$ is empty, every value over $L$ is below every value over $R$. In both cases $x_i(t + 1) \le x_j(t + 1)$.

The proof uses [Hegselmann–Krause bounded-confidence opinion model](hegselmann-krause-opinion.md).

## Sources

- J. Lorenz, ["A stabilization theorem for dynamics of continuous opinions"](https://doi.org/10.1016/j.physa.2005.02.086), *Physica A* 355 (2005), no. 1, 217–223, Section 2.
- V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, ["On Krause's multi-agent consensus model with state-dependent connectivity"](https://doi.org/10.1109/TAC.2009.2024564), *IEEE Transactions on Automatic Control* 54 (2009), no. 11, 2586–2597, Propositions 1 and 2 (one-dimensional permanent separation of distant components).
