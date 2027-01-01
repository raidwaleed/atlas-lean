# Regret bounded by variation in utilities for optimistic algorithms

**Setting.** Round $0$ gives an initial play $x^0$ and a first prediction $\ell^0$; the losses $\ell^1, \ell^2, \dots$ are those of the rounds $1, 2, \dots$, in which $x^1, x^2, \dots$ are played. Let $T \ge 0$; a sum over $t = 1, \dots, T$ is $0$ if $T = 0$.

*Optimistic follow-the-regularized-leader.* Let $K$ be a convex set in a real normed space $E$ with norm $\lVert\cdot\rVert$, and let $R : E \to \mathbb{R}$ be $1$-strongly convex on $K$, that is, $R(ax+by) \le aR(x) + bR(y) - \tfrac{ab}{2}\lVert x-y\rVert^2$ for all $x, y \in K$ and $a, b \ge 0$ with $a + b = 1$. Assume that for every continuous linear $c : E \to \mathbb{R}$ the function $c + R$ attains its minimum on $K$. Let $\eta > 0$ and let the losses $\ell^t$ be continuous linear functionals on $E$, with the dual norm $\lVert\cdot\rVert_*$. A [run](../../../../ComputerScience/machine-learning/online-learning-and-boosting/follow-the-leader-and-fictitious-play/is-optimistic-ftrlrun.md) is a sequence $x^0, x^1, \dots$ in $K$ such that $x^0$ minimizes $R$ on $K$ and, for every $t \ge 1$, $x^t$ minimizes $\langle x, \sum_{s=1}^{t-1} \ell^s + \ell^{t-1}\rangle + R(x)/\eta$ on $K$.

*Optimistic Hedge.* Let $\Delta_n$ be the simplex of mixed strategies over $n \ge 1$ actions, and let $\eta > 0$. For losses $\ell^0, \ell^1, \dots \in \mathbb{R}^n$, let $x^0$ be the uniform strategy, $x^1(a) \propto x^0(a)\exp(-\eta\,\ell^0(a))$ and $x^{t+1}(a) \propto x^t(a)\exp\bigl(-\eta\,(2\ell^t(a) - \ell^{t-1}(a))\bigr)$ for $t \ge 1$, where $\propto$ means that the right side is divided by its sum over $a$.

**Theorem.**

1. *General bound.* Let $x^0, x^1, \dots$ be a run of optimistic follow-the-regularized-leader, let $M$ be a real number with $R \le M$ on $K$, and put $\alpha = (M - R(x^0))/\eta$. If $K$ has two different points, then $\alpha > 0$. For every $u \in K$ and every $T$,

    $$
    \sum_{t=1}^T \langle x^t - u, \ell^t\rangle \le \alpha + \eta \sum_{t=1}^T \lVert \ell^t - \ell^{t-1}\rVert_*^2 - \frac{1}{4\eta} \sum_{t=1}^T \lVert x^t - x^{t-1}\rVert^2 .
    $$

2. *Step size.* For $\eta > 0$, $\eta \le 1/(4\eta)$ if and only if $\eta \le 1/2$.
3. *Entropy and optimistic Hedge.* On $\Delta_n$, $n \ge 1$, the function $R(x) = \sum_a x(a)\log x(a)$, with $0\log 0 = 0$, is $1$-strongly convex in $\ell_1$, is at most $0$, and is $-\log n$ at the uniform strategy. For all losses in $\mathbb{R}^n$, optimistic Hedge is a run of optimistic follow-the-regularized-leader on $K = \Delta_n$ with this $R$, the $\ell_1$ norm and the functionals $x \mapsto \langle x, \ell^t\rangle = \sum_a x(a)\ell^t(a)$, and for every $u \in \Delta_n$ and every $T$,

    $$
    \sum_{t=1}^T \langle x^t - u, \ell^t\rangle \le \frac{\log n}{\eta} + \eta \sum_{t=1}^T \lVert \ell^t - \ell^{t-1}\rVert_\infty^2 - \frac{1}{4\eta} \sum_{t=1}^T \lVert x^t - x^{t-1}\rVert_1^2 .
    $$

4. *Tuned step size.* If moreover $n \ge 2$, $T \ge 1$, $\ell^0 = 0$, all losses lie in $[0,1]^n$ and $\eta = \min\{1/2, \sqrt{(\log n)/T}\}$, then the left side is at most $2\sqrt{T\log n} + 2\log n$ for every $u \in \Delta_n$.
5. *RVU property.* Let $n \ge 1$ and $0 < \eta \le 1/2$. There is an [online learning algorithm on the simplex](../simplex-algorithm.md) that plays optimistic Hedge with step size $\eta$ against every loss sequence. Every such algorithm has the [RVU property](../has-rvuproperty.md) with $\beta = \eta$, $\gamma = 1/(4\eta)$ and $\alpha = (\log n)/\eta$ if $n \ge 2$, and, since $\log 1 = 0$, with the same $\beta$ and $\gamma$ and every $\alpha > 0$ if $n = 1$. This means that $\alpha > 0$, that $0 < \beta \le \gamma$, and that against every loss sequence, for every $T$ and every $u \in \Delta_n$,

    $$
    \sum_{t=1}^T \langle x^t - u, \ell^t\rangle \le \alpha + \beta \sum_{t=1}^T \lVert \ell^t - \ell^{t-1}\rVert_\infty^2 - \gamma \sum_{t=1}^T \lVert x^t - x^{t-1}\rVert_1^2 .
    $$

6. *One action.* For $n = 1$, every online learning algorithm on the simplex has $\sum_{t=1}^T \langle x^t - u, \ell^t\rangle = 0$ for the only strategy $u$ and every $T$, and $x^{t+1} = x^t$ for every $t \ge 0$.
7. *Repeated games.* In a finite normal-form game whose players have nonempty action sets and costs in $[0,1]$, let every player use [Optimistic Hedge](optimistic-hedge-in-games.md) with step size $\eta > 0$. For each player, the strategies $x^1, x^2, \dots$ and the loss vectors $\ell^1, \ell^2, \dots$ of that player, with $x^0 = x^1$ uniform and $\ell^0 = 0$, satisfy the updates of optimistic Hedge above, so the conclusions of 3 on optimistic Hedge hold, and the one of 4 under its conditions on $n$, $T$ and $\eta$, with $n$ the number of actions of the player.
8. *A fixed step size does not give vanishing regret.* Let $n = 2$, $\eta > 0$, $\ell^0 = 0$, $\ell^t = (1, 0)$ for odd $t$ and $\ell^t = (0, 1)$ for even $t \ge 2$. Optimistic Hedge puts weight $p = 1/(1 + e^{-\eta})$ on the first action in every odd round after the first, and weight $q = 1/(1 + e^{-2\eta})$ on the second action in every even round $t \ge 2$. With $\kappa = (p + q - 1)/2$, one has $\kappa > 0$, and for each action $b$ and every $T$,

    $$
    \sum_{t=1}^T \langle x^t, \ell^t\rangle - \sum_{t=1}^T \ell^t(b) \ge \kappa T - 1 .
    $$

## Remarks

The source's claims beyond the statement above. On the simplex, the general bound is stated with $\alpha = (\max R - \min R)/\eta$ (Syrgkanis et al., Proposition 7); this is the case $M = \max R$ of the first item. Unlike Definition 3 of Syrgkanis et al., the RVU property here asks for the inequality only: a fixed-step algorithm need not have $o(T)$ regret against every loss sequence.

## Proof sketch

For the general bound, use comparison iterates $g^t$ that minimize the regularized cumulative loss through round $t$, without a prediction. The be-the-leader argument pairs the prediction error with $x^t-g^t$. Duality and strong convexity bound that term by $\eta\lVert\ell^t-\ell^{t-1}\rVert_*^2$; the remaining negative terms control consecutive play through the triangle inequality via $g^{t-1}$. If $u \ne x^0$ lies in $K$, strong convexity gives $R(u) \ge R(x^0) + \tfrac12\lVert u - x^0\rVert^2$, so $\alpha > 0$. For the entropy, see [The entropy is 1-strongly convex on the closed simplex, in convex-combination form](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/strong-convex-on-entropy.md). For the tuned step size, drop the negative term and use that the loss differences have norm at most $1$. For the alternating losses, the two weights $p$ and $q$ on the losing action are greater than $1/2$, so the expected loss exceeds the loss of either fixed action, $\lceil T/2 \rceil$ or $\lfloor T/2 \rfloor$, by at least a positive constant times $T$ minus a constant.

## Sources

- V. Syrgkanis, A. Agarwal, H. Luo, R. E. Schapire, "Fast Convergence of Regularized Learning in Games", NeurIPS 2015, arXiv:1507.00407, Definition 3 and Proposition 7.
- A. Rakhlin, K. Sridharan, "Optimization, Learning, and Games with Predictable Sequences", NeurIPS 2013, arXiv:1311.1869.

The general bound on a set of a normed space, the positivity of $\alpha$, the equivalence for the step size, the constant $\log n$, the case of one action, the tuned bound, the application to repeated games and the example of the alternating losses are derived here.
