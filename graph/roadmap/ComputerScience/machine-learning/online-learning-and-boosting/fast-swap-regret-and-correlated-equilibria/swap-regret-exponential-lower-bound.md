# Lower bounds for swap regret against an oblivious adversary

Let $N,T\ge1$ be integers. An oblivious adversary draws a table of reward vectors $u_1,\dots,u_T\in[0,1]^N$ from a probability law before play, and the losses are $\ell_t=\mathbf 1-u_t$. In round $t$ the learner chooses a probability distribution $p_t$ on the $N$ actions as a measurable function of the earlier loss vectors $\ell_1,\dots,\ell_{t-1}$ and of a random seed, with any law, that is independent of the table. The cumulative distributional [swap regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/swap-regret.md) is

$$
\mathrm{Reg}_T = \max_{\phi : [N] \to [N]} \sum_{t=1}^T \sum_{a} p_t(a)\big(\ell_t(a) - \ell_t(\phi(a))\big).
$$

The **normalized swap regret** is $\mathrm{Reg}_T/T$. In particular, the rewards $u_t$ have the same swap regret as the losses, since $\ell_t(a)-\ell_t(b)=u_t(b)-u_t(a)$ for all actions $a$ and $b$.

Logarithms are natural, and expectations are over the table and the seed. In both parts one law of the table works for all learners.

1. There are absolute constants $c,c'>0$ such that for all $N,T\ge1$ and $\varepsilon\in(0,1)$ with

    $$
    T \le c\cdot\min\Big\{ \exp\big(c'\varepsilon^{-1/6}\big),\; \frac{N}{(\log N)^{12}\,\varepsilon^2} \Big\}
    $$

    there is an adversary with $\sum_a u_t(a)\le1$ almost surely in every round that forces $\mathbb E[\mathrm{Reg}_T]/T\ge\varepsilon$ on every learner. For $N=1$ the quotient is read as $0$, so no $T\ge1$ satisfies the condition.

2. There are an absolute constant $C>0$ and real numbers $\delta_N$ with $\delta_N\to0$ as $N\to\infty$ such that for all sufficiently large $N$ and $T$, with thresholds that do not depend on each other, there is an adversary that forces

    $$
    \mathbb E[\mathrm{Reg}_T]\ge C\min\Big\{\frac{T}{\log T},\;\sqrt{N^{1-\delta_N}\,T}\Big\}
    $$

    on every learner.

For the consequences for $N\ge2$, the bound $\tilde\Omega(\min(1,\sqrt{N/T}))$, the number of rounds that $\varepsilon$-swap regret needs, and part 2 for all $N,T\ge2$, see [Lower bounds for normalized swap regret with at least two actions](normalized-swap-regret-with-at-least-two-actions.md).

## Remarks

In the non-distributional variant of [online learning](treeswap-algorithm.md) the learner must play a sampled action rather than a distribution. The actions can also be the elements of a hypothesis class $F$. This is not part of the formal statement.

The source's claim beyond the statement: the lower bound on the number of rounds for $\varepsilon$-swap regret qualitatively matches the $(\log(N)/\varepsilon^2)^{O(1/\varepsilon)}$ upper bounds. This is not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

For part 1, the adversary uses a complete binary tree of depth $D$ with two actions $a_v, \dot a_v$ at every node and splits time into $2^D$ batches, one per leaf in depth-first order. During the batch of a leaf, only the actions on its root-to-leaf path are rewarded: an internal node at depth $d$ gives reward $d/(2D)$ to $a_v$ while the leaf lies to its left and, once the leaf lies to its right, to $a_v$ or $\dot a_v$ according to a fair coin drawn in advance, and the leaf rewards one of its two actions by a fresh fair coin each round. All coins are drawn before play, so the adversary is oblivious; every reward vector has the same $\ell_1$ norm, and rescaling makes it at most $1$. With $D = \log_2\min\{T, (N+2)/4\}$, rounded down, and batches of size about $T/2^D$, the analysis shows that every learner incurs expected swap regret $\tilde\Omega(\min\{1, \sqrt{N/T}\})$ on this distribution; the coins hide which action of each node will carry the reward later, and the swap function exploits the resulting misallocation separately at each depth. Part 2 is a separate construction of Peng and Rubinstein.

## Sources

- Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich, "From External to Swap Regret 2.0: An Efficient Reduction for Large Action Spaces", STOC (2024), arXiv:2310.19786, Corollary 4.2 and Theorem 1.7.
- B. Peng, A. Rubinstein, "Fast Swap Regret Minimization and Applications to Approximate Correlated Equilibria", STOC (2024), arXiv:2310.19647, Theorem 1.2.
