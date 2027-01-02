# Swap regret under bandit feedback against an oblivious adversary

There is an absolute constant $C>0$ with the following property. Let $N\ge1$ be an integer, let $0<\varepsilon<1$, and let $T\ge1$ be an integer with

$$
T \ge N\cdot\Big(\frac{\log N}{\varepsilon}\Big)^{C/\varepsilon},
$$

where $\log$ is the natural logarithm. Then for the [bandit with an oblivious adversary](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/oblivious-adversarial-bandits.md) with $N$ actions there is a randomized policy, which in each round sees only its earlier actions and their losses, such that for every sequence of loss vectors $\ell_1,\dots,\ell_T\in[0,1]^N$ fixed before play the actions $a_1,\dots,a_T$ that it plays satisfy

$$
\mathbb E\left[\frac1T\max_{\phi:[N]\to[N]}\sum_{t=1}^T\bigl(\ell_t(a_t)-\ell_t(\phi(a_t))\bigr)\right]\le\varepsilon .
$$

This is the expected normalized [swap regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/swap-regret.md) of the played actions; the maximum over the maps $\phi$ is taken inside the expectation. The policy may depend on $N$, $\varepsilon$ and $T$.

Hence, for constant $\varepsilon$, $\tilde O(N)$ rounds suffice: for fixed $\varepsilon$ the right-hand side of the condition on $T$ is $N$ times a constant times the power $(\log N)^{C/\varepsilon}$. For $N=1$ it is $0$, and every $T\ge1$ is enough.

## Remarks

Let $N\ge2$. At fixed accuracies covered by the linear full-information round lower bound for sampled swap regret cited in the remarks on the [path mixture lemma](treeswap-path-mixture-lemma.md), the sufficient bandit horizon is within a polylogarithmic factor of that lower bound. For external regret at a fixed accuracy below one, $O(\log N)$ rounds suffice with full information and $\Omega(N)$ are necessary with bandit feedback. This is not part of the formal statement.

In the adversarial bandit setting with $N$ actions, against a fixed sequence of loss vectors in $[0,1]^N$ (an oblivious adversary), where the learner plays an action and observes only its loss, for every $\varepsilon \in (0,1)$ there is an algorithm with expected normalized swap regret (of the played actions) at most $\varepsilon$ after $T \ge N\cdot\big(\log(N)/\varepsilon\big)^{O(1/\varepsilon)}$ rounds. Here one algorithm, which depends only on $N$ and $\varepsilon$, serves every such $T\ge1$. For $N=1$ every policy has regret $0$. For $N=2$ and $\varepsilon\ge\frac12$, playing uniformly at random does, with regret at most $\frac12$. Otherwise let $T_0$ be the least horizon that the condition on $T$ allows for $\varepsilon/2$ in place of $\varepsilon$, and start the policy for $\varepsilon/2$ and $T_0$ rounds anew every $T_0$ rounds. The swap regret is at most the sum over the blocks, and the last block, if unfinished, adds at most $T_0$, which is at most $\varepsilon T/2$ for $T\ge2T_0/\varepsilon$. Since $\log(N)/\varepsilon$ is larger than an absolute constant above $1$ here, $2T_0/\varepsilon$ has the same form with a larger constant in the exponent. This is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

BanditTreeSwap places at every node of the $M$-ary tree a bandit external-regret learner, a multi-sample variant of Exp3: during each of its $M$ rounds it fixes a distribution, and the actions played within the corresponding block are drawn from mixtures that include it. Form per-round importance-weighted estimates using the sampling probabilities of the actual mixtures, then average within each block and bound the variance of that average. Apply the tree argument to the mixed plays. A martingale bound uniform over the $N^N$ remappings adds at most $O(\sqrt{N\log N/T})$ to the expected normalized regret for the sampled actions.

The proof uses [Swap regret of the path mixture is controlled by external regret of the levels](treeswap-path-mixture-lemma.md), [TreeSwap: swap regret from external regret on a tree of restarts](treeswap-algorithm.md) and [Regret of Exp3 for adversarial bandits](../../reinforcement-learning/bandits-and-exploration/multi-armed-bandits/regret-of-exp3-for-adversarial-bandits.md).

## Sources

- Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich, "From External to Swap Regret 2.0: An Efficient Reduction for Large Action Spaces", STOC (2024), arXiv:2310.19786, Theorem 3.12 and Algorithm 4.
