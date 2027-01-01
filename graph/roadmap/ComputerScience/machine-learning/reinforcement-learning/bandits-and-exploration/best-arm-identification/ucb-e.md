# UCB-E

Let $K \ge 1$ be a number of arms and let $a$ be a real number, the exploration parameter. For a
[history](../multi-armed-bandits/canonical-bandit-model/history.md) $h$ of finitely many rounds with real rewards and an arm $i$, let $T_i(h)$ be the
[number of rounds](../multi-armed-bandits/canonical-bandit-model/pull-count.md) of $h$ in which arm $i$ is pulled, and let $\hat X_i(h)$ be the mean of the
rewards of these rounds, with $\hat X_i(h) = 0$ if $T_i(h) = 0$. The index of arm $i$ after $h$ is

$$
B_i(h) = \hat X_i(h) + \sqrt{\frac{a}{T_i(h)}} \quad \text{if } T_i(h) \ge 1, \qquad
B_i(h) = +\infty \quad \text{if } T_i(h) = 0,
$$

where the square root of a negative number is read as $0$.

A [policy](../multi-armed-bandits/canonical-bandit-model/policy.md) $\pi$ and a recommendation rule $J$, a function that gives an arm $J(h)$ for every history
$h$, follow **UCB-E** with parameter $a$ if both conditions hold:

1. for every $t \ge 0$ and every history $h$ of $t$ rounds, the arm that $\pi$ pulls in round $t + 1$ after $h$ is, with
   probability $1$, an arm $i$ maximizing $B_i(h)$ over $i \in \{1, \dots, K\}$;
2. for every $n \ge 0$ and every history $h$ of $n$ rounds, the arm $J(h)$ maximizes $\hat X_i(h)$ over
   $i \in \{1, \dots, K\}$.

Any rule among tied arms is allowed, and the pull may choose among them at random. UCB-E run for $n$ rounds recommends
$J_n = J(h)$ for the history $h$ of these $n$ rounds.

## Remarks

The source's claims beyond the definition above. The final choice may also be randomized among empirical maximizers. Under the hypotheses of [Error probability of UCB-E](error-probability-of-ucb-e.md) the same bound holds for the following rule: after each history draw the recommendation from a distribution on the empirical maximizers that depends measurably on the history. Derived here: sampling it with an independent uniform seed gives a measurable selection for each fixed seed; the bound applies to each, and averaging over the seed proves the extension.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, "Best arm identification in multi-armed bandits", in *COLT 2010, the 23rd Conference on Learning Theory*, Haifa, 2010; the version read is the authors' copy, whose pages are used here, <http://sbubeck.com/COLT10_ABM.pdf>: Section 2, the arms, the rewards in $[0, 1]$, the pull counts $T_i(t)$ and the empirical means $\hat X_{i,s}$ (p. 2), and Section 3, Figure 2, UCB-E with its parameter $a > 0$ (p. 4). The source defines the algorithm for any reward laws on $[0, 1]$ (p. 3). The source takes $a > 0$, rewards in $[0, 1]$ and a given number of rounds, and fixes no rule among tied arms; the page takes any real $a$, any real rewards and every history.
