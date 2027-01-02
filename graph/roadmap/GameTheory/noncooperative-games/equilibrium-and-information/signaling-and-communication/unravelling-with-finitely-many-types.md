# Unravelling in verifiable disclosure with finitely many types

Let $n \ge 1$ and let $t_1 < t_2 < \dots < t_n$ be real numbers, the types. A sender learns the type $t_i$, which is drawn with probability $p_i > 0$, where $p_1 + \dots + p_n = 1$, and then either discloses it or is silent; a false type cannot be disclosed. A receiver sees the disclosed type or the silence and takes an action $a \in \mathbb{R}$. The sender of type $t_i$ has the payoff $u_i(a)$, where each $u_i : \mathbb{R} \to \mathbb{R}$ is strictly increasing. The action of the receiver is the mean of the type under the belief that the receiver holds.

An *equilibrium* consists of probabilities $s_1, \dots, s_n \in [0, 1]$, where $s_i$ is the probability that type $t_i$ is silent, and of a probability vector $\mu = (\mu_1, \dots, \mu_n)$, the belief after silence, with the action $a_0 = \sum_i \mu_i t_i$ after silence and the action $t_i$ after the disclosure of $t_i$, such that

1. if $s_i > 0$ then $u_i(a_0) \ge u_i(t_i)$, and if $s_i < 1$ then $u_i(t_i) \ge u_i(a_0)$, for every $i$;
2. if $S = \sum_j p_j s_j$ is positive, then $\mu_i = p_i s_i / S$ for every $i$.

If $S = 0$, the second condition leaves $\mu$ free.

Then $(s_1, \dots, s_n, \mu)$ is an equilibrium if and only if $s_i = 0$ for every $i \ge 2$ and $\mu_1 = 1$; the probability $s_1 \in [0, 1]$ is arbitrary. In particular, in every equilibrium the receiver's action is equal to the true type with probability one.

## Expansion

Suppose that some type is silent with positive probability, and let $t_k$ be the largest such type. The action after silence is a mean of types that are at most $t_k$, and $t_k$ is willing to be silent, so this action is $t_k$ and no other type is silent. If $k > 1$, the type $t_1$ discloses, although silence would give it the larger action $t_k$. So $k = 1$. If no type is silent, then the type $t_1$ weakly prefers its own action to the action after silence, which is therefore $t_1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Milgrom and of Grossman for the result that all quality is revealed, compare the statement, the set of possible messages and the notion of equilibrium with it and give the place.

## Depends on

- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- P. R. Milgrom, *Good news and bad news: representation theorems and applications*, The Bell Journal of Economics 12 (1981), 380–391 (not read; unverified).
- S. J. Grossman, *The informational role of warranties and private disclosure about product quality*, The Journal of Law and Economics 24 (1981), 461–483 (not read; unverified).
