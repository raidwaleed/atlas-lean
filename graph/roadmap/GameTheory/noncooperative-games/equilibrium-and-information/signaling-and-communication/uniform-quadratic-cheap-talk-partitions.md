# Equilibrium partitions in uniform–quadratic cheap talk with constant bias

Let $b \ne 0$ be a real number, the bias. A sender observes a state $\theta$, which is uniformly distributed on $[0, 1]$, and sends a message $m \in M = [0, 1]$. A receiver observes $m$ but not $\theta$, and takes an action $a \in \mathbb{R}$. The sender's payoff is $-(a - \theta - b)^2$ and the receiver's payoff is $-(a - \theta)^2$; the message itself has no cost.

A strategy of the sender is a Markov kernel $q$ from $[0, 1]$ to $M$: in the state $\theta$ the message has the law $q(\cdot \mid \theta)$. A strategy of the receiver is a Borel function $\rho : M \to \mathbb{R}$. The pair $(q, \rho)$ is an *equilibrium* if

1. for every $\theta \in [0, 1]$, $q(\cdot \mid \theta)$-almost every message $m$ satisfies $(\rho(m) - \theta - b)^2 \le (\rho(m') - \theta - b)^2$ for all $m' \in M$, and
2. $\rho(m) = E(\theta \mid m)$ almost surely, where $\theta$ is uniform on $[0, 1]$ and $m$ has the conditional law $q(\cdot \mid \theta)$.

For an integer $N \ge 1$ put

$$a_i^N = \frac{i}{N} - 2 b\, i (N - i), \qquad 0 \le i \le N.$$

If $2 N (N - 1) |b| < 1$, then $0 = a_0^N < a_1^N < \dots < a_N^N = 1$, and an equilibrium is said to *have the $N$-partition* if for each $i \in \{1, \dots, N\}$ and every state $\theta$ with $a_{i-1}^N < \theta < a_i^N$ the action $\rho(m)$ is $\tfrac12 (a_{i-1}^N + a_i^N)$ with probability one.

For every equilibrium there is exactly one integer $N \ge 1$ with $2 N (N - 1) |b| < 1$ such that the equilibrium has the $N$-partition. Conversely, for every integer $N \ge 1$ with $2 N (N - 1) |b| < 1$ there is an equilibrium that has the $N$-partition.

## Expansion

In a state $\theta$ the sender picks an available action closest to $\theta + b$, so the action chosen is nondecreasing in $\theta$, and except in countably many states it is unique. Let $A = \rho(m)$ be the action that is taken. By the second condition and the tower property, $E(\theta \mid A) = A$ almost surely, so an action that is taken with positive probability is the mean of $\theta$ given that it is taken. On a set of states of positive measure where each action came from one state only, the action would be equal to the state for almost all of them; two such states at a distance less than $|b|$ then give a contradiction, because one of them would prefer the action of the other. So almost every state lies in an interval of positive length on which the action is constant and equal to the midpoint. For two such intervals with actions $u < v$, the number $\tfrac12 (u + v) - b$ separates the intervals, and this forces $v - u > 2 |b|$. Hence there are finitely many intervals. At the common endpoint $a_i$ of two neighbouring intervals the sender is indifferent, which gives $a_{i+1} - 2 a_i + a_{i-1} = 4 b$, and the formula for $a_i^N$ is the solution with $a_0 = 0$ and $a_N = 1$. For the converse, one message for each interval is enough, with every other message read as one of these. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Crawford and Sobel for the equilibria of the example with a uniform state and quadratic payoffs, compare the statement, the notion of equilibrium and the sign of the bias with it and give the place.

## Depends on

- [A probability law at every input](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)

## Related topics

- [Signaling Game](../../extensive-form-repeated-and-bayesian-games/signaling-game.md), for finitely many sender types


## Sources

- V. P. Crawford and J. Sobel, *Strategic information transmission*, Econometrica 50 (1982), 1431–1451 (not read; unverified).
