# Informational cascades with binary signals and a fair coin at ties

A state $\theta$ is $0$ or $1$ with probability $\tfrac12$ each. Let $\tfrac12 < p < 1$. Agents $n = 1, 2, 3, \dots$ act once each, in this order. Agent $n$ receives a private signal $s_n \in \{0, 1\}$; given $\theta$, the signals are independent and each is equal to $\theta$ with probability $p$. Agent $n$ also observes the actions $x_1, \dots, x_{n-1} \in \{0, 1\}$ of all earlier agents, but not their signals. It then chooses as its action $x_n$ the value of $\theta$ that has the larger conditional probability given $(x_1, \dots, x_{n-1}, s_n)$. If both values have the conditional probability $\tfrac12$, it tosses a fair coin, which is independent of the state, of all signals and of all other coins. All agents know these rules.

Given the actions $x_1, \dots, x_{n-1}$ that have occurred, agent $n$ is *in a cascade on* $x \in \{0, 1\}$ if it chooses $x$ with probability one for each of the two possible values of its signal. If agent $n$ is in a cascade on $x$, then so are all later agents, and all of them choose $x$.

For each of the two values of $\theta$, conditionally on this value:

1. for every integer $k \ge 0$, the probability that agent $2k + 1$ is not in a cascade is $\bigl(p (1 - p)\bigr)^k$, so with probability one some agent is in a cascade;
2. the probability that this cascade is on the true state $\theta$ is

    $$\frac{p (1 + p)}{2 (1 - p + p^2)};$$

3. the probability that it is on the wrong state $1 - \theta$ is

    $$\frac{(1 - p) (2 - p)}{2 (1 - p + p^2)},$$

    which is positive.

## Expansion

The first agent follows its signal. The second agent follows its signal if it agrees with $x_1$, and otherwise tosses the coin. If $x_1 = x_2$, the two actions together are stronger evidence than one opposite signal, so the third agent is in a cascade. An agent in a cascade chooses an action that says nothing about its signal, so the next agent faces the same evidence, and the cascade goes on. If $x_1 \ne x_2$, the two actions have the same probability in both states, and the third agent is in the position of the first one. So the agents come in pairs until the first pair with equal actions. In the state $\theta$, a pair has two different actions with probability $p (1 - p)$, two actions $\theta$ with probability $\tfrac12 p (1 + p)$ and two actions $1 - \theta$ with probability $\tfrac12 (1 - p) (2 - p)$. A geometric series gives the result. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Bikhchandani, Hirshleifer and Welch for the example with binary signals and the probabilities of a correct and of an incorrect cascade, compare the statement and the rule for ties with it and give the place.

## Depends on

- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Normalizing a measure on an event](../../../Probability/foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md), for conditional probabilities

## Proof depends on

None.

## Sources

- S. Bikhchandani, D. Hirshleifer and I. Welch, *A theory of fads, fashion, custom, and cultural change as informational cascades*, Journal of Political Economy 100 (1992), 992–1026 (not read; unverified).
