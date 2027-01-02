# Strict equilibria of Lewis signaling games with equally many states, signals and acts

Let $n \ge 1$. A state $s \in \{1, \dots, n\}$ is drawn with probability $p_s > 0$, where $p_1 + \dots + p_n = 1$. A sender sees the state and sends one of $n$ signals; a receiver sees the signal but not the state and chooses one of $n$ acts. Both players receive $1$ if the act has the same number as the state, and $0$ otherwise.

A strategy of the sender is a real $n \times n$ matrix $P$ with nonnegative entries and row sums $1$, where $P_{sm}$ is the probability of the signal $m$ in the state $s$. A strategy of the receiver is a real $n \times n$ matrix $R$ with nonnegative entries and row sums $1$, where $R_{ma}$ is the probability of the act $a$ after the signal $m$. The expected payoff of each player is

$$\pi(P, R) = \sum_{s=1}^{n} p_s \sum_{m=1}^{n} P_{sm} R_{ms}.$$

The pair $(P, R)$ is a *strict equilibrium* if $\pi(P', R) < \pi(P, R)$ for every strategy $P' \ne P$ of the sender and $\pi(P, R') < \pi(P, R)$ for every strategy $R' \ne R$ of the receiver.

The pair $(P, R)$ is a strict equilibrium if and only if $P$ is a permutation matrix and $R$ is its transpose. In particular, there are exactly $n!$ strict equilibria, and each of them has the expected payoff $1$, the largest possible one.

## Expansion

In a strict equilibrium both strategies are pure, because a mixed best reply is never the only one. If some signal were never sent, the receiver could change the act after it without loss, provided that there are at least two acts. So the sender uses all $n$ signals in the $n$ states, one for each state, and the receiver's only best reply is to undo this permutation. Conversely, against a permutation matrix a strategy of the other player has the payoff $1$ only if it is the transpose, since every state has positive probability. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Wärneryd and in the article of Huttegger for the strict equilibria of signaling games with as many signals as states and acts, compare the statement and the prior probabilities with it and give the place.

## Depends on

- [Signaling Game](../../extensive-form-repeated-and-bayesian-games/signaling-game.md)

## Proof depends on

None.

## Sources

- D. Lewis, *Convention: A Philosophical Study*, Harvard University Press, 1969 (not read; unverified).
- K. Wärneryd, *Cheap talk, coordination, and evolutionary stability*, Games and Economic Behavior 5 (1993), 532–546 (not read; unverified).
- S. M. Huttegger, *Evolution and the explanation of meaning*, Philosophy of Science 74 (2007), 1–27 (not read; unverified).
