# Convergence of public beliefs in social learning with two states

Let $\theta$ be a random variable with values in $\{0, 1\}$ on a probability space, the state, and let $x_1, x_2, \dots$ be random variables on the same space with values in measurable spaces. In social learning, $x_n$ is the action of the $n$-th agent, which everyone observes; nothing is assumed here on how the actions are chosen. Let $\mathcal F_0$ be the trivial σ-field, let $\mathcal F_n = \sigma(x_1, \dots, x_n)$ for $n \ge 1$, and let $\mathcal F_\infty = \sigma(x_1, x_2, \dots)$. The *public belief* after $n$ actions is

$$q_n = P(\theta = 1 \mid \mathcal F_n), \qquad n \ge 0,$$

a version of the conditional probability with values in $[0, 1]$.

Then $(q_n)_{n \ge 0}$ is a martingale with respect to $(\mathcal F_n)_{n \ge 0}$, and $q_n$ converges almost surely and in $L^1$ to $q_\infty = P(\theta = 1 \mid \mathcal F_\infty)$. Moreover, the limit is almost surely not certainty of the wrong state:

$$P(\theta = 1, \ q_\infty = 0) = 0 \qquad \text{and} \qquad P(\theta = 0, \ q_\infty = 1) = 0.$$

## Expansion

The martingale property is the tower property for the indicator of $\{\theta = 1\}$, and the convergence is Lévy's upward theorem. For the last claim, the event $\{q_\infty = 0\}$ belongs to $\mathcal F_\infty$, so the probability of $\{\theta = 1, q_\infty = 0\}$ is $E[q_\infty \mathbf{1}_{\{q_\infty = 0\}}]$, which is $0$. The other case is the same with $1 - q_\infty$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Smith and Sørensen for the convergence of public beliefs, there possibly in the form of likelihood ratios, and for the exclusion of a limit that is certain of the wrong state, compare the statement with it and give the place.

## Depends on

- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Tower property of conditional expectation](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Lévy's upward theorem](../../../Probability/martingales/levy-s-upward-theorem/levy-upward-theorem.md)

## Sources

- L. Smith and P. Sørensen, *Pathological outcomes of observational learning*, Econometrica 68 (2000), 371–398 (not read; unverified).
