# A Bayes rule whose maximum risk equals its Bayes risk is minimax, and its prior is least favourable

Let $\Theta$ be a nonempty measurable space of states and $\mathcal{D}$ a nonempty set of decision rules. For every $\delta \in \mathcal{D}$ let $\theta \mapsto R(\theta, \delta)$ be a measurable function from $\Theta$ to $[0, \infty]$, the *risk* of $\delta$. A *prior* is a probability measure $\pi$ on $\Theta$, and

$$
r(\pi, \delta) = \int_{\Theta} R(\theta, \delta) \, \pi(d\theta)
$$

is the average risk of $\delta$ under $\pi$. The following terms are used.

- A rule $\delta_0 \in \mathcal{D}$ is a *Bayes rule* for a prior $\pi$ if $r(\pi, \delta_0) = \inf_{\delta \in \mathcal{D}} r(\pi, \delta)$. This infimum is the *Bayes risk* of $\pi$.
- A rule $\delta_0 \in \mathcal{D}$ is *minimax* if $\sup_{\theta \in \Theta} R(\theta, \delta_0) = \inf_{\delta \in \mathcal{D}} \sup_{\theta \in \Theta} R(\theta, \delta)$.
- A prior $\pi_0$ is *least favourable* if its Bayes risk is at least the Bayes risk of every other prior.

Let $\pi_0$ be a prior and let $\delta_0 \in \mathcal{D}$ be a Bayes rule for $\pi_0$ such that

$$
\sup_{\theta \in \Theta} R(\theta, \delta_0) = r(\pi_0, \delta_0).
$$

Then $\delta_0$ is minimax and $\pi_0$ is least favourable.

## Remarks

The existence of $\pi_0$ and $\delta_0$ is assumed here. For finitely many states, [Wald's minimax theorem for statistical decision problems](../../../../Probability/statistical-decision-theory/admissibility-and-shrinkage/wald-minimax-theorem-for-statistical-decisions.md) gives conditions under which such a pair exists.

## Expansion

An average is at most a supremum. For every rule $\delta$ this gives $\sup_\theta R(\theta, \delta) \ge r(\pi_0, \delta) \ge r(\pi_0, \delta_0)$, and the last number is the supremum of the risk of $\delta_0$. For every prior $\pi$ it gives $\inf_\delta r(\pi, \delta) \le r(\pi, \delta_0) \le \sup_\theta R(\theta, \delta_0) = r(\pi_0, \delta_0)$, which is the Bayes risk of $\pi_0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lehmann and Casella's book for the theorem on Bayes estimators whose maximum risk equals their Bayes risk, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer, 1998 (not read; unverified).
- T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, Academic Press, 1967 (not read; unverified).
