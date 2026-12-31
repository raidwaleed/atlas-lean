# Rationalizable implementation needs strict Maskin monotonicity

Bergemann, Morris and Tercieux studied implementation in rationalizable strategies under complete information: a strict form of Maskin monotonicity is necessary, and for responsive social choice functions it is also sufficient under a mild no-worst-alternative condition, with no economic assumption.

**Setting.** There are $n\ge 2$ agents, a finite outcome set $A$, lotteries $\Delta(A)$ and a finite set of states $\Theta$ commonly known to the agents; agent $i$ has von Neumann-Morgenstern utility $u_i(\cdot,\theta)$. A social choice function is $f:\Theta\to A$. A mechanism $(M,g)$ with $g:M\to\Delta(A)$ rationalizably implements $f$ if at every $\theta$ the set of rationalizable message profiles is nonempty and each of them yields $f(\theta)$.

- **Strict Maskin monotonicity.** For all $\theta,\theta'$: if for every $i$ and every $y\in\Delta(A)$, $u_i(f(\theta),\theta)>u_i(y,\theta)$ implies $u_i(f(\theta),\theta')\ge u_i(y,\theta')$, then $f(\theta')=f(\theta)$. (With a strict inequality at $\theta'$ too, (b) below would fail. Let all agents rank $a$ over $b$ over $c$ at $\theta$, let $a$ and $b$ tie above $c$ at $\theta'$, and let $f(\theta)=a$, $f(\theta')=b$. Messages that are rationalizable at $\theta$ remain so at $\theta'$, where they yield $a$.)
- **Responsiveness.** $\theta\ne\theta'$ implies $f(\theta)\ne f(\theta')$.
- **No worst alternative.** For every $i$ and $\theta$ there is $y\in\Delta(A)$ with $u_i(f(\theta'),\theta)>u_i(y,\theta)$ for all $\theta'\in\Theta$.

**Theorem (Bergemann, Morris and Tercieux 2011).** (a) Every rationalizably implementable social choice function satisfies strict Maskin monotonicity. (b) If $n\ge 3$ and $f$ is responsive and satisfies strict Maskin monotonicity and no worst alternative, then $f$ is rationalizably implementable.

**Remark.** Consider the version of strict Maskin monotonicity with a strict inequality at $\theta'$ too, that is, with $u_i(f(\theta),\theta')>u_i(y,\theta')$ in the premise. It asks for less, so it is necessary as well, but by the example above it does not suffice in (b). It does suffice if no value $f(\theta)$ is a best lottery for any agent at any state, because the two versions then agree. For suppose that $y$ is strictly worse than $f(\theta)$ for $i$ at $\theta$ and ties with it at $\theta'$. Mix $y$ with a small probability of a lottery that is better than $f(\theta)$ for $i$ at $\theta'$. The mixture is still worse than $f(\theta)$ at $\theta$, but it is better at $\theta'$. So if the premise with $\ge$ holds, there are no such ties, and the premise with $>$ holds too.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Necessity: if the antecedent of strict monotonicity holds but $f(\theta')\ne f(\theta)$, the messages rationalizable at $\theta$ remain best responses at $\theta'$ to the same conjectures over rationalizable messages. A deviation that ties with $f(\theta)$ at $\theta$ against such a conjecture is itself a best response, hence rationalizable, hence also yields $f(\theta)$; every other deviation is strictly worse at $\theta$ and so is no better at $\theta'$. The antecedent alone would not exclude ties that become profitable. Hence the messages stay rationalizable and yield $f(\theta)$ at $\theta'$.
- Sufficiency: agents report states and lottery-valued tests; responsiveness lets the designer read the reported state off the targeted outcome, and strict reversals supplied by strict monotonicity punish rationalizable misreports.
- No worst alternative provides lotteries strictly worse than every outcome of $f$, used to make inconsistent reports never best responses, so iterated deletion leaves only profiles that yield $f(\theta)$.

## Sources

- [Bergemann, Morris and Tercieux, Rationalizable implementation, Journal of Economic Theory 146 (2011), 1253-1274](https://doi.org/10.1016/j.jet.2010.12.011)
