# Tempered, importance-weighted acceptance in sequential ABC

**Setting.** Let $\Theta$ and $Y$ be measurable spaces, the parameters and the outputs, and let $\nu$ be an s-finite measure on $\Theta$. The prior and the proposal of iteration $t$ have measurable densities $\pi, g_t : \Theta \to [0, \infty)$ with respect to $\nu$ such that

$$\pi(\theta) = 0 \quad\text{whenever}\quad g_t(\theta) = 0 .$$

The simulator is a Markov kernel from $\Theta$ to $Y$: it gives for each $\theta$ an output $y$ with the law $p(dy \mid \theta)$. Further, $\pi(D \mid y, \theta) \in [0, \infty)$, jointly measurable in $(y, \theta)$, is the noise density evaluated at the data $D$. At the temperature $T_t \ge 1$ the iteration has the unnormalized target density, with respect to $\nu$,

$$\tilde\pi_{\mathrm{ABC}, t}(\theta \mid D) \ =\ \pi(\theta) \int_Y \pi(D \mid y, \theta)^{1/T_t}\, p(dy \mid \theta) . \tag{1}$$

When its integral is positive and finite, (1) divided by this integral is the density of the *tempered distribution*. A noise density that is $0$ everywhere at $D$ gives the integral $0$. Integrals of nonnegative functions may be infinite, and $0 \cdot \infty = 0$.

**Theorem (importance-weighted acceptance).** Let $c_t > 0$ be arbitrary. Let $P$ be the measure $g_t(\theta)\,\nu(d\theta)\,p(dy \mid \theta)\,du$ on $\Theta \times Y \times [0,1]$, and let $\mathbb E$ be the integral with respect to $P$. If $g_t$ has integral $1$ and $p$ is a Markov kernel, then $P$ is a probability measure, and $(\theta, y, u)$ has the law $P$ when one draws $\theta$ from the proposal, simulates $y \sim p(\cdot \mid \theta)$, and draws $u$ uniformly from $[0, 1]$, independently of $(\theta, y)$. Accept if $u \le a_t(y, \theta)$, where

$$a_t(y, \theta) = \min\Big[\Big(\frac{\pi(D \mid y, \theta)}{c_t}\Big)^{1/T_t},\ 1\Big].$$

Give an accepted particle the weight

$$w_t(y, \theta) = \frac{\pi(D \mid y, \theta)^{1/T_t}}{a_t(y, \theta)} \cdot \frac{\pi(\theta)}{g_t(\theta)} ,$$

with $0/0$ read as $0$. Then, for every measurable $B \subseteq \Theta$,

$$\mathbb E\big[w_t(y, \theta)\, \mathbf 1_{\{u \le a_t(y, \theta)\}}\, \mathbf 1_{\{\theta \in B\}}\big] = \int_B \pi(\theta) \int_Y \pi(D \mid y, \theta)^{1/T_t}\, p(dy \mid \theta)\, \nu(d\theta) .$$

If the right-hand side for $B = \Theta$ is positive and finite, then the weighted accepted particles target the tempered distribution: it is their weighted law divided by its total mass. In particular $c_t$ need not bound the noise density.

The densities $\pi$ and $g_t$ need not have integral $1$, and $p$ may be any s-finite kernel from $\Theta$ to $Y$; then $P$ need not have total mass $1$. Both sides may be infinite.

See [Exact approximate Bayesian computation with a stochastic acceptor for measurement noise](stochastic-acceptor-gives-exact-noisy-abc.md) for acceptance without weights.

## Remarks

The following points are not part of the formal statement.

- **The condition on the proposal.** It holds for $g_t = \pi$ and for a proposal density that is positive everywhere. It cannot be dropped: for $\Theta = \{0, 1\}$ with the prior probabilities $\tfrac12, \tfrac12$, the proposal $\theta = 0$ and a constant positive noise density, all accepted particles are at $0$, while the tempered distribution has mass $\tfrac12$ at $1$. Without the condition the theorem holds with $\pi(\theta)\,\mathbf 1_{\{g_t(\theta) > 0\}}$ in place of $\pi(\theta)$.
- **The weights.** Where $\pi(D \mid y, \theta) > 0$ and $g_t(\theta) > 0$, the weight is $\max\{c_t, \pi(D \mid y, \theta)\}^{1/T_t}\, \pi(\theta)/g_t(\theta)$. If $c_t$ is an upper bound of the noise density, this is $\pi(\theta)/g_t(\theta)$ times a constant. Replacing $c_t$ by a smaller positive value raises the acceptance probability where $0 < \pi(D \mid y, \theta) < c_t$ and does not change it elsewhere, and the weights correct the cut of the acceptance probability at $1$. If some value of the noise density is above $c_t$, the weights can vary with the noise density too, which can lower the effective sample size $(\sum w_i)^2 / \sum w_i^2$ of a finite collection of accepted particles with at least one positive weight.
- **Tempering.** For a fixed $c_t$, a higher temperature raises the acceptance probability where $0 < \pi(D \mid y, \theta) < c_t$ and does not change it elsewhere. So if the noise density has only the values $0$ and $c_t$, as for a uniform noise model when $c_t$ is its height, then at every temperature a particle is accepted with probability $1$ where the noise density is $c_t$ and with probability $0$ elsewhere, as in ABC with a uniform kernel, and the tempered distribution, when it exists, does not depend on the temperature.
- **Temperature one.** For $T_t = 1$, a prior density with integral $1$, a Markov kernel $p$ and a positive finite right-hand side for $B = \Theta$, the tempered distribution is the exact posterior of the noisy model.

The source's claims beyond the statement above. The following scheme is credited to Sections 2.5 to 2.7 of the source (not read; unverified). A sequential Monte Carlo scheme runs iterations $t = 1, \dots, n_t$ with temperatures $T_1 > T_2 > \dots > T_{n_t} = 1$. Its first proposal is $g_1 = \pi$, and each later $g_t$ is a mixture of perturbation kernels around the previous weighted population.

- The constant $c_t$ is the largest value of $\pi(D \mid y, \theta)$ seen so far, optionally scaled down when acceptance is too low.
- Suppose that there is a temperature $T$ at which the importance-sampling estimate of the expected acceptance rate

    $$\gamma(T) \approx \frac1N \sum_{i=1}^N \frac{g_t(\theta_i^{(t-1)})}{g_{t-1}(\theta_i^{(t-1)})} \min\Big[\Big(\frac{\pi(D \mid y_i^{(t-1)}, \theta_i^{(t-1)})}{c_t}\Big)^{1/T}, 1\Big]$$

    matches a target rate. Then the next temperature is the minimum of such a $T$ and of $\alpha$ times the present temperature, with $\alpha \in (0, 1)$ (the geometric decay). The estimate uses all $N$ particles of the previous iteration, the rejected ones included.
- If an estimate of the acceptance rate on a calibration sample from the prior matches the target rate at some temperature, such a temperature is the initial one.
- The source is credited here with the following observations on four test models, given by ordinary differential equations and chemical master equations (not read; unverified). The self-tuned sampler needed the fewest simulations, about 2 to 22 times fewer than exact rejection ABC. Fixing $c_t$ at the mode of the noise density would have required up to 20 orders of magnitude more simulations. This mode grows exponentially with the number of data points, while the self-tuned $c_t$ does not. ABC with simulated noise added to the model output gave different posteriors on three of the four models within the same budget.

The following points about this scheme are added here.

- The theorem needs $c_t > 0$, so the largest value seen so far can be used once it is positive.
- A temperature below $1$ is avoided by taking $1$ when the minimum is smaller than $1$. For arbitrary real numbers $S_t$ in place of the matching temperatures, the temperatures with $T_{t+1} = \max\{1, \min\{S_t, \alpha T_t\}\}$ are equal to $1$ from some iteration on; see [Temperatures with geometric decay in sequential ABC](temperatures-with-geometric-decay-in-sequential-abc.md).

## Proof sketch

Given $(\theta, y)$, the particle is accepted with probability $a_t(y, \theta)$. So the left-hand side is the integral of $g_t(\theta)\, a_t(y, \theta)\, w_t(y, \theta)$ over $\theta \in B$ and $y \in Y$. If $a_t(y, \theta) > 0$, then $a_t w_t = \pi(D \mid y, \theta)^{1/T_t}\, \pi(\theta)/g_t(\theta)$. This also holds if $a_t(y, \theta) = 0$, since then $\pi(D \mid y, \theta) = 0$ and both sides are $0$. Multiplying by $g_t(\theta)$ gives $\pi(D \mid y, \theta)^{1/T_t}\, \pi(\theta)$; where $g_t(\theta) = 0$, both are $0$ by the condition on the proposal. Integrating over $y$ and then over $\theta$ gives the right-hand side.

## Sources

- Y. Schälte, J. Hasenauer, "Efficient exact inference for dynamical systems with noisy measurements using sequential approximate Bayesian computation", Bioinformatics 36 (Suppl. 1) (2020), i551–i559, Section 2.5 (Eq. (1)), Section 2.6 (Theorem 2, Eq. (2)) and Section 2.7 (Eq. (3), temperature schemes), <https://doi.org/10.1093/bioinformatics/btaa397> (PMC7355286) (not read; unverified).
