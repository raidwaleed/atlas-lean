# Accuracy and the boundary in a drift-diffusion model

*Choice processes.* A *choice process* is a probability distribution on $\{l, r\} \times [0, \infty)$, the joint law of a chosen alternative ($l$ or $r$) and a decision time. It has *full support* if every nonempty open subset of $\{l, r\} \times [0, \infty)$ has positive probability, where $\{l, r\}$ is discrete.

*The model.* Let $B = (B_t)_{t \ge 0}$ be a standard Brownian motion on a probability space, with almost surely continuous paths. Let $\alpha > 0$ and $\delta \ne 0$ be real numbers; the correct choice is $l$ if $\delta > 0$ and $r$ if $\delta < 0$. The signal is

$$Z_t = \delta t + \alpha \sqrt 2\, B_t.$$

Let the *boundary* $b : [0, \infty) \to \mathbb R$ be a continuous function for which the hitting time

$$\tau = \inf\{t \ge 0 : |Z_t| \ge b(t)\}$$

is finite almost surely. The decision is made at time $\tau$: the choice is $l$ if $Z_\tau = b(\tau)$, and $r$ otherwise; the values given to the choice and the decision time on the event $\tau = \infty$, which has probability zero, do not matter. Let $P(\delta, \alpha, b)$ be the choice process given by the joint law of this choice and $\tau$.

*Assumptions.* The choice process $P(\delta, \alpha, b)$ has full support. The two parts of the law of $\tau$, on the event that $l$ is chosen and on the event that $r$ is chosen, have densities $g_+$ and $g_-$ on $(0, \infty)$: for every Borel set $s \subseteq [0, \infty)$,

$$\Pr(l \text{ is chosen},\ \tau \in s) = \int_{s \cap (0, \infty)} g_+(t)\,dt, \qquad \Pr(r \text{ is chosen},\ \tau \in s) = \int_{s \cap (0, \infty)} g_-(t)\,dt.$$

In particular, $\tau > 0$ almost surely. The functions $g_+$ and $g_-$ are nonnegative and continuous on $(0, \infty)$, and $g_+(t) + g_-(t) > 0$ for every $t > 0$.

*Accuracy.* For $t > 0$, the probability of the correct choice conditional on stopping at time $t$ is

$$p(t) = \begin{cases} \dfrac{g_+(t)}{g_+(t) + g_-(t)} & \text{if } \delta > 0, \\[2ex] \dfrac{g_-(t)}{g_+(t) + g_-(t)} & \text{if } \delta < 0. \end{cases}$$

There is *increasing*, *decreasing* or *constant accuracy* if $p$ is nondecreasing, nonincreasing or constant on $(0, \infty)$, respectively.

**Theorem.** Under these assumptions, $P(\delta, \alpha, b)$ displays

- increasing accuracy if and only if $b$ is nondecreasing on $[0, \infty)$;
- decreasing accuracy if and only if $b$ is nonincreasing on $[0, \infty)$;
- constant accuracy if and only if $b$ is constant on $[0, \infty)$.

See [the decision times of correct and of wrong choices when the boundaries are constant](../../../../Biology/mathematical-neuroscience/part-02/part-04/perceptual-decision-and-predictive-coding/sequential-decision-and-ddm/ddm-equal-conditional-mean-rt-symmetry.md) for the case of a constant boundary.

## Remarks

*The lower boundary.* Under the assumptions, $r$ is chosen exactly when $Z_\tau = -b(\tau)$, up to an event of probability zero. Indeed $b(t) > 0$ for every $t \ge 0$: if $b(t_0) \le 0$, then $\tau \le t_0$ always, and the open set $\{l\} \times (t_0, \infty)$ would have probability zero. Since $Z_0 = 0 < b(0)$ and the paths are continuous almost surely, $|Z_\tau| = b(\tau)$ almost surely, so $Z_\tau$ is $b(\tau)$ or $-b(\tau)$, and these are different numbers. This is not part of the formal statement.

*Representations.* A choice process $P$ is said to have a *DDM representation* $(\delta, \alpha, b)$ if $P = P(\delta, \alpha, b)$. The theorem thus reads the monotonicity of the boundary off the choices and decision times of a process that has such a representation and satisfies the assumptions above. This is not part of the formal statement.

## Proof sketch

1. *Reflection.* The process $-Z$ is a signal with drift $-\delta$ and the same $\alpha$, and it has the same hitting time $\tau$. So for the drift $-\delta$ the density of $\tau$ on the upper boundary is $g_-$.
2. *Change of measure.* The signal has variance $2\alpha^2$ per unit of time, so the likelihood ratio of the drift $\delta$ to the drift $-\delta$, for the path up to $\tau$, is $\exp(\delta Z_\tau/\alpha^2)$. On the upper boundary $Z_\tau = b(\tau)$. With step 1, for almost every $t > 0$, and by continuity for every $t > 0$,

    $$g_+(t) = \exp\Bigl(\frac{\delta\, b(t)}{\alpha^2}\Bigr)\, g_-(t).$$

3. *Odds.* Since $g_+ + g_- > 0$, both densities are positive on $(0, \infty)$. For either sign of $\delta$, the odds of a correct choice at $t$ are $\exp(|\delta|\, b(t)/\alpha^2)$, that is,

    $$p(t) = \frac{1}{1 + \exp(-|\delta|\, b(t)/\alpha^2)}.$$

    This is a strictly increasing function of $b(t)$. So $p$ is nondecreasing, nonincreasing or constant on $(0, \infty)$ if and only if $b$ is, and by continuity of $b$ at $0$ the same holds for $b$ on $[0, \infty)$.

Step 2 can also be motivated by the Gaussian density of $Z_t$. Fix $t > 0$ and $|z| < b(t)$. Conditional on $Z_t = z$, the path on $[0, t]$ is a Brownian bridge whose law does not depend on the drift, so the probability that it has not reached the boundary before $t$ is the same for $\delta$ and $-\delta$. So the densities of $Z_t$ at $z$ on the event $\tau > t$ have, for the two drifts, the ratio

$$\exp\Bigl(-\frac{(z - \delta t)^2}{4\alpha^2 t} + \frac{(z + \delta t)^2}{4\alpha^2 t}\Bigr) = \exp\Bigl(\frac{\delta z}{\alpha^2}\Bigr)$$

wherever they are positive, and this ratio tends to $\exp(\delta\, b(t)/\alpha^2)$ as $z$ increases to $b(t)$. This is a heuristic, not a proof.

The source's proof (Appendix A) uses the density of the stopping time, the Gaussian density of $Z_t$, the reflection symmetry and this property of the bridge, for which it cites Dudley 2002, Prop. 12.3.2, and Revuz-Yor, Ex. 3.16.

## Sources

- D. Fudenberg, P. Strack and T. Strzalecki, "Speed, accuracy, and the optimal timing of choices", *American Economic Review* 108(12) (2018), 3651–3684, <https://doi.org/10.1257/aer.20150742>, Section I.A (choice processes, $p(t)$, Definition 1), Section I.B (equations (1)–(2), footnote 13, Definition 2, Theorem 1). 3654–3656. The source writes the representation as $(\delta, \alpha, b)$ in Definition 2 and as $(\alpha, \delta, b)$ in Theorem 1; the page uses one order. The theorem's intuition in the source, eqs. (3)–(4), has the odds $\exp(\delta b(t)/\alpha^2)$; these are the odds of $l$ against $r$ at $t$, and so the odds of a correct choice when $\delta > 0$.
    - The page assumes that $b$ is continuous and that the two parts of the law of $\tau$ have continuous densities $g_+$ and $g_-$ on $(0, \infty)$ with $g_+ + g_- > 0$.
