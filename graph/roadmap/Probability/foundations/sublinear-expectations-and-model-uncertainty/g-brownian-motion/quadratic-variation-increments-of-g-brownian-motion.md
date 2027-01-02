# Quadratic variation increments of a one-dimensional G-Brownian motion

Let $B = (B_t)_{t \ge 0}$ be a [one-dimensional G-Brownian motion](one-dimensional-g-brownian-motion.md) on a sublinear expectation space $(\Omega, \mathcal{H}, \mathbb{E})$, with upper variance $\overline{\sigma}^2 = \mathbb{E}[B_1^2]$ and lower variance $\underline{\sigma}^2 = -\mathbb{E}[-B_1^2]$; one has $0 \le \underline{\sigma}^2 \le \overline{\sigma}^2$. Let $\overline{\mathcal{H}}$ be the completion of $\mathcal{H}$ for the seminorm $\|X\| = \mathbb{E}[X^2]^{1/2}$, as in [Itô integral against a one-dimensional G-Brownian motion](ito-integral-against-g-brownian-motion.md). The functional $\mathbb{E}$ and, for each Lipschitz function $\varphi : \mathbb{R} \to \mathbb{R}$, the map $X \mapsto \varphi(X)$ are Lipschitz on $\mathcal{H}$ for this seminorm. They extend uniquely to continuous maps $\overline{\mathcal{H}} \to \mathbb{R}$ and $\overline{\mathcal{H}} \to \overline{\mathcal{H}}$, denoted in the same way.

For $0 \le s < t$ and a partition $\pi : s = t_0 < t_1 < \dots < t_N = t$ let $|\pi| = \max_k (t_{k+1} - t_k)$ and

$$Q_\pi = \sum_{k=0}^{N-1} (B_{t_{k+1}} - B_{t_k})^2 \in \mathcal{H}.$$

As $|\pi| \to 0$, the elements $Q_\pi$ converge in $\overline{\mathcal{H}}$. For $s = 0$ the limit is called the *quadratic variation* of $B$ at time $t$ and is written $\langle B \rangle_t$; put $\langle B \rangle_0 = 0$. For all $0 \le s < t$ the limit is then $\langle B \rangle_t - \langle B \rangle_s$, and for every Lipschitz function $\varphi : \mathbb{R} \to \mathbb{R}$

$$\mathbb{E}\big[\varphi(\langle B \rangle_t - \langle B \rangle_s)\big] = \max\big\{\varphi(v) : \underline{\sigma}^2 (t - s) \le v \le \overline{\sigma}^2 (t - s)\big\}.$$

That is, on Lipschitz test functions the increment has the *maximal distribution* on the interval $[\underline{\sigma}^2 (t - s), \overline{\sigma}^2 (t - s)]$.

## Expansion

For two partitions $\pi$ and $\pi'$ of $[s, t]$ the difference $Q_\pi - Q_{\pi'}$ is $2 \int_0^t \eta_u\,dB_u$ for the simple process $\eta$ on $[0, t)$ with $\eta_u = 0$ for $u < s$ and $\eta_u = B_{\pi'(u)} - B_{\pi(u)}$ for $s \le u < t$, where $\pi(u)$ and $\pi'(u)$ are the last points of $\pi$ and of $\pi'$ that are at most $u$. The second-moment bound gives

$$\mathbb{E}\big[(Q_\pi - Q_{\pi'})^2\big] \le 4\, \overline{\sigma}^4\, (t - s) \max(|\pi|, |\pi'|),$$

and hence the convergence. For the law put $C = \mathbb{E}[B_1^4] + \overline{\sigma}^4$, and let $L$ be a Lipschitz constant of $\varphi$. Let $x$ be the partial sum of $Q_\pi$ up to a point of $\pi$ at time $s + r$, held fixed, and let $Y$ be the next squared increment, over a step of length $\delta$. Its upper mean is $\overline{\sigma}^2 \delta$, its lower mean is $\underline{\sigma}^2 \delta$, and $\mathbb{E}[(Y - m)^2] \le C \delta^2$ for every $m$ between them.

For the upper estimate let $p$ be the point of $[\underline{\sigma}^2 r, \overline{\sigma}^2 r]$ nearest to $x$, and take $m = \overline{\sigma}^2 \delta$ if $x \ge p$ and $m = \underline{\sigma}^2 \delta$ otherwise. Then $\mathbb{E}[2 (x - p)(Y - m)] = 0$ and $p + m$ lies in the interval for $r + \delta$, so the upper expectation of the squared distance grows by at most $C \delta^2$. For the lower estimate let $v$ be a point of the interval $[\underline{\sigma}^2 (t - s), \overline{\sigma}^2 (t - s)]$, $c = v/(t - s)$ and $m = c \delta$. Then $\mathbb{E}[-2 (x - cr)(Y - m)] \ge 0$, since $m$ lies between the two means, so $\mathbb{E}[-(x + Y - c(r + \delta))^2] \ge -(x - cr)^2 - C \delta^2$.

By independence and $\sum \delta^2 \le (t - s)\,|\pi|$ the upper expectation of the squared distance of $Q_\pi$ from the interval is at most $C\,(t - s)\,|\pi|$, and $\mathbb{E}[-(Q_\pi - v)^2] \ge -C\,(t - s)\,|\pi|$ for each $v$ in it. So $\mathbb{E}[\varphi(Q_\pi)]$ differs from the maximum of $\varphi$ on the interval by at most $L\,(C\,(t - s)\,|\pi|)^{1/2}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Peng's lecture notes for the quadratic variation process of G-Brownian motion and the law of its increments, compare the statement with them and give the place.

## Depends on

- [One-dimensional G-Brownian motion](one-dimensional-g-brownian-motion.md)
- [Itô integral against a one-dimensional G-Brownian motion](ito-integral-against-g-brownian-motion.md)
- [Sublinear expectation space](../sublinear-expectation-spaces/sublinear-expectation-space.md)

## Proof depends on

- [Identically distributed random vectors](../sublinear-expectation-spaces/ident-distrib.md)
- [Independence under a sublinear expectation](../sublinear-expectation-spaces/indep-from.md)
- [Cash translatability](../sublinear-expectation-spaces/expectation-const-add.md)

## Sources

- S. Peng, *Nonlinear Expectations and Stochastic Calculus under Uncertainty*, arXiv:1002.4546v1, 2010 (not read; unverified).
