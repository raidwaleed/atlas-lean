# Data-dependent regret bound for AdaGrad-Norm

Let $K$ be a subset of a real inner product space $E$, and let $D > 0$ satisfy $\|x - y\| \le D$ for all $x, y \in K$. Let $\Pi$ be a [Pythagorean projection](online-convex-optimization-and-projected-ogd.md) onto $K$, that is, a map $\Pi : E \to K$ with $\|\Pi(y) - z\| \le \|y - z\|$ for all $y \in E$ and $z \in K$. For each round $t = 0, 1, \ldots$, let the loss $f_t : E \to \mathbb{R}$ and the map $g_t : E \to E$ satisfy

$$
f_t(x) + \langle g_t(x), y - x\rangle \le f_t(y) \qquad (x, y \in K).
$$

[AdaGrad-Norm](../anytime-online-gradient-descent/adagrad-norm-iter.md) with offset $\varepsilon \ge 0$ and scale $\gamma = D/\sqrt2$ starts at a point $x_0 \in K$ and sets

$$
x_{t+1} = \Pi\big(x_t - \eta_t\, g_t(x_t)\big), \qquad \eta_t = \frac{\gamma}{\sqrt{S_t}}, \qquad S_t = \varepsilon + \sum_{s \le t}\|g_s(x_s)\|^2.
$$

If $S_t = 0$, take $\eta_t = 0$; then $x_{t+1} = x_t$. For every $u \in K$ and every integer $T \ge 0$:

1. the regret satisfies

    $$
    \sum_{t \lt T}(f_t(x_t) - f_t(u)) \le \sqrt2\, D\sqrt{\varepsilon + \sum_{t \lt T}\|g_t(x_t)\|^2} - \frac{D}{\sqrt2}\sqrt{\varepsilon};
    $$

2. if $\varepsilon = 0$ and $\|g_t(x)\| \le G$ for every $t$ and every $x \in K$, the regret is at most $\sqrt2\, GD\sqrt{T}$.

## Remarks

AdaGrad-Norm is projected online gradient descent, in the [online convex optimization protocol](online-convex-optimization-and-projected-ogd.md), with the adaptive step $\eta_t = \gamma/\sqrt{S_t}$, where $S_t$ accumulates the observed squared subgradient norms. The method is defined for every scale $\gamma > 0$; the theorem takes $\gamma = D/\sqrt2$.

The step sizes $\eta_t$ are computed from $D$, $\varepsilon$ and the observed subgradients. They use neither a bound $G$ nor the number $T$ of rounds, so item 2 holds without prior knowledge of $G$ or $T$. These remarks are not part of the formal statement.

## Proof sketch

For $T=0$ the first bound is immediate. Let $T\ge 1$. The subgradient inequality gives $f_t(x_t)-f_t(u)\le\langle g_t(x_t),x_t-u\rangle$. On rounds with $S_t>0$, apply the one-round descent inequality to the unprojected step and then use the projection's distance bound to the comparator $u$. On rounds with $S_t=0$, the subgradient is zero and the regret contribution is nonpositive. Sum with the nondecreasing weights $w_t=\sqrt{S_t}/(2\gamma)$. The weighted telescoping bound and the diameter bound show that the regret is at most

$$
\frac{D^2}{2\gamma}\sqrt{S_{T-1}}+\frac{\gamma}{2}\sum_{t \lt T}\frac{\|g_t(x_t)\|^2}{\sqrt{S_t}},
$$

where the summand is zero when $S_t=0$. The square-root telescoping lemma bounds the sum by $2(\sqrt{S_{T-1}}-\sqrt\varepsilon)$, and $\gamma=D/\sqrt2$ minimizes $D^2/(2\gamma)+\gamma$, with minimum $\sqrt2\,D$. This is the first bound. For the second, $\sum_{t \lt T}\|g_t(x_t)\|^2\le TG^2$, since every $x_t$ lies in $K$.

The proof uses [Telescoping lemma $\sum a_t/\sqrt{\varepsilon + \sum_{s \le t} a_s} \le 2(\sqrt{\varepsilon + \sum a_t} - \sqrt{\varepsilon})$](adaptive-square-root-telescoping-lemma.md), [One-round descent inequality for projected gradient steps](../anytime-online-gradient-descent/ogd-descent-step.md) and [Telescoping bound with nondecreasing weights](../anytime-online-gradient-descent/ogd-telescope-le.md).

## Sources

- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019, arXiv:1912.13213v10, §4.2.1, Eqs. (4.3)–(4.4) and Theorem 4.14 (zero offset).
- `Cslib.MachineLearning.AdaGrad.adagradNorm_regret_le` and `Cslib.MachineLearning.AdaGrad.adagradNormIter` in `CSLibExt/MachineLearning/AdaGrad.lean` at `753c9eb2b4d7`, for the offset $\varepsilon$ and the zero-step convention.
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
