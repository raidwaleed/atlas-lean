# Random classification noise defeats all convex potential boosters

For every convex potential of the margins that satisfies the conditions below there is a simple, separable distribution for which random label noise moves every minimizer of the population potential to a classifier of accuracy one half. Almost surely the same happens, for all large enough samples, to the minimizers of the empirical potential and to greedy coordinate descent on it.

**Theorem (Long–Servedio).** Let $\phi:\mathbb R\to\mathbb R$ be a convex, nonincreasing, differentiable potential with $\phi'(0)<0$ and $\lim_{z\to\infty}\phi(z)=0$ (for example $e^{-z}$ or $\log(1+e^{-z})$). Then for every noise rate $\eta\in(0,1/2)$ there is a distribution $D$ on $\mathbb R^2\times\{-1,1\}$ with the following properties, for the two real-valued coordinate features $h_1(x)=x_1$ and $h_2(x)=x_2$. Let $(X,\tilde Y)$ be drawn from $D$ with the label flipped independently with probability $\eta$, and let $A_\eta(\alpha)=\mathbb E\,\phi\big(\tilde Y(\alpha_1X_1+\alpha_2X_2)\big)$ be the noisy population potential, $\alpha\in\mathbb R^2$.

1. some halfspace $\{\alpha_1x_1+\alpha_2x_2>0\}$ has error $0$ on the noise-free $D$;
2. $A_\eta$ attains its minimum, and for every minimizer $\alpha$ the classifier $\operatorname{sign}(\alpha_1x_1+\alpha_2x_2)$ has error $1/2$ on the noise-free $D$.

Consequently a boosting algorithm whose coefficient vectors converge to a minimizer of $A_\eta$ that gives no example the score $0$ has limiting error $1/2$ on the noise-free $D$.

**Samples.** Let $D$ be as in the construction of the Expansion, and take one infinite sequence of independent noisy examples. Almost surely the following holds for all sufficiently large $n$, for the empirical potential of the first $n$ examples:

- it attains its minimum, and every minimizer has error $1/2$ on the noise-free $D$;
- greedy coordinate descent from $\alpha=0$, which minimizes the potential exactly along one coordinate in each step and takes the coordinate with the largest decrease, has error $1/2$ on the noise-free $D$ from some step on. Convergence of its coefficients is not claimed.

No sample size fixed in advance is enough for this: with positive probability no label of the sample is flipped, and then the empirical potential of separable data can have no finite minimizer.

## Expansion

Construct a distribution with three types of examples (a large-margin point, puller points and penalizer points) and two base features. Show that with random label noise, the minimizers of the population potential over the two coefficients are driven by the noisy large-margin examples to directions misclassifying half the mass, for every convex potential satisfying the assumptions. For a greedy stagewise algorithm, state the step rule, the stopping rule and the convergence that is used: for a merely convex potential a greedy path need not have a unique limiting direction. A finite-sample version needs a high-probability statement with an explicit sample size.

A concrete choice: let $D$ give the label $1$ to the three points $(1,0)$, $(d,-d)$ and $(d,3d)$, with the masses $\frac14$, $\frac12$ and $\frac14$ and a small $d>0$. The coefficients $\alpha=(1,0)$ classify all three correctly. Put $r(t)=(1-\eta)\phi(t)+\eta\phi(-t)$, $a=\alpha_1$ and $z=d\alpha_2$. Then

$$
4A_\eta(\alpha)=r(a)+2r(da-z)+r(da+3z).
$$

The function $r$ is nonnegative and convex, it tends to infinity on both sides because $\phi$ lies above its tangent at $0$ and $0<\eta<1$, and $r'(0)=(1-2\eta)\phi'(0)<0$. For $d=0$ the sum splits into $r(a)$ and $2r(-z)+r(3z)$. Both have a negative derivative at $0$, so all their minimizers are positive. The points $(a,z)$ at which the sum is at most its value $4r(0)$ at the origin are bounded uniformly in $d\le1$, by the first two terms. By compactness, for small $d$ every minimizer of $A_\eta$ gives the three points scores of the signs $+,-,+$, so the error is the mass $\frac12$ of the second point.

For samples, the frequencies of the three points with and without flipped label converge almost surely to positive limits, so for large $n$ the same bounds and the same signs hold for the empirical potential. The greedy iterates stay in a compact set, and their decreases tend to zero. If a cluster point were not stationary, some coordinate step would give at least a fixed positive decrease from every point near it, which the rule of the largest decrease excludes. So every cluster point is stationary, hence a minimizer by convexity, and the signs are $+,-,+$ from some step on.

## Depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Statistical-query learning implies noise-tolerant PAC learning](../../pac-learning/statistical-query-learning-implies-noise-tolerant-pac-learni.md)

## Proof depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Statistical-query learning implies noise-tolerant PAC learning](../../pac-learning/statistical-query-learning-implies-noise-tolerant-pac-learni.md)

## Sources

- P. M. Long and R. A. Servedio, *Random classification noise defeats all convex potential boosters*, Machine Learning 78(3) (2010), main theorem. <https://doi.org/10.1007/s10994-009-5165-z>
