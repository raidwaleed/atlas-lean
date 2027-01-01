# Linear functionals over mean-preserving spreads

In [majorization](majorizes.md), let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous, with its set of [mean-preserving spreads](mean-preserving-spreads.md) $\mathrm{MPS}(f)$, $c : [0, 1] \to \mathbb{R}$ bounded and measurable, and consider maximizing $\int_0^1 c(x)h(x)\, dx$ over $h \in \mathrm{MPS}(f)$. Then:

1. if $c$ is non-decreasing, $f$ is a maximizer;
2. if $c$ is non-increasing, the constant $\mu_f = \int_0^1 f$ is a maximizer;
3. let $C(x) = \int_0^x c$, let $\operatorname{conv} C$ be the largest convex function on $[0, 1]$ below $C$, and let $g$ be an extreme point of $\mathrm{MPS}(f)$ with intervals $[\underline x_i, \bar x_i)$ as in [the extreme points of mean-preserving spreads](extreme-points-of-the-mean-preserving-spreads-of-a-function.md). If $\operatorname{conv} C$ is affine on each $[\underline x_i, \bar x_i)$, and $g$ is almost everywhere equal to a constant on each connected component of the open set $\{x \in (0, 1) : \operatorname{conv} C(x) < C(x)\}$, then $g$ is a maximizer. If $f$ is strictly increasing, the converse holds: a maximizer $g$ of this kind has both properties, and $\operatorname{conv} C = C$ outside the intervals $[\underline x_i, \bar x_i)$.

If no two of the closed intervals $[\underline x_i, \bar x_i]$ have a common point, the second condition in item 3 holds whenever $\operatorname{conv} C = C$ outside the intervals $[\underline x_i, \bar x_i)$. For intervals with a common endpoint this is not so, since $\operatorname{conv} C < C$ is possible at that endpoint.

## Proof sketch

For a bounded non-decreasing $c$ on an interval $[s_0, 1]$, changed on a countable (null) set to be right-continuous, and integrable $h$, writing $c(x) = c(s_0) + \nu((s_0, x])$ with $\nu$ the Lebesgue–Stieltjes measure of $c$ and exchanging the order of integration (Fubini–Tonelli, Mathlib `MeasureTheory.integral_integral_swap`) gives

$$
\int_{s_0}^1 c(x)h(x)\, dx = c(s_0)\int_{s_0}^1 h(x)\, dx + \int_{(s_0, 1]} \Big(\int_t^1 h(x)\, dx\Big)\, d\nu(t),
$$

and for non-increasing $c$ the same holds with $\nu \le 0$. For 1, every $h \in \mathrm{MPS}(f)$ has the same integral as $f$ and smaller tail integrals, so with $\nu \ge 0$ the right side is largest at $h = f$. For 2, a non-decreasing $h$ has $\int_t^1 h \ge (1 - t)\int_0^1 h = \int_t^1 \mu_f$, and with $\nu \le 0$ the right side is largest at the constant $\mu_f$, which lies in $\mathrm{MPS}(f)$.

For 3, take $h \in \mathrm{MPS}(f)$ in its non-decreasing representative that is right-continuous on $(0, 1)$. It takes its values in $[f(0), f(1)]$. The function $C$ is Lipschitz, so $\operatorname{conv} C$ is Lipschitz too and agrees with $C$ at $0$ and at $1$. Write $k$ for its derivative, which exists almost everywhere, is bounded and is almost everywhere equal to a non-decreasing function. Integration by parts, with $C(0) = 0$, gives

$$
\int_0^1 c h\, dx = C(1)h(1^-) - \int_{(0,1)} C\, dh \le C(1)h(1^-) - \int_{(0,1)} \operatorname{conv} C\, dh = \int_0^1 k h\, dx \le \int_0^1 k f\, dx,
$$

where the last step is item 1 for $k$. The first inequality is an equality exactly when $dh$ has no mass on the open set where $\operatorname{conv} C < C$, that is, when $h$ is constant on each of its components.

For $h = g$, the difference $\int_t^1 f - \int_t^1 g$ is $0$ for $t$ outside the intervals and at their endpoints. So the second inequality is an equality if $k$ is almost everywhere constant on each $(\underline x_i, \bar x_i)$, that is, if $\operatorname{conv} C$ is affine there. If $f$ is strictly increasing, this difference is positive for $t \in (\underline x_i, \bar x_i)$, and the second inequality is an equality only in this case. This proves the first claim.

The bound $\int_0^1 k f\, dx$ is attained: take the extreme point whose intervals are the components of $\{\operatorname{conv} C < C\}$, with their left endpoints added; on each of them $\operatorname{conv} C$ is affine. So a maximizer $g$ gives equality in both steps, which proves that it has both properties if $f$ is strictly increasing. In this case $g$ also takes different values on different intervals and is strictly increasing outside them. So a component, on which $g$ is constant, lies in one interval, and $\operatorname{conv} C = C$ outside the intervals, at $0$ and $1$ too.

For the remark after item 3, let $(a, b)$ be a component. It is covered by the intervals, and the sets $[\underline x_i, \bar x_i] \cap (a, b)$ are disjoint and closed in $(a, b)$. An open interval is not the union of countably many disjoint closed nonempty sets, unless there is only one. So $(a, b)$ lies in one interval, where $g$ is constant.

## Depends on

- [Majorization of non-decreasing functions on the unit interval](majorizes.md)
- [The mean-preserving spreads of a non-decreasing function](mean-preserving-spreads.md)
- [Extreme points of the mean-preserving spreads of a function](extreme-points-of-the-mean-preserving-spreads-of-a-function.md)

## Proof depends on

None.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 3.2.1, problem (8), its three cases and Proposition 2. The source derives cases 1 and 2 from the Fan–Lorentz inequality; this page gives a direct argument. The second condition of item 3, the remark after item 3 and the proof of item 3 are derived here.
