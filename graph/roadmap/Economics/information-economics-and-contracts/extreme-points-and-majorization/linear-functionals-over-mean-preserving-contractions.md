# Linear functionals over mean-preserving contractions

In [majorization](majorizes.md), let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and continuous with $f(0) < f(1)$, with its set of [mean-preserving contractions](mean-preserving-contractions.md) $\mathrm{MPC}(f)$, $c : [0, 1] \to \mathbb{R}$ bounded and measurable, $C(x) = \int_0^x c$, and consider maximizing $\int_0^1 c(x)h(x)\, dx$ over $h \in \mathrm{MPC}(f)$. Then:

1. if $c$ is non-increasing, $f$ is a maximizer;
2. if $c$ is non-decreasing, the step function $g$ equal to $f(0)$ on $[0, \hat x)$ and $f(1)$ on $[\hat x, 1]$, where $\hat x f(0) + (1 - \hat x)f(1) = \int_0^1 f$, is a maximizer;
3. $g \in \mathrm{MPC}(f)$ is a maximizer if and only if there is a Lipschitz concave $\bar C : [0, 1] \to \mathbb{R}$ with $\bar C \le C$, $\int \bar C\, dg = \int C\, dg$ and $\int_0^1 \bar C'(x)g(x)\, dx = \int_0^1 \bar C'(x)f(x)\, dx$, where $dg$ is the Lebesgue–Stieltjes measure on $(0, 1)$ of a non-decreasing representative of $g$, which does not depend on the representative;
4. let $f$ be strictly increasing, $c$ continuous and $g$ an extreme point of $\mathrm{MPC}(f)$, and suppose that the set of $x \in (0, 1)$ with $\int_0^x g < \int_0^x f$ has finitely many connected components, possibly none, and that these can be numbered as $(\underline x_i, \bar x_i)$ with $\bar x_i < \underline x_{i+1}$, so that no two of them share an end point. Let $\underline y_i \le \bar y_i$ be the first and the last point of $(\underline x_i, \bar x_i)$ at which $g$ jumps; $g$ has one or two jumps there, and $\underline y_i = \bar y_i$ if it has one. Then $g$ is a maximizer if and only if $c$ is non-increasing on $[0, 1) \setminus \bigcup_i [\underline x_i, \bar x_i)$,

    $$
    c(\underline y_i)(x - \underline y_i) \le \int_{\underline y_i}^x c(t)\, dt
    $$

    for each $i$ and each $x \in [\underline x_i, \bar x_i]$, and equality holds in this inequality at each $x \in \{\underline x_i, \bar y_i, \bar x_i\}$ other than $0$ and $1$.

## Proof sketch

For a bounded non-decreasing $c$ on an interval $[s_0, 1]$, changed on a countable (null) set to be right-continuous, and integrable $h$, writing $c(x) = c(s_0) + \nu((s_0, x])$ with $\nu$ the Lebesgue–Stieltjes measure of $c$ and exchanging the order of integration (Fubini–Tonelli, Mathlib `MeasureTheory.integral_integral_swap`) gives

$$
\int_{s_0}^1 c(x)h(x)\, dx = c(s_0)\int_{s_0}^1 h(x)\, dx + \int_{(s_0, 1]} \Big(\int_t^1 h(x)\, dx\Big)\, d\nu(t),
$$

and for non-increasing $c$ the same holds with $\nu \le 0$. For 1, every $h \in \mathrm{MPC}(f)$ has the same integral as $f$ and larger tail integrals, so with $\nu \le 0$ the right side is largest at $h = f$. For 2, $\hat x \in [0, 1]$ exists because $\int_0^1 f \in [f(0), f(1)]$; any $h$ with values in $[f(0), f(1)]$ and integral $\int_0^1 f$ has $\int_t^1 h \le \min\{(1 - t)f(1), \int_0^1 f - tf(0)\} = \int_t^1 g$. Applied to $f$ this shows $f \prec g$, so $g \in \mathrm{MPC}(f)$, and with $\nu \ge 0$ the right side is largest at $g$.

For 3 and 4, put $F(x) = \int_0^x f$, $G(x) = \int_0^x g$, $m = f(1) - f(0) > 0$ and $L = \sup |c|$, so $C$ is $L$-Lipschitz. For $g \in \mathrm{MPC}(f)$, $G \le F$ with equality at $0$ and $1$. For $x < 1$, $(1 - x)f(x) \le \int_x^1 f \le \int_x^1 g \le (1 - x)g(1^-)$, so $f(x) \le g(1^-) \le f(1)$, and $g(1^-) = f(1)$ as $f$ is continuous. In the same way $g(0^+) = f(0)$. So $dg$ has mass $m$ on $(0, 1)$, and for every Lipschitz $p : [0, 1] \to \mathbb{R}$

$$
\int_0^1 p'(x)g(x)\, dx = f(1)p(1) - f(0)p(0) - \int p\, dg.
$$

*Item 3, "if".* For $h \in \mathrm{MPC}(f)$ this identity, used for $C$ and for $\bar C$, gives

$$
\int_0^1 c(h - g) = \int C\, dg - \int C\, dh \le \int \bar C\, dg - \int \bar C\, dh = \int_0^1 \bar C'(h - g) \le \int_0^1 \bar C'(f - g) = 0,
$$

the last inequality by item 1 for the right derivative $\bar C'$, which is bounded and non-increasing.

*Item 3, "only if".* For $K > 0$ let $P_K$ be the set of the concave $K$-Lipschitz functions $p$ on $[0, 1]$ with $p(0) = 0$, which is convex and compact for uniform convergence (Arzelà–Ascoli). The positive measures $\rho$ on $[0, 1]$ of mass $m$ form a convex set that is compact and metrizable for weak convergence (Banach–Alaoglu, as $C([0, 1])$ is separable). For $\rho$ in this set and $p \in P_K$ consider $\int C\, d\rho + \int p\, df - \int p\, d\rho$. By Sion's minimax theorem it has a saddle point $(\rho_K, p_K)$. Since $df$ has mass $m$, for fixed $p$ the minimum over $\rho$ is $\int q\, df$ with $q = p + \min(C - p) \le C$. Every concave $K$-Lipschitz $q \le C$ is at most the function that $p = q - q(0)$ gives in this way. So the value $V_K$ at the saddle point is the largest value of $\int q\, df$ over the concave $K$-Lipschitz $q \le C$. For such a $q$ the function $x \mapsto \max_y (q(y) - L|x - y|)$ is concave, $L$-Lipschitz, at least $q$ and at most $C$. Hence for $K \ge L$, $K > 0$, the value $V_K = V$ does not depend on $K$, and it is $\int \bar C\, df$ for some concave $L$-Lipschitz $\bar C \le C$. Moreover

$$
\int C\, d\rho_K + K \max_{p \in P_1} \Big(\int p\, df - \int p\, d\rho_K\Big) = V \qquad (K \ge L,\ K > 0),
$$

so the maximum tends to $0$ as $K \to \infty$. A weak limit $\rho$ of a subsequence of $(\rho_K)$ as $K \to \infty$ satisfies $\int p\, d\rho \ge \int p\, df$ for every concave Lipschitz $p$, and $\int C\, d\rho \le V$. The functions $p(s) = \pm s$ and $p(s) = -\max(x - s, 0)$ show that $h(x) = f(0) + \rho([0, x])$ belongs to $\mathrm{MPC}(f)$. By the limits at $0$ and $1$ above, $\rho$ has no mass at $0$ and $1$, so $dh = \rho$. If $g$ is a maximizer, the identity for $C$ gives $\int C\, dg \le \int C\, dh \le V$. On the other hand $\int C\, dg \ge \int \bar C\, dg \ge \int \bar C\, df = V$, the second inequality by item 1 for $\bar C'$ and the identity for $\bar C$. So equality holds everywhere, and the identity turns $\int \bar C\, dg = \int \bar C\, df$ into the last condition of item 3.

*Item 4, the jumps.* The components $(\underline x_i, \bar x_i)$ form the open set where $G < F$. At an end point $t \in (0, 1)$ of one of them the convex function $G$ touches the differentiable function $F$ from below, so $g$ is continuous at $t$ with value $f(t)$. With the limits at $0$ and $1$ above, $dg$ has mass $f(\bar x_i) - f(\underline x_i) > 0$ on $(\underline x_i, \bar x_i)$. If its support there had three points, take disjoint intervals of positive $dg$-mass around them, with closures in $(\underline x_i, \bar x_i)$. Some non-zero combination of the restrictions of $dg$ to the three intervals has mass $0$ and first moment $0$. Adding it to $dg$ changes $G$ only on a compact subset of $(\underline x_i, \bar x_i)$, where $F - G$ has a positive minimum. So adding and subtracting a small multiple of it writes $g$ as the midpoint of two other elements of $\mathrm{MPC}(f)$. This is impossible for an extreme point. So on $(\underline x_i, \bar x_i)$ the measure $dg$ consists of atoms at $\underline y_i$ and $\bar y_i$. Outside the components $G = F$, and $g = f$ in the interior of this set.

*Item 4, "only if".* Take $\bar C$ from item 3. Integration by parts gives $0 = \int_0^1 \bar C'(g - f) = \int (F - G)\, d\bar C'$, and $d\bar C' \le 0$, so $\bar C$ is affine on each $[\underline x_i, \bar x_i]$. Since $\int (C - \bar C)\, dg = 0$, $\bar C = C$ on the support of $dg$. The support contains $\underline y_i$, $\bar y_i$ and, as $f$ is strictly increasing, the interior of the set where $G = F$. No two components share an end point, so every $\underline x_i \ne 0$ and every $\bar x_i \ne 1$ is a limit of points of that interior, and $\bar C = C$ there too. At $\underline y_i$ the function $C - \bar C \ge 0$ vanishes, so $\bar C$ has slope $c(\underline y_i)$ on $[\underline x_i, \bar x_i]$. This gives the inequality and its equality cases. On the interior of the set where $G = F$, $c = \bar C'$ is non-increasing, and by continuity $c$ is non-increasing on $[0, 1) \setminus \bigcup_i [\underline x_i, \bar x_i)$.

*Item 4, "if".* Let $\bar C(x) = C(\underline y_i) + c(\underline y_i)(x - \underline y_i)$ on each $[\underline x_i, \bar x_i]$ and $\bar C = C$ elsewhere. By the inequality and its equality cases $\bar C$ is Lipschitz and $\bar C \le C$, with equality on the support of $dg$ in $(0, 1)$, so $\int \bar C\, dg = \int C\, dg$. Since $C - \bar C \ge 0$ on $[\underline x_i, \bar x_i]$ vanishes at the end points other than $0$ and $1$, $c(\underline x_i) \ge c(\underline y_i)$ if $\underline x_i \ne 0$ and $c(\underline y_i) \ge c(\bar x_i)$ if $\bar x_i \ne 1$. With the monotonicity of $c$ outside the intervals this shows that $\bar C$ is concave. It is affine where $G < F$, so $\int_0^1 \bar C'(g - f) = \int (F - G)\, d\bar C' = 0$, and item 3 applies.

## Remarks

The source's claims beyond the statement above. The source states its criterion for an extreme point $g$ with finitely many intervals $[\underline x_i, \bar x_i)$, ordered so that $\bar x_i < \underline x_{i+1}$, and subintervals $[\underline y_i, \bar y_i)$ as in [Extreme points of the mean-preserving contractions of a function](extreme-points-of-the-mean-preserving-contractions-of-a-function.md) (Proposition 3, p. 1569). Such an interval may contain points $x$ with $\int_0^x g = \int_0^x f$, which item 4 leaves out. The "if" part holds for these intervals as well: if $f$ is strictly increasing, $c$ is continuous and the conditions of item 4 hold for these intervals and subintervals, then $g$ is a maximizer. The proof of "if" applies, because $g = f$ outside the intervals and $g$ and $f$ have the same integral over each of them.

The proof of item 4 uses that no two components share an end point only in the "only if" part, for the equality cases at $\underline x_i$ and $\bar x_i$.

See [Extreme points of the mean-preserving contractions of a function](extreme-points-of-the-mean-preserving-contractions-of-a-function.md) for the form of the extreme points.

## Depends on

- [Majorization of non-decreasing functions on the unit interval](majorizes.md)
- [The mean-preserving contractions of a non-decreasing function](mean-preserving-contractions.md)

## Proof depends on

- [A saddle point for a semicontinuous payoff](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/sion-s-minimax-theorem/a-saddle-point-for-a-semicontinuous-payoff.md): Sion's minimax theorem, for item 3.
- [Arzelà–Ascoli for sequences](../../../Topology/uniform-spaces/arzela-ascoli-for-sequences.md): the compactness of $P_K$, for item 3.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 3.2.2, problem (9), its cases, Lemma 1 and Proposition 3. The source derives case 2 from the Fan–Lorentz inequality; this page gives a direct argument. Items 3 and 4, whose conditions may differ from those of the source, and their proofs are written for this page.
