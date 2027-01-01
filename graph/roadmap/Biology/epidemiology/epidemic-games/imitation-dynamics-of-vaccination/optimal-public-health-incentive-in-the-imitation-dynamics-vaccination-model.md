# Optimal public-health incentive in the imitation-dynamics vaccination model

**Model.** Let $S, I, R$ be the susceptible, infected and recovered fractions of a population facing an outbreak with transmission rate $\beta$ and recovery rate $\gamma$, and let $x \in (0, 1)$ be the fraction of individuals who adopt the vaccinating strategy; susceptibles are vaccinated at per-capita rate $x$. A vaccinator's perceived payoff is $-r_v$ (perceived risk of vaccine morbidity) and a non-vaccinator's is $-r_i m I$ (infection morbidity risk $r_i$ times a sensitivity $m$ to current prevalence). Individuals sample others at rate $k$ and imitate strategies with higher payoff, which gives replicator (imitation) dynamics. A public-health effort $u(t) \in [0, u_{\max}]$ (campaigns, risk communication) raises the payoff of vaccinating by $f(u)$, with $f$ increasing and $f(0) = 0$:

$$\dot S = -\beta S I - xS, \qquad \dot I = \beta S I - \gamma I, \qquad \dot x = k\, x(1-x)\bigl(-r_v + r_i m I + f(u)\bigr),$$

with positive $\beta, \gamma, k, r_v, r_i, m, u_{\max}$ and recovered and vaccinated individuals removed from
transmission ($R$ does not feed back). The horizon $T > 0$ and the initial state are given, with
$S(0), I(0) \ge 0$ and $x(0) \in (0, 1)$; then $x(t) \in (0, 1)$ for every $t$.
The planner maximizes

$$J(u) = \int_0^T \bigl[-c_I\, \beta S I - \eta\, u\bigr]\, dt$$

(cost $c_I \ge 0$ per new infection, cost $\eta > 0$ per unit effort) over measurable $u$ with values in $[0, u_{\max}]$.

**Theorem.** If $f$ is continuous, increasing and concave on $[0, u_{\max}]$ (for example $f(u) = \xi u$, $\xi\sqrt u$ or $\xi u/(b + cu)$ with $\xi, b, c > 0$), an optimal control $u^*$ exists. Along any optimal trajectory, let the adjoint variables $\lambda_S, \lambda_I, \lambda_x$ solve $\dot\lambda_j = -\partial H/\partial j$ with $\lambda_j(T) = 0$ for the Hamiltonian

$$H = -c_I\beta S I - \eta u + \lambda_S(-\beta S I - xS) + \lambda_I(\beta S I - \gamma I) + \lambda_x\, k x(1-x)\bigl(-r_v + r_i m I + f(u)\bigr).$$

At almost every $t$, $u^*(t)$ maximizes $H$ over $u \in [0, u_{\max}]$. Where $u^*(t)$ lies in $(0, u_{\max})$ and $f$ is differentiable at $u^*(t)$, this gives the stationarity condition

$$\lambda_x\, k\, x^*(1 - x^*)\, f'(u^*) = \eta .$$

Wherever $H$ is strictly concave in $u$ on $[0, u_{\max}]$, it has only one maximizer there, and $u^*(t)$ is this maximizer at almost every such $t$. If moreover $f$ is differentiable on $(0, u_{\max})$, the maximizer is the solution of the stationarity condition if there is one in $(0, u_{\max})$, and an end point otherwise.

- For linear $f(u) = \xi u$, $\xi > 0$, the control is bang–bang: at almost every $t$ it is $u_{\max}$ if $\xi\lambda_x k x^*(1-x^*) > \eta$ and $0$ if $\xi\lambda_x k x^*(1-x^*) < \eta$, and equality holds only on a null set of times.
- For linear $f(u) = \xi u$, $\xi > 0$, and the quadratic cost $\eta u^2$ in place of $\eta u$ in $J$ and $H$, an optimal control exists, and at almost every $t$

$$u^*(t) = \min\Bigl\{u_{\max},\ \max\Bigl\{0,\ \frac{\xi\, \lambda_x(t)\, k\, x^*(t)(1 - x^*(t))}{2\eta}\Bigr\}\Bigr\}.$$

## Remarks

The example $f(u) = \xi u^2$, $\xi > 0$, is not concave, so the existence statement does not cover it. Where $\lambda_x > 0$, the stationarity condition gives $u = \eta/\bigl(2\xi\lambda_x k x^*(1-x^*)\bigr)$, but there $H$ is strictly convex in $u$, so this value minimizes $H$ over the real numbers; where $\lambda_x \le 0$, $H$ is strictly decreasing in $u \ge 0$. If an optimal control exists, it takes only the values $0$ and $u_{\max}$ at almost every time.

For this $f$ with the linear cost, chattering between $0$ and $u_{\max}$ beats every intermediate value: it beats every control $u$ that takes values in $(0,u_{\max})$ on a set of positive measure. Divide the time into short intervals. In each of them use $u_{\max}$ for a share of the time equal to the mean of $(u/u_{\max})^2$ there, and $0$ for the rest. This keeps the mean of $f$ in each interval, so for short intervals the states change as little as one likes, and the total effort falls from $\int_0^Tu\,dt$ to $\int_0^Tu^2/u_{\max}\,dt$.

For linear $f$, without a cost of effort "bang–bang" can fail: for $c_I = \eta = 0$, $J = 0$ for every control, and so every control is optimal.

At a given value of $\lambda_x$, the factor $x(1-x)$ in the stationarity condition is largest at $x = 1/2$ and tends to $0$ as $x$ tends to $0$ or $1$: imitation then has no one to copy or no one left to convert. Where the optimal value is differentiable in $x$, the adjoint $\lambda_x$ is the marginal value of an extra vaccinator. With the parameters fixed, the largest maximizer of $H$ in $u$ does not decrease when the product $\lambda_x x(1-x)$ grows, since $f$ is increasing.

Without effort, $x$ decreases whenever $r_i m I < r_v$, since $f(0)=0$ and $0 < x < 1$. So vaccine uptake responds to prevalence with feedback, and there is free riding when prevalence is low.

The source's claim beyond the statement above (not read; unverified): the source argues for existence from convexity of the integrand in $u$. That argument does not cover $f(u)=\xi u^2$ with linear cost, by the chattering above. For linear $f$ the control enters the dynamics affinely, and there the argument is enough.

The existence statement and the maximum condition also hold for $\eta\ge0$, $\beta,\gamma,k,r_v,r_i,m\ge0$ and $x(0)\in[0,1]$, with the same proof. Under these relaxed assumptions on the rates and the initial state, the bang–bang statement for linear $f(u)=\xi u$, $\xi>0$, still holds when $\eta>0$. For $x(0)\in\{0,1\}$ the function $x$ is constant, and for $\eta>0$ the control $0$ is the only optimal one up to null sets.

## Expansion

The $x$-equation is the two-strategy replicator equation $\dot x = k\,x(1-x)\bigl(\pi(V) - \pi(NV)\bigr)$, with payoff gain $\Delta E = -r_v + r_i m I + f(u)$: individuals switch towards vaccinating when the perceived infection risk plus the incentive outweighs the perceived vaccine risk. Existence follows from the Filippov–Cesari theorem. The control set is compact, the solutions stay in a bounded set, and for continuous, increasing and concave $f$ the set of the pairs (velocity, number at most the running reward) over $u \in [0, u_{\max}]$ is convex: for $u_1, u_2$ and a weight $\theta \in [0,1]$ there is $u \le \theta u_1 + (1-\theta) u_2$ with $f(u) = \theta f(u_1) + (1-\theta) f(u_2)$. For $f(u) = \xi u^2$ with linear cost this set is not convex. The pointwise maximum condition is Pontryagin's maximum principle, and $\partial H/\partial u = -\eta + \lambda_x k x(1-x) f'(u)$ where $f$ is differentiable.

The control enters in the same way if the perceived vaccine risk decays with the cumulative uptake $V_d$ ($\dot V_d = xS$, payoff $-r_v e^{-\delta V_d}$ with $\delta > 0$). The formula for the quadratic cost then holds with $\lambda_x$ from the adjoint system of the enlarged state. Uptake becomes self-reinforcing in this case, since the payoff of vaccinating increases with $V_d$.

The same quadratic-cost rule applies if, in addition to the fall in perceived vaccine risk with cumulative uptake, a rise in cumulative disease deaths raises the payoff of vaccination. Let the added payoff and the rate of the death count be continuously differentiable functions of the enlarged state, without direct dependence on $u$, and consider an optimal control whose enlarged trajectory exists on $[0,T]$. At a fixed state the terms of the Hamiltonian involving effort are still $\xi\lambda_x k x(1-x)u-\eta u^2$. Maximizing this quadratic on $[0,u_{\max}]$ gives the same projected value, with $\lambda_x$ calculated from the enlarged adjoint system. The numerical example places greater effort near the beginning and end of the outbreak than at its peak; this timing is not implied by the pointwise formula.

## Sources

- A. Deka, B. Pantha, S. Bhattacharyya, "Optimal Management of Public Perceptions During A Flu Outbreak: A Game-Theoretic Perspective", *Bulletin of Mathematical Biology* 82 (2020) 139, Eqs. (2)–(8) and (13), Theorems 1–2, Remark 1. <https://doi.org/10.1007/s11538-020-00817-9> (PMC7563916).
- C. T. Bauch, "Imitation dynamics predict vaccinating behaviour", *Proceedings of the Royal Society B* 272 (2005) 1669–1675. <https://doi.org/10.1098/rspb.2005.3153>.
