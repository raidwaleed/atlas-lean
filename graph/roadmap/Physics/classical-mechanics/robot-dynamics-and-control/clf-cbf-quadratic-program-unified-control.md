# CLF–CBF quadratic program for unified stabilization and safety

Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, and let $f : D \to \mathbb{R}^n$ and $g : D \to \mathbb{R}^{n \times m}$ be infinitely differentiable, hence locally Lipschitz, with $f(0) = 0$. They define the control system $\dot x = f(x) + g(x) u$ with $u \in \mathbb{R}^m$. For a $C^1$ function $W : D \to \mathbb{R}$ write $L_f W(x) = \nabla W(x)^\top f(x)$ and $L_g W(x) = \nabla W(x)^\top g(x)$. The data of the program are:

- a $C^1$ function $V : D \to [0, \infty)$ that is an exponentially stabilizing [control Lyapunov function](control-lyapunov-function-for-control-affine-systems.md) (ES-CLF) with decay rate $c > 0$: there are $c_1, c_2 > 0$ such that $c_1 \|x\|_2^2 \le V(x) \le c_2 \|x\|_2^2$ and $\inf_{u \in \mathbb{R}^m} (L_f V(x) + L_g V(x) u) \le -c V(x)$ for all $x \in D$, the infimum being taken in $[-\infty, \infty)$;
- a $C^1$ function $h : D \to \mathbb{R}$, with safe set $\{x \in D : h(x) \ge 0\}$, and a strictly increasing function $\alpha : \mathbb{R} \to \mathbb{R}$ with $\alpha(0) = 0$, not assumed continuous, such that for every $x \in D$ some $u \in \mathbb{R}^m$ satisfies $L_f h(x) + L_g h(x) u \ge -\alpha(h(x))$;
- a symmetric positive-definite matrix $H \in \mathbb{R}^{m \times m}$, a map $k_0 : D \to \mathbb{R}^m$, called the nominal control, and a real number $p > 0$.

At a state $x \in D$, the CLF–CBF quadratic program (CLF–CBF–QP) is the minimization of

$$
J(u, \delta) = \frac{1}{2}(u - k_0(x))^\top H (u - k_0(x)) + \frac{1}{2} p \delta^2
$$

over the set $K$ of the pairs $(u, \delta) \in \mathbb{R}^m \times \mathbb{R}$ that satisfy the relaxed Lyapunov inequality and the barrier inequality

$$
L_f V(x) + L_g V(x) u + c V(x) \le \delta, \qquad L_f h(x) + L_g h(x) u + \alpha(h(x)) \ge 0.
$$

Its solution set is the set of the points of $K$ at which $J$ attains its minimum over $K$. The program has these properties:

1. $J$ is strictly convex on $\mathbb{R}^m \times \mathbb{R}$;
2. $K$ is convex and nonempty;
3. for $u \in \mathbb{R}^m$, there is a $\delta \in \mathbb{R}$ with $(u, \delta) \in K$ if and only if $L_f h(x) + L_g h(x) u \ge -\alpha(h(x))$.

See [Forward invariance of the safe set under admissible locally Lipschitz feedback](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md) for the effect of the barrier inequality on the trajectories, and [Local Lipschitz continuity of the CLF–CBF quadratic program](feasibility-regularity-and-safety-of-clf-cbf-qp.md) for the program with a reciprocal control barrier function.

## Remarks

The solution set consists of exactly one point: $K$ is closed and nonempty, and $J$ is continuous, strictly convex and tends to $+\infty$ at infinity. By property 3, the slack variable $\delta$ relaxes the Lyapunov inequality only: when stabilization conflicts with safety, every feasible control still satisfies the barrier inequality. This is not part of the formal statement.

With the other data as above, the program is defined in the same way for any open $D \subseteq \mathbb{R}^n$ and any locally Lipschitz $f : D \to \mathbb{R}^n$ and $g : D \to \mathbb{R}^{n \times m}$. Properties 1 to 3 still hold: they use neither the smoothness of $f$ and $g$ nor $0 \in D$ and $f(0) = 0$. This generality is not part of the formal statement either.

## Sources

- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), CLF–CBF quadratic program formulation.
- A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath, and P. Tabuada, *Control Barrier Functions: Theory and Applications*, Proceedings of the 18th European Control Conference (ECC), 2019, 3420–3431, [doi:10.23919/ecc.2019.8796030](https://doi.org/10.23919/ecc.2019.8796030), unifying CLFs and CBFs via quadratic programs.
