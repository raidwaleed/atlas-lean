# Discrete-time control barrier function

A discrete-time control barrier function (DT-CBF) certifies a safe set $\mathcal{C} = \{x : h(x) \ge 0\}$ for a discrete-time controlled plant $x_{k+1} = f(x_k, u_k)$ by requiring, at every state $x$ of a set $D \supseteq \mathcal{C}$, a control input $u$ with $h(f(x, u)) \ge (1 - \gamma)\, h(x)$.

Let $X \subseteq \mathbb{R}^n$ be a state space, let $U \subseteq \mathbb{R}^m$ be an admissible control set, and let $f : X \times U \to X$ define the discrete-time dynamical system $x_{k+1} = f(x_k, u_k)$. Let $h : X \to \mathbb{R}$ define the safe set $\mathcal{C} = \{x \in X : h(x) \ge 0\}$, and fix a decay constant $\gamma \in (0, 1]$ (or more generally a class-$\mathcal{K}$ function $\alpha : [0, \infty) \to [0, \infty)$ satisfying $\alpha(r) \le r$ for all $r \ge 0$).

The function $h$ is a **discrete-time control barrier function (DT-CBF)** on $D \supseteq \mathcal{C}$ if for every $x \in D$, the admissible safe control set

$$
K_{\mathrm{cbf}}(x) = \bigl\{u \in U : h\bigl(f(x, u)\bigr) - h(x) \ge -\gamma\, h(x)\bigr\} = \bigl\{u \in U : h\bigl(f(x, u)\bigr) \ge (1 - \gamma)\, h(x)\bigr\}
$$

is nonempty. (More generally, with $\alpha(r) \le r$, the condition reads $h(f(x, u)) \ge h(x) - \alpha(h(x))$ for $x \in \mathcal{C}$.) Notice that $\gamma = 1$ reduces to the one-step invariance condition $h(f(x, u)) \ge 0$, while for $0 < \gamma < 1$ and $h(x) > 0$, every $u \in K_{\mathrm{cbf}}(x)$ satisfies $h(f(x, u)) \ge (1 - \gamma)\, h(x) > 0$.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Forward invariance of the safe set under the control-barrier inequality](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Discrete-time dynamical system (input-driven state-update map)](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Forward invariance of the safe set under the control-barrier inequality](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- A. Agrawal and K. Sreenath, *Discrete control barrier functions for safety-critical control of discrete systems with application to bipedal robot navigation*, Robotics: Science and Systems XIII (RSS 2017), Definition 4. <https://doi.org/10.15607/RSS.2017.XIII.073>
- J. Zeng, B. Zhang, and K. Sreenath, *Safety-critical model predictive control with discrete-time control barrier function*, 2021 American Control Conference (ACC), 3882–3889, Definition 2. <https://doi.org/10.23919/ACC50511.2021.9483029>
