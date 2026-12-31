# Differentially flat control systems

Informally, a nonlinear control system $\dot x = f(x, u)$ ($x \in \mathbb{R}^n$, $u \in \mathbb{R}^m$) is differentially flat if there exists an $m$-dimensional flat output $y = h(x, u, \dots, u^{(q)})$ such that, along every admissible trajectory, the state and the control input are reconstructed algebraically from $y$ and finitely many of its time derivatives without integrating differential equations.

Consider a nonlinear control system $\dot x = f(x, u)$ with state $x \in \mathbb{R}^n$ and input $u \in \mathbb{R}^m$ ($m \le n$), where $f$ is smooth on all of $\mathbb{R}^n \times \mathbb{R}^m$. The system is **differentially flat** if there exist integers $q, r \ge 0$, a nonempty open operating domain $H$ of jets $(x, u, \dots, u^{(q)})$, and smooth maps $h$ on $H$ and $\Psi_x, \Psi_u$ on open sets of jets such that the $m$-dimensional output

$$
y = h\big(x, u, \dot u, \dots, u^{(q)}\big) \in \mathbb{R}^m
$$

satisfies the three conditions below, where a smooth trajectory $(x(t), u(t))$ on an open time interval is admissible if it solves the system and $(x, u, \dots, u^{(q)})$ stays in $H$:

1. **Algebraic state recovery.** Every admissible smooth trajectory $(x(t), u(t))$ satisfies $x(t) = \Psi_x(y(t), \dot y(t), \dots, y^{(r)}(t))$, and this jet of $y$ lies in the domain of $\Psi_x$.

2. **Algebraic input recovery.** Every admissible smooth trajectory satisfies $u(t) = \Psi_u(y(t), \dot y(t), \dots, y^{(r+1)}(t))$, and this jet of $y$ lies in the domain of $\Psi_u$.

3. **Differential independence and consistency.** Conversely, for every smooth curve $y : I \to \mathbb{R}^m$ on an open interval $I$ whose jets of orders $r$ and $r+1$ stay in the domains of $\Psi_x$ and $\Psi_u$, the reconstructed pair $x = \Psi_x(y, \dots, y^{(r)})$, $u = \Psi_u(y, \dots, y^{(r+1)})$ keeps $(x, u, \dots, u^{(q)})$ in $H$ and satisfies both $\dot x(t) = f(x(t), u(t))$ and $h(x(t), u(t), \dots, u^{(q)}(t)) = y(t)$ identically without integrating differential equations.

Such a map $y$ is called a **flat output** of the system.

## Background

- [The forward dynamics of a robot as a control-affine state-space system](../../../../Physics/classical-mechanics/robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md)

## Sources

- M. Fliess, J. Lévine, P. Martin, and P. Rouchon, *Flatness and Defect of Non-Linear Systems: Introductory Theory and Examples*, International Journal of Control 61(6) (1995), 1327–1361, [doi:10.1080/00207179508921959](https://doi.org/10.1080/00207179508921959), definition of differential flatness and flat outputs.
- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, [doi:10.1017/CBO9780511546877](https://doi.org/10.1017/CBO9780511546877), Chapter 15 (System Theory and Analytical Techniques), differential flatness.
