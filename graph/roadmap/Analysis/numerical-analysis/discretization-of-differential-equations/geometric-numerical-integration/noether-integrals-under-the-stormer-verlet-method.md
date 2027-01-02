# Noether integrals of configuration symmetries under the Störmer–Verlet method

Let $M$ be a symmetric positive definite real $d \times d$ matrix, let $U : \mathbb{R}^d \to \mathbb{R}$ be differentiable, and consider the Lagrangian

$$
L(q, v) = \tfrac12 v^{\mathsf T} M v - U(q),
$$

whose equations of motion are $\dot q = v$, $\dot v = f(q)$ with $f = -M^{-1}\nabla U$. Let $(\alpha_s)_{s \in \mathbb{R}}$ be a one-parameter group of maps $\alpha_s : \mathbb{R}^d \to \mathbb{R}^d$, that is, $\alpha_0 = \mathrm{id}$ and $\alpha_{s+t} = \alpha_s \circ \alpha_t$, such that $(s, q) \mapsto \alpha_s(q)$ is continuously differentiable and

$$
L\bigl(\alpha_s(q),\, D\alpha_s(q)\,v\bigr) = L(q, v) \qquad \text{for all } s \in \mathbb{R} \text{ and } q, v \in \mathbb{R}^d .
$$

Let $a(q) = \partial_s \alpha_s(q)\big|_{s=0}$ be its generator, and let $I(q, v) = v^{\mathsf T} M a(q)$ be the first integral that Noether's theorem attaches to the group. Then:

1. there are a real $d \times d$ matrix $B$ with $MB$ skew-symmetric and a vector $b \in \mathbb{R}^d$ such that $a(q) = Bq + b$ for all $q$;
2. every step $\Phi_h$, $h \in \mathbb{R}$, of the [Störmer–Verlet method](stormer-verlet-method.md) for $\dot q = v$, $\dot v = f(q)$ preserves $I$, that is, $I(\Phi_h(q, v)) = I(q, v)$ for all $q, v$.

## Depends on

- [Störmer–Verlet method](stormer-verlet-method.md)

## Proof depends on

- [First integrals preserved by the Störmer–Verlet method](first-integrals-preserved-by-the-stormer-verlet-method.md): part 2, with $C = MB$ and $c = Mb$.
- [Mazur–Ulam for similarities](../../../banach-spaces/geometry-of-banach-spaces/exists-linear-isometry-equiv-of-dist-eq.md): the maps $\alpha_s$ are affine.

## Proof sketch

Taking $v = 0$ in the invariance of $L$ gives $U \circ \alpha_s = U$, and then $D\alpha_s(q)^{\mathsf T} M\, D\alpha_s(q) = M$ for all $q$. So each $\alpha_s$, whose inverse $\alpha_{-s}$ has the same property, preserves the length of curves for the norm $\|y\|_M = (y^{\mathsf T} M y)^{1/2}$ and is a surjective isometry for this norm, hence affine: $\alpha_s(q) = Q_s q + c_s$ with $Q_s^{\mathsf T} M Q_s = M$. Here $c_s = \alpha_s(0)$ and $Q_s q = \alpha_s(q) - \alpha_s(0)$ are differentiable in $s$. Differentiating at $s = 0$ gives $a(q) = Bq + b$ with $B^{\mathsf T} M + M B = 0$, so $MB$ is skew-symmetric. Differentiating $U \circ \alpha_s = U$ at $s = 0$ gives $\nabla U(q)^{\mathsf T} a(q) = 0$, that is, $f(q)^{\mathsf T}(MBq + Mb) = 0$, while $v^{\mathsf T} M B v = 0$.

## Remarks

In terms of the momentum $p = Mv$ the first integral is $p^{\mathsf T}(Bq + b)$. The energy $\tfrac12 v^{\mathsf T} M v + U(q)$ belongs to the invariance under time translation, which is not a symmetry of the configuration space, and the statement says nothing about it. This is not part of the statement.

## Related topics

- [Noether's theorem for point symmetries of a mechanical Lagrangian](../../../../Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/noether-point-symmetry-charge.md): conservation along the exact solutions, for a Lagrangian of class $C^2$.
- [Total angular momentum under the Störmer–Verlet method](total-angular-momentum-under-the-stormer-verlet-method.md)

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 3, the discussion of Noether's theorem after Theorem 3.5. <https://hal.science/hal-04957214>
