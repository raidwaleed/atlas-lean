# Mean curvature of a water-wave surface as the divergence of the normalized slope

Let $d\ge 1$ be an integer, and let

$$
F(p)=\frac{p}{\sqrt{1+|p|^2}},\qquad p\in\mathbb R^d,
$$

be the [normalized slope](normalized-slope-of-a-water-surface.md), where $|\cdot|$ is the Euclidean norm. For a smooth water surface with elevation $\eta\colon\mathbb R^d\to\mathbb R$ at horizontal position $x$, the [mean curvature](mean-curvature-of-a-water-wave-surface.md) is $\nabla_x\cdot F(\nabla_x\eta)$.

See [Derivative of the normalized water surface slope and its ellipticity bounds](derivative-of-the-normalized-water-surface-slope.md) for the derivative of $F$.

## Remarks

Let $d\ge 0$ be an integer and $\eta\colon\mathbb R^d\to\mathbb R$ any function. Write $\partial_i$ for the partial derivative in the $i$-th coordinate, read as $0$ at a point where it does not exist, $\nabla_x\eta=(\partial_1\eta,\dots,\partial_d\eta)$, and $F_i$ for the $i$-th coordinate of $F$. Then, at every $x\in\mathbb R^d$,

$$
\sum_{i=1}^d\partial_i\left(\frac{\partial_i\eta}{\sqrt{1+|\nabla_x\eta|^2}}\right)(x)
=\sum_{i=1}^d\partial_i\bigl(F_i(\nabla_x\eta)\bigr)(x).
$$

## Sources

- The identity is derived here. For the flux convention only, see [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md) and its reference (not read; unverified).
