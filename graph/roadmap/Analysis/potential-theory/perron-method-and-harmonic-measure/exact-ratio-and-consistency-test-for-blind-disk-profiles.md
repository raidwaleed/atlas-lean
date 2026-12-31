# Exact ratio and consistency test for blind disk profiles

Let $H_1,\ldots,H_n$ be positive continuous functions on one oriented sensor circle, with $n\ge 1$. The values at each label $s$ are paired across channels. The model is

$$H_j(s)=a_j G(s)P(z_j,\beta(s)),\qquad P(z,\xi)=\frac{1-|z|^2}{|\xi-z|^2}.$$

The poles satisfy $|z_j| < 1$, the strengths $a_j$ are positive, and the common gain $G$ is positive and continuous. The registration $\beta$ is a homeomorphism onto the unit circle, clockwise or counterclockwise. The readings are values, not arclength densities. There is no derivative factor and no normalization of $G$.

Write $M_{ij},m_{ij}$ for the maximum and minimum of $\log(H_j/H_i)$, and set $L_{ij}=(M_{ij}+m_{ij})/2$ and $D_{ij}=(M_{ij}-m_{ij})/2$. In every realization these give the log strength ratio and the hyperbolic distance:

$$L_{ij}=\log(a_j/a_i),\qquad D_{ij}=d(z_i,z_j),\qquad d(z,w)=2\operatorname{artanh}\left|\frac{w-z}{1-\bar z w}\right|.$$

If all ratios are constant, the family fits the model. All poles then coincide, relative strengths are fixed, and any registration is possible.

Otherwise label a nonconstant pair $1,2$. Put $r=\tanh(D_{12}/2)$, $Q_j=e^{L_{1j}}H_1/H_j$, and

$$X=\frac{1+r^2-(1-r^2)Q_2}{2r}.$$

The family fits if and only if it passes both tests:

1. The function $X$ has maximum $1$ and minimum $-1$, each at a unique label, and is strictly monotone on each arc between them. On the positively oriented arc from the maximum to the minimum take $Y=\sqrt{1-X^2}$, and on the return arc take $Y=-\sqrt{1-X^2}$.
2. For every $j$ there are real constants $A_j,B_j,C_j$ with $A_j>0$ and $A_j^2-B_j^2-C_j^2=1$ such that $Q_j(s)=A_j-B_jX(s)-C_jY(s)$ at every label $s$.

When both tests pass, there is exactly one realization with $z_1=0$, $z_2=r>0$, $a_1=1$ and increasing registration. The coefficients are unique and

$$\beta=X+iY,\qquad G=H_1,\qquad a_j=e^{L_{1j}},\qquad z_j=\frac{B_j+iC_j}{A_j+1}.$$

All other realizations arise by a common disk isometry $T$ (a disk automorphism, possibly followed by reflection) and strength scale $\lambda>0$. They replace the poles by $Tz_j$, the registration by $T\circ\beta$ and the strengths by $\lambda a_j$. For $p=T^{-1}(0)$ the new gain is $G(s)P(p,\beta(s))/\lambda$.

## Depends on

- [Poisson Kernel eq of mem sphere](../poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md): the pointwise kernel on the unit circle.
- [Automorphisms of the open unit disc](../../complex-analysis/geometric-function-theory/unit-disc-automorphisms.md): the maps acting simultaneously on poles and boundary points, together with complex conjugation.

## Proof depends on

- [Values, derivatives and inverse of the disc map sending a point to zero](../../complex-analysis/geometric-function-theory/schwarz-pick-lemma/values-derivatives-and-inverse-of-the-disc-map-sending-a-to-zero.md): normalization of the first pole and the boundary circle.
- [Schwarz–Pick lemma](../../complex-analysis/geometric-function-theory/schwarz-pick-lemma/schwarz-pick.md): the distance comparison for a disk automorphism and its inverse.

## Expansion

Separate the pairwise range formula from the characterization of the full reciprocal profiles and the uniqueness of the normalized realization.

## Sources

- Victor Ivrii, [*Partial Differential Equations*][ivrii2021pde], University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4.2, (6.4.13)–(6.4.14), [printed pp. 228–229](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238) (not read; unverified), for the disk Poisson kernel and its integral convention only. The observation model is a hypothesis. The range, consistency and identification results are derived here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf
