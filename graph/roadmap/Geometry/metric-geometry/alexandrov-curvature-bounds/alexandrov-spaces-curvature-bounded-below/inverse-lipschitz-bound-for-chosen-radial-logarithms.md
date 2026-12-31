# Inverse Lipschitz bound for chosen radial logarithms

Let $(X,d)$ be an Alexandrov space of curvature at least $\kappa\in\mathbb R$ and finite Hausdorff dimension $n\ge 1$. Fix $p\in X$ and a finite radius $R>0$. Write $T_pX$ for the Euclidean metric cone over the completed space of directions $\Sigma_pX$, with vertex $o$ and metric $d_T$.

For each $x\ne p$ in the open ball $B(p,R)$, choose one unit-speed minimizing segment from $p$ to $x$ and let $v_x\in\Sigma_pX$ be its initial direction. Define the radial logarithm $\ell:B(p,R)\to T_pX$ by

$$
\ell(p)=o,\qquad \ell(x)=[d(p,x),v_x]\quad(x\ne p).
$$

Put $a=\sqrt{\max\{0,-\kappa\}}$ and set

$$
L_R=\begin{cases}
\sinh(aR)/(aR),&a>0,\\
1,&a=0.
\end{cases}
$$

For every such choice, $\ell$ is injective and its inverse on $\ell(B(p,R))$ is $L_R$-Lipschitz. Explicitly,

$$
d(x,y)\le L_R\,d_T(\ell(x),\ell(y))\qquad(x,y\in B(p,R)).
$$

The estimate includes the vertex and pairs of directions at angle $\pi$. It does not require the choice of segments to be continuous.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Hausdorff dimension](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension/dimension-as-a-critical-exponent.md)
- [Metric open ball](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Geodesic segment](../../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Space of directions as a metric completion](completed-space-of-directions.md)
- [Euclidean metric cone](euclidean-metric-cone.md)
- [Metric tangent cone at a point](metric-tangent-cone.md)
- [A bound on source distance by image distance](../../../../Topology/metric-spaces/lipschitz-maps/antilipschitz-maps/a-bound-on-source-distance-by-image-distance.md)

## Proof depends on

- [Metric Hopf–Rinow (Cohn–Vossen) theorem](../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/metric-hopf-rinow-cohn-vossen.md)
- [Four-point comparison](../four-point-comparison/four-point-comparison.md)
- [Model angle](../four-point-comparison/model-angle.md), for the cosine laws.
- [Model sine](../four-point-comparison/model-sin.md)
- [Model cosine](../four-point-comparison/model-cos.md)
- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md)
- [Existence of angles under a lower curvature bound](angles-in-curvature-bounded-below.md)
- [Angle of a geodesic hinge](angle-of-a-hinge.md), for independence of the comparison curvature.

## Sources

The inverse estimate is derived here. The references give context for radial comparison and dimension.

- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf), Russian Math. Surveys 47:2 (1992), §§6.1–6.5, pp. 20–21 (local dimension), §7.7, p. 25, and the lower bound in the proof of Corollary 7.11, p. 26 (radial comparison) (not read; unverified).
- S. Alexander, V. Kapovitch and A. Petrunin, [*Alexandrov geometry: foundations*](https://arxiv.org/pdf/1903.08539v6), author version of 9 June 2023, §1A, properties 1.1(c)–(d) and the cosine law, pp. 16–17, Theorem 8.14(c), p. 86, and Corollary 15.16, pp. 236–237 (dimension of nonempty open sets) (not read; unverified).
