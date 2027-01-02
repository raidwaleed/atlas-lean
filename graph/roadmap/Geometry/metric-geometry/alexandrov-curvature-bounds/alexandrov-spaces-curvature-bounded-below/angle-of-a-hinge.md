# Angle of a geodesic hinge

In a metric space $(X,d)$, a hinge at $p$ consists of two nonconstant minimizing [geodesic segments](../../geodesics-in-metric-spaces/is-geodesic-segment.md) $\gamma:[0,a]\to X$ and $\eta:[0,b]\to X$ parametrized by distance from their common initial point $p$. For real $\kappa$, let $A_\kappa(s,t)$ be the [comparison angle](../four-point-comparison/comparison-angle.md) at $p$ with other vertices $\gamma(s)$ and $\eta(t)$. Use $0<s\le a$, $0<t\le b$ and, if $\kappa>0$, require

$$
s+t+d(\gamma(s),\eta(t))<2\pi/\sqrt{\kappa}.
$$

These are the pairs $(s,t)$ for which the comparison angle is [admissible](../four-point-comparison/model-angle-defined.md).

When the following joint limit exists, the angle of the hinge is

$$
\angle_p(\gamma,\eta)=\lim_{s,t\to0^+} A_\kappa(s,t)\in[0,\pi].
$$

That the limit lies in $[0,\pi]$ is not part of the formal statement.

## Remarks

The source's claims beyond the statement above. Neither the existence of this limit nor its value depends on the choice of $\kappa$. See [Independence of the hinge angle from the comparison curvature](../four-point-comparison/independence-of-the-hinge-angle-from-the-comparison-curvature.md).

## Sources

- S. Alexander, V. Kapovitch and A. Petrunin, [*Alexandrov geometry: foundations*](https://arxiv.org/pdf/1903.08539v6), author version of 9 June 2023, §§6A–6C, pp. 61–64, especially the definition at the start of §6C, and Lemma 6.4, pp. 64–65 (independence of the comparison curvature).
- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf), Russian Math. Surveys 47:2 (1992), §§2.2, 2.6–2.7, pp. 5–6.
