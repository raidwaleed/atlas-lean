# Impulse of a planar vortex system

Let an incompressible liquid of constant density $\rho>0$ occupy the plane $\mathbb R^2$, with velocity $(u,v)$. Assume the following.

- The velocity is continuous and tends to zero at infinity.
- The velocity is piecewise smooth: the plane is the union of a locally finite family of sets with pairwise disjoint interiors, each of them the closure of its interior, and $(u,v)$ is $C^\infty$ on each of these sets, up to its boundary.
- Almost everywhere $(u,v)$ is differentiable and $\partial_x u+\partial_y v=0$.
- The vorticity $\zeta:\mathbb R^2\to\mathbb R$ is bounded and integrable, vanishes outside a bounded region and equals $\partial_x v-\partial_y u$ almost everywhere.
- The total strength $\int_{\mathbb R^2}\zeta\,dA$ is zero, where $dA=dx\,dy$.

The **planar impulse** per unit depth is the vector $(P,Q)$ with components along the $x$ and $y$ axes

$$
(P,Q)=\rho\int_{\mathbb R^2}(y,-x)\,\zeta\,dA.
$$

See [Moment of impulse of a planar vortex system](planar-vortex-moment-of-impulse.md) for the moment about the origin, and [Euclidean Curl](../euclidean-curl.md) for the curl in space.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. VII, Art. 145, (1), p. 202; Art. 146, discussion after (1), p. 204; Art. 154, (3)–(7), p. 219; Art. 157, (1), p. 229.
