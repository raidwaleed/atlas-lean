# Hexagonal-lattice resonant-triad amplitude equations

Fix real parameters $\mu$ (unfolding parameter), $\gamma$ (quadratic resonance coefficient), $g_1$ (self-saturation) and $g_2$ (cross-saturation). The **hexagonal-lattice resonant-triad amplitude equations** are the system of complex ODEs for the mode amplitudes $A_1, A_2, A_3 \in \mathbb{C}$ given by the vector field $F$ on $\mathbb{C}^3$ with

$$\dot{A}_1 = \mu A_1 + \gamma \bar{A}_2 \bar{A}_3 - \bigl(g_1 |A_1|^2 + g_2 (|A_2|^2 + |A_3|^2)\bigr) A_1,$$

$$\dot{A}_2 = \mu A_2 + \gamma \bar{A}_3 \bar{A}_1 - \bigl(g_1 |A_2|^2 + g_2 (|A_3|^2 + |A_1|^2)\bigr) A_2,$$

$$\dot{A}_3 = \mu A_3 + \gamma \bar{A}_1 \bar{A}_2 - \bigl(g_1 |A_3|^2 + g_2 (|A_1|^2 + |A_2|^2)\bigr) A_3,$$

that is, $F(A)_j = \mu A_j + \gamma \bar A_{j+1} \bar A_{j+2} - \bigl(g_1 |A_j|^2 + g_2(|A_{j+1}|^2 + |A_{j+2}|^2)\bigr) A_j$ with indices taken modulo $3$.

## Remarks

The source's claims beyond the statement above. Near a two-dimensional isotropic [Turing bifurcation](../../turing-patterns-and-diffusion-driven-instability/turing-instability.md) at [critical wavenumber](../../turing-patterns-and-diffusion-driven-instability/critical-wavenumber-sq.md) $k_c > 0$, three wavevectors of length $k_c$ separated by $2\pi/3$ satisfy the quadratic resonance $\mathbf{k}_1 + \mathbf{k}_2 + \mathbf{k}_3 = \mathbf{0}$, yielding the coupled cubic Stuart–Landau amplitude equations that govern selection between stripes and hexagonal spots.

The system is $D_6 \ltimes \mathbb{T}^2$-equivariant: $F$ commutes with the [rotation](rotation.md) through one sixth of a turn and the [reflection](reflection.md), which generate $D_6$, and with the [phase action](phase-action.md) of $\mathbb{T}^2$.

Pure **stripes (rolls)** have one nonzero amplitude ($|A_1| > 0, A_2 = A_3 = 0$), whereas **hexagons (spots)** have equal amplitudes $|A_1| = |A_2| = |A_3| = R > 0$ and phase sum $\Phi = \arg(A_1 A_2 A_3) \in \{0, \pi\}$.

**Where the amplitudes come from.** Fix critical wavenumber $k_c > 0$ and three planar wavevectors $\mathbf{k}_1, \mathbf{k}_2, \mathbf{k}_3 \in \mathbb{R}^2$ with $|\mathbf{k}_j| = k_c$ separated by angles $2\pi / 3$, so $\mathbf{k}_1 + \mathbf{k}_2 + \mathbf{k}_3 = \mathbf{0}$. Expand a weakly nonlinear pattern perturbation as

$$\mathbf{w}(\mathbf{x}, t) = \mathbf{e}_c \sum_{j=1}^3 \bigl(A_j(t)\, e^{i \mathbf{k}_j \cdot \mathbf{x}} + \bar{A}_j(t)\, e^{-i \mathbf{k}_j \cdot \mathbf{x}}\bigr) + \text{higher-order terms},$$

with the real critical eigenvector $\mathbf{e}_c$ and complex mode amplitudes $A_1, A_2, A_3 \in \mathbb{C}$. In this setting the cubic saturation coefficients are taken positive, $g_1 > 0$ and $g_2 > 0$.

Cross and Hohenberg, Eqs. (4.30), (4.39)–(4.40), discuss a resonant triad with unit self coefficient and the opposite sign convention for $\gamma$.

They superpose $n$ sets of rolls,

$$U = U_0 \Bigl[ \sum_{j=1}^{n} A_j(x, y, t)\, e^{i \mathbf{q}_j \cdot \mathbf{x}} + \text{c.c.} \Bigr] + O(\varepsilon), \qquad |\mathbf{q}_j| = q_0$$

(Eq. (4.30), p. 877). Three wave vectors at angles of $2\pi/3$ to each other satisfy $\mathbf{q}_1 + \mathbf{q}_2 + \mathbf{q}_3 = 0$ (Eq. (4.39), p. 878), and this brings in the quadratic term. For amplitudes that do not vary in space, their Eq. (4.40) is the system above with $\mu = \varepsilon$, $g_1 = 1$, $g_2 = \mathcal{G}(2\pi/3)$ and $-\gamma$ in place of $\gamma$; for this equation they refer to Ciliberto et al. (1990). If $\gamma \ne 0$, the branch of hexagons $A_1 = A_2 = A_3 = A_H$ with real $A_H$ crosses the zero solution transcritically at $\varepsilon = 0$ (p. 878; they refer to their Sec. III.A). Fig. 10 (p. 878) plots the amplitudes $|A_R|$ of the rolls and $|A_H|$ of the hexagons that follow from Eq. (4.40) against $\varepsilon$.

## Related topics

- [Rotation](rotation.md), [Reflection](reflection.md) and [Phase action](phase-action.md): actions on amplitude triples defined in the same Lean module.

## Sources

- M. C. Cross and P. C. Hohenberg, "Pattern formation outside of equilibrium", *Reviews of Modern Physics* 65(3) (1993), 851–1112, Sec. IV.A.1.a(iii), "Superposition of plane-wave solutions: Squares and hexagons", pp. 877–878, Eqs. (4.30), (4.39) and (4.40). <https://doi.org/10.1103/RevModPhys.65.851>
- R. Hoyle, *Pattern Formation: An Introduction to Methods*, Cambridge University Press (2006), Ch. 5, §5.5. <https://doi.org/10.1017/cbo9780511616051>
