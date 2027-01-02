# Multidimensional rays of a dispersive eikonal

Let $n\ge 2$ be an integer. For positions $x$ and times $t$ in an open region $D\subseteq\mathbb R^n\times\mathbb R$, let $\theta\in C^\infty(D;\mathbb R)$ solve the eikonal equation

$$
\partial_t\theta+\Omega(\nabla_x\theta,x,t)=0.
$$

The real dispersion branch $\Omega(q,x,t)$ is $C^\infty$ throughout an open neighbourhood of the graph $q=\nabla_x\theta(x,t)$, with $q\in\mathbb R^n$.

Let $J\subseteq\mathbb R$ be an open interval of times and $X:J\to\mathbb R^n$ a smooth path with $(X(t),t)\in D$. Denote its wavevector and angular frequency by

$$
K(t)=\nabla_x\theta(X(t),t),\qquad W(t)=-\partial_t\theta(X(t),t).
$$

If $X$ follows the group velocity $\dot X(t)=\nabla_q\Omega(K(t),X(t),t)$, then its lift $(X,K,W)$ satisfies the characteristic system

$$
\dot X=\nabla_q\Omega,\qquad \dot K=-\nabla_x\Omega,\qquad \dot W=\partial_t\Omega.
$$

Dots denote derivatives along the path. In each derivative of $\Omega$, hold the other two arguments fixed and then evaluate at $(K(t),X(t),t)$. The $\dot K$ and $\dot X$ equations specify the Hamiltonian vector field for $\Omega$ with momentum $K$ and position $X$. If $\Omega$ has no explicit dependence on time, $W$ is constant on $J$.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) at order $\infty$ for $\theta$, $\Omega$ and $X$.
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Hamiltonian Vector Field](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)

## Proof depends on

- [Value and gradient along a first-order characteristic](../../../Analysis/partial-differential-equations/cauchy-kovalevskaya-theorem/characteristic-lifts-of-classical-cauchy-data/value-and-gradient-along-a-first-order-characteristic.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Related topics

- [Conservation of crests and transport of the wavevector](wavevector-transport.md)
- [Ray tracing for a dispersive eikonal in a current](ray-tracing-for-a-dispersive-eikonal.md) in one dimension.

## Remarks

The source's claims beyond the statement above. Ivrii (§2.2.2, (2.2.5)–(2.2.8), pp. 42–43) and Liberzon (HTML preview, §§7.2.1–2, (7.14)–(7.16)) compute the lifted momentum derivatives in coordinates. With $\theta$ in $C^2$ and $\Omega$ in $C^1$, the second phase derivatives and first branch derivatives appearing in that calculation are defined. These sources are cited for comparison, not as a published theorem at lower regularity.

## Sources

- N. Román-Roy, [*An Overview of the Hamilton–Jacobi Theory: The Classical and Geometrical Approaches and Some Extensions and Applications*](https://mdpi-res.com/d_attachment/mathematics/mathematics-09-00085/article_deploy/mathematics-09-00085.pdf), Mathematics 9 (2021), 85, smoothness convention on p. 2 and §2.1, Hamilton equations, Definition 1 and Theorems 1–2, pp. 3–4. Take the configuration coordinates to be $(x,t)$, the form to be $d\theta$ and the Hamiltonian to be $F=p_t+\Omega(q,x,t)$ at level zero. Along the lifted curve the momenta $(q,p_t)$ are $(K,-W)$.
- For the remark: V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=52), APM346 course text, University of Toronto, snapshot of 7 June 2021, PDF © 2026 (SHA-256 `02c9eb1e43203930108b468adf12dd82142b16475893db2a741856f188010a56`), §2.2.2, (2.2.2), (2.2.5)–(2.2.8) and Remark 2.2.3, (2.2.10)–(2.2.11), pp. 42–44.
- For the remark: D. Liberzon, [*Calculus of Variations and Optimal Control Theory: A Concise Introduction*, §7.2.1](https://liberzon.csl.illinois.edu/teaching/cvoc/node124.html), author's HTML preview dated 20 December 2010, (7.9), (7.14) and the final paragraph; [§7.2.2](https://liberzon.csl.illinois.edu/teaching/cvoc/node125.html), (7.15) and the characteristic equations preceding (7.16). Set $V=-\theta$ and $H(t,x,q)=\Omega(q,x,t)$. The spatial costates are $K$, and the last costate is $-W$.
- G. M. Webb, G. P. Zank, E. Kh. Kaghashvili and R. E. Ratkiewicz, [*Magnetohydrodynamic waves in non-uniform flows I: a variational approach*](https://escholarship.org/uc/item/7cq769xr), Journal of Plasma Physics 71 (2005), §4.1, (4.17), (4.21)–(4.25), pp. 795–796. These give the wave interpretation and signs in three dimensions. We use $\theta$ for their phase $\phi$ and omit the phase constancy in (4.25), which uses homogeneity in the wavevector.
- T. Halsne, K. H. Christensen, G. Hope and Ø. Breivik, [*Ocean wave tracing v.1: a numerical solver of the wave ray equations for ocean waves on variable currents at arbitrary depths*](https://gmd.copernicus.org/articles/16/6515/2023/), Geoscientific Model Development 16 (2023), §§2.1–2.2, (9)–(10) and (15)–(18), p. 6517, for the constant frequency in the stationary case, illustrated there with currents in one and two dimensions.
