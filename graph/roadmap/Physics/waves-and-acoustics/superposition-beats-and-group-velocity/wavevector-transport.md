# Conservation of crests and transport of the wavevector

Fix an integer $n\ge 2$. Let $D$ be open in $\mathbb R^n\times\mathbb R$, with coordinates $(x,t)$ for position and time. For a real phase $\theta\in C^\infty(D)$ define the wavevector $k=\nabla_x\theta$ and angular frequency $\omega=-\partial_t\theta$. Conservation of crests takes the form

$$
\partial_t k+\nabla_x\omega=0.
$$

Suppose also that $\omega(x,t)=\Omega(k(x,t),x,t)$ for a real dispersion branch $\Omega(q,x,t)$ of class $C^\infty$ throughout an open neighbourhood of $\{(k(x,t),x,t):(x,t)\in D\}$, with $q\in\mathbb R^n$. Write $c_g(x,t)=\nabla_q\Omega(k(x,t),x,t)$ for the local group velocity. The wavevector obeys

$$
\partial_t k+(c_g\cdot\nabla_x)k=-\nabla_x\Omega(k(x,t),x,t).
$$

Here $(c_g\cdot\nabla_x)k$ means $\sum_{j=1}^n (c_g)_j\partial_{x_j}k$. The right side differentiates $\Omega$ with $q$ fixed before substituting $q=k(x,t)$, whereas $\nabla_x\omega$ differentiates the composite field.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) at order $\infty$ for $\theta$ and $\Omega$.
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Extending smooth germs](../../../Analysis/calculus-in-normed-spaces/exists-cont-diff-eventually-eq.md) for a global $C^2$ representative that agrees locally with $\theta$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) for time–space and space–space pairs on that representative.
- [Partial derivative as a Fréchet derivative](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-eq-fderiv-apply.md)
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Related topics

- [Conservation of wave crests and transport of wavenumber in one dimension](conservation-of-wave-crests.md)
- [Multidimensional rays of a dispersive eikonal](multidimensional-dispersive-rays.md)

## Remarks

The source's claims beyond the statement above. For comparison, Ivrii (§2.2.2, pp. 42–43, (2.2.5) and the calculation after (2.2.6)) and Liberzon (HTML preview, §7.2.1, discussion of (7.14)) differentiate a first-order equation in each coordinate. In phase notation their calculation involves second derivatives of $\theta$ and first derivatives of $\Omega$, as available for a $C^2$ phase and a $C^1$ branch. This is a comparison of derivative orders, not a separate regularity theorem from the preview.

## Sources

- N. Román-Roy, [*An Overview of the Hamilton–Jacobi Theory: The Classical and Geometrical Approaches and Some Extensions and Applications*](https://mdpi-res.com/d_attachment/mathematics/mathematics-09-00085/article_deploy/mathematics-09-00085.pdf), Mathematics 9 (2021), 85, smoothness convention on p. 2 and §2.1, Theorem 1, items 2 and 5, and Theorem 2, item 3, pp. 3–4. Use space–time as the configuration domain. The closed form $d\theta$ has components $(k,-\omega)$; for the transport identity the Hamiltonian is $F=p_t+\Omega(q,x,t)$ at level zero, with $p_t$ the time momentum. The spatial components of tangency give the stated transport law.
- For the remark: V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=52), APM346 course text, University of Toronto, snapshot of 7 June 2021, PDF © 2026 (SHA-256 `02c9eb1e43203930108b468adf12dd82142b16475893db2a741856f188010a56`), §2.2.2, (2.2.2), (2.2.5) and the differentiation between (2.2.6) and (2.2.7), pp. 42–43.
- M. R. Cox, H. A. Kafiabad and J. Vanneste, [*Inhomogeneity-induced wavenumber diffusion*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B3722755E8E0A861FD65A091DEC8F606/S0022112025000230a.pdf/div-class-title-inhomogeneity-induced-wavenumber-diffusion-div.pdf), Journal of Fluid Mechanics 1007 (2025), A15, Appendix A, (A6a,b), (A20), (A27), (A29)–(A31), pp. A15-24–A15-26. The two-dimensional example gives the phase definitions and the transport identity before inserting the shallow-water dispersion law.
- For the remark: D. Liberzon, [*Calculus of Variations and Optimal Control Theory: A Concise Introduction*, §7.2.1](https://liberzon.csl.illinois.edu/teaching/cvoc/node124.html), author's HTML preview dated 20 December 2010, (7.9), (7.13)–(7.14), the differentiation after (7.14) and the final paragraph extending the indices to every dimension; [§7.2.2](https://liberzon.csl.illinois.edu/teaching/cvoc/node125.html), (7.15) and the equations before (7.16). Use $V=-\theta$, $H(t,x,q)=\Omega(q,x,t)$ and treat time as the last coordinate.
- Mathlib, [smooth bumps on inner product spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/InnerProduct.lean#L59-L61), for the Euclidean hypothesis of the germ extension.
