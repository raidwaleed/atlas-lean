# Evaluation at zero on the hyperbolic oscillator representation

Let $F$ be a local field of characteristic zero and fix a nontrivial unitary additive character of $F$. Use the data $D,\epsilon,U$ of the enhanced oscillator representations: $U$ is a finite-dimensional nondegenerate $\epsilon$-Hermitian right $D$-space. Write $G(U)$ for its isometry group and $\bar G(U)$ for the metaplectic double cover in the symplectic case and $G(U)$ otherwise.

Take the specified hyperbolic enhancement $H_U=(H,\omega_U)$, where $H$ is the hyperbolic $(-\epsilon)$-Hermitian plane with isotropic basis $e_1,e_2$. On the complex Schwartz–Bruhat space $\mathcal S(X)$ of $X=U\otimes e_1$, the action of $\bar g\in\bar G(U)$ with image $g\in G(U)$ is

$$
(\omega_U(\bar g)\phi)(u\otimes e_1)=\phi(g^{-1}u\otimes e_1).
$$

Let $1_U$ denote the trivial representation of $\bar G(U)$ on $\mathbb C$. Evaluation at zero is a nonzero intertwiner

$$
\operatorname{ev}_0\in\operatorname{Hom}_{\bar G(U)}(\omega_U,1_U),\qquad
\operatorname{ev}_0(\phi)=\phi(0),
$$

with continuous intertwiners in the archimedean case. This concerns the restriction to $\bar G(U)$, not the full Jacobi group.

## Depends on

- [Enhanced oscillator representations](enhanced-oscillator-representations.md), for the spaces and the covering group
- [Witt towers of enhanced oscillator representations](witt-towers-of-enhanced-oscillator-representations.md), for the specific hyperbolic enhancement and its action
- [Schwartz functions and their seminorm topology](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md), in positive real dimension over an archimedean field

## Proof depends on

- [Delta distribution](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/delta-distribution.md), for continuity of evaluation at zero in positive real dimension over an archimedean field

## Expansion

Check invariance under pullback. To exhibit a function nonzero at the origin, translate a nonzero test function by a point where it does not vanish. Include $U=0$, when the test functions are just scalars.

## Sources

- For the hyperbolic model: B. Sun and C.-B. Zhu, *Conservation relations for local theta correspondence*, arXiv:1204.2969v3 (2014), §1.4, equation (5), p. 6, and §§7.1–7.2, pp. 42–44 (not read; unverified). The invariant functional is derived here.
