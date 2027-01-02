# A difference-quotient virial identity without a dilation derivative

Let $n\ge 1$ be an integer. On complex $L^2(\mathbb R^n,dx)$ let $H_0=-\Delta$ with domain $D=H^2(\mathbb R^n)$ and put $(U_s u)(x)=e^{-ns/2}u(e^{-s}x)$. Let $V$ be a symmetric linear operator on $D$. Fix finite $c,d\ge 0$ and a real $\alpha\ne 0$. Assume that for every $u\in D$ and every $s\in\mathbb R$,

$$
\|Vu\|_2\le c\|H_0u\|_2+d\|u\|_2,\qquad U_{-s}VU_s u=e^{-\alpha s}Vu.
$$

Set $H=H_0+V$ on $D$. For every $\psi\in D$ with $\|\psi\|_2=1$ and $H\psi=E\psi$, write $T=\langle\psi,H_0\psi\rangle$ and $W=\langle\psi,V\psi\rangle$. Then

$$
T>0,\qquad 2T+\alpha W=0,\qquad E=\left(1-\frac{2}{\alpha}\right)T.
$$

No differentiability of $s\mapsto U_s\psi$ is required. Every eigenvalue is negative if $0 < \alpha < 2$. If $\alpha=2$, the only possible eigenvalue is zero. Neither case asserts existence. If $\alpha < 0$ or $\alpha > 2$, then $V$ vanishes on $D$ and $H$ has no eigenvalues.

## Depends on

- [Normalized spatial dilation](../../../Physics/atomic-and-quantum-physics/dilations-and-the-hydrogen-virial-identity/normalized-spatial-dilation.md)
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^2=W^{2,2}$ for the real and imaginary parts.
- [Weak Laplacian on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md): the free operator is the negative weak Laplacian on all of $\mathbb R^n$.
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the inner product is linear in its second argument.
- [Symmetric operator](../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Relative operator bound](../compact-and-fredholm/compact-operators/relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)

## Proof depends on

- [Scaling obstruction for a relatively Laplacian-bounded homogeneous perturbation](scaling-obstruction-for-a-relatively-laplacian-bounded-homogeneous-perturbation.md): domain invariance, free scaling, strong continuity on $H_0\psi$ and $V\psi$, and vanishing in the two outer ranges.
- [Finite dilation commutator on an eigenfunction](../../../Physics/atomic-and-quantum-physics/dilations-and-the-hydrogen-virial-identity/finite-dilation-commutator-on-an-eigenfunction.md): the expectation of $HU_s-U_sH$ is zero for each $s$.
- [Derivative of the real exponential](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md): the difference quotients of $e^{-2s}$ and $e^{-\alpha s}$ at zero.
- [Fourier realization of the negative Laplacian](../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): the multiplier $|\xi|^2$ gives the kinetic expectation and the free energy levels.
- [Haar measure of a dilate](../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md): the origin has measure zero in positive dimension.
- [Null spheres for additive Haar measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-of-sobolev-functions/null-spheres-for-additive-haar-measures.md): the positive free energy levels have measure zero.

## Sources

- For the dilation and scaling conventions: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=273), AMS Graduate Studies in Mathematics 157 (2014), §10.2, (10.8)–(10.13) and Theorem 10.4, p. 259, and Problem 10.1, p. 261 (not read; unverified).

The virial identity and the eigenvalue restrictions are derived here.
