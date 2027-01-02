# Farag's dispersion cubic for longitudinal modes

In the [linearized fluid at rest](plane-wave-equations-for-a-compressible-fluid.md),
take a real wave vector $\mathbf k$ of length $k>0$. A longitudinal mode has
zero transverse velocity ($v=0$) and nonzero scaled amplitude triple
$(a,w,e)\in\mathbb C^3$ for density, longitudinal velocity, and entropy. With
equilibrium sound speed $c$, heat-capacity ratio $\gamma$, thermal diffusivity
$D_T$, and longitudinal viscosity coefficient $b$, set $X=\omega/(ck)$,
$L=\gamma D_T k/c$, and $V=bk/c$.

A complex frequency $\omega$ admits a longitudinal mode if and only if $X$ solves

$$
F(X,k)=X^3+i(L+V)X^2-(1+LV)X-iL/\gamma=0.
$$

This criterion holds for every $k>0$ without assuming simple roots or nonzero
$\omega$. Any longitudinal solution with $a=0$ vanishes identically.

## Depends on

- [Plane-wave equations for a compressible fluid at rest](plane-wave-equations-for-a-compressible-fluid.md)

## Proof depends on

- [Zero determinant and nonzero solutions of a homogeneous system](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md)

## Sources

See the [dispersion relation and scaling](README.md#sources).
The criterion without root-multiplicity assumptions is derived here.
