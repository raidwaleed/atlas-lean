# Amplitude family of a longitudinal hydrodynamic mode

In the [linearized fluid at rest](plane-wave-equations-for-a-compressible-fluid.md),
take a real wave vector $\mathbf k$ of length $k>0$, and set $X=\omega/(ck)$,
$L=\gamma D_T k/c$, and $V=bk/c$. Suppose $X$ is a root of the
[longitudinal dispersion cubic](longitudinal-dispersion-cubic-criterion.md),
$F(X,k)=X^3+i(L+V)X^2-(1+LV)X-iL/\gamma=0$.

Then the nonzero longitudinal amplitude triples $(a,w,e)$ with $v=0$ at
frequency $\omega=ckX$ are precisely

$$
(a,w,e)=a\bigl(1,X,X^2+iVX-1\bigr),\qquad a\in\mathbb C\setminus\{0\}.
$$

This holds at every $k>0$ and for every root $X$, regardless of its
multiplicity and without dividing by $\omega$.

## Depends on

- [Plane-wave equations for a compressible fluid at rest](plane-wave-equations-for-a-compressible-fluid.md)
- [Farag's dispersion cubic for longitudinal modes](longitudinal-dispersion-cubic-criterion.md)

## Proof depends on

None. Eliminating $w=Xa$ and $e=(X+iV)w-a$ from the longitudinal balance equations
yields both inclusions directly.

## Sources

See the [dispersion relation and scaling](README.md#sources).
The classification of all longitudinal amplitudes is derived here.
