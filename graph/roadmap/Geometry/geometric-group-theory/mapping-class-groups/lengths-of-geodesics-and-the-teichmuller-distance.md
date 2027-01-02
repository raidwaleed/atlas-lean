# Lengths of closed geodesics change by at most the dilatation

Let $S=S_{g,n}$ be a connected oriented surface of genus $g$ with $n$ punctures, no boundary and $2-2g-n<0$. For a point $X$ of [Teichmüller space](teichmuller-displacement-of-a-mapping-class.md) $\mathcal T(S)$ and a homotopy class $c$ of closed curves on $S$ that are neither null-homotopic nor peripheral, let $\ell_X(c)$ be the length of the closed geodesic of the marked hyperbolic surface $X$ in the class of $c$.

Then for all $X_1,X_2\in\mathcal T(S)$

$$
e^{-2d_T(X_1,X_2)}\,\ell_{X_1}(c)\le\ell_{X_2}(c)\le e^{2d_T(X_1,X_2)}\,\ell_{X_1}(c) .
$$

Here $d_T$ is one half of the logarithm of the least quasiconformal dilatation $K$ in the homotopy class of the change of marking, so $e^{2d_T(X_1,X_2)}=K$. For a mapping class $f$ one has $\ell_{fX}(c)=\ell_X(f^{-1}c)$, and therefore

$$
\ell_X(f^{-1}c)\le e^{2d_T(X,fX)}\,\ell_X(c).
$$

## Depends on

- [Teichmüller displacement of a mapping class](teichmuller-displacement-of-a-mapping-class.md)

## Proof depends on

None.

## Expansion

The proof compares the annular covers $\mathbb H/\langle\gamma_i\rangle$ of $X_1$ and $X_2$ that belong to $c$, whose moduli, height divided by circumference, are $\pi/\ell_{X_i}(c)$. A good expansion adds pages for:

- the modulus of an annulus, and the annulus $\mathbb H/\langle\gamma\rangle$ for a hyperbolic isometry $\gamma$;
- Grötzsch's inequality: a $K$-quasiconformal homeomorphism between annuli changes the modulus by a factor between $K^{-1}$ and $K$.

## Sources

- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012, in the numbering of the authors' version 5.0, Lemma 12.5, p. 369 (not read; unverified), for the estimate.
- The reduction to the two facts above is derived here.
