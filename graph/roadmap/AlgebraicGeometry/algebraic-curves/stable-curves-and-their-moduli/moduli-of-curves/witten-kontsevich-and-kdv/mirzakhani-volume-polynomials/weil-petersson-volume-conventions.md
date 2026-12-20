# Weil–Petersson volume and the generic stabilizer

Let $g\ge 0$, $n\ge 1$, $2g-2+n>0$, and $L_i\ge 0$. Put $d=3g-3+n$.
Choose a pants decomposition. Write $\ell_j$ for the length of the
geodesic representing the $j$-th internal cutting curve and $\tau_j$
for the Fenchel–Nielsen twist coordinate, measured in length units.
Only the $d$ internal curves contribute coordinates: the labeled
boundary lengths are fixed.

In Wright's convention the Weil–Petersson form and the topological
volume are

$$
\omega_{\mathrm{WP}}=\sum_{j=1}^{d}d\ell_j\wedge d\tau_j,
\qquad W_{g,n}(L)=\int_{\mathcal M_{g,n}(L)}
\frac{\omega_{\mathrm{WP}}^{d}}{d!}.
$$

The form is specified by its pullback in these coordinates on
Teichmüller space. Write $V_{g,n}$ for the stack volume, weighting by
stabilizers. Use the same two-form for both volumes.

## Remarks

The source's claims beyond the statement above.

Wright (arXiv:1905.01753v2, p. 9, footnote 1; p. 16, footnote 3)
notes that for $n\ge 1$ the two volumes agree except at $(g,n)=(1,1)$.
There the generic involution gives $V_{1,1}(L)=W_{1,1}(L)/2$.
This factor comes from the stabilizer, not from rescaling the form.

## Expansion

Construct the marked space and the quotient by changes of marking that
preserve each label, including local finite group actions at cusp surfaces.
Construct the length and twist charts, establish invariance under
changes of marking, and define integration on the quotient with and
without the generic stabilizer weight.

## Depends on

- [Moduli of bordered hyperbolic surfaces with prescribed lengths](moduli-of-bordered-hyperbolic-surfaces.md)
- [Symplectic manifold and symplectomorphism](../../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)

## Sources

- Alex Wright, [*A tour through Mirzakhani's work on moduli spaces of Riemann surfaces*](https://arxiv.org/abs/1905.01753v2), arXiv:1905.01753v2, 11 February 2020, §§2.6–2.8, pp. 7–9, especially footnote 1 on p. 9; footnote 3 on p. 16 and §7.3, p. 19. The arXiv listing, read 20 December 2026, records acceptance by the Bulletin of the AMS.
