# Ordering of longwave fluxes by layer optical depths

Consider a column of $N\ge1$ isothermal layers without scattering, numbered upwards from a black surface, in one spectral band. Level $0$ is the surface, and level $j$ is the top of layer $j$. Let $B_s$ be the surface source, $B_j$ the source of layer $j$ and $C$ the downward intensity entering at the top; these are real numbers.

Fix finitely many bins $g$ with weights $w_g\ge0$, the same bins in every layer, and finitely many directions $q$ with cosines $0<\mu_q\le1$ and weights $a_q\ge0$. Let layer $j$ have vertical optical depth $\tau_{j,g}\ge0$ in bin $g$. For each bin and direction set $t_{j,g,q}=e^{-\tau_{j,g}/\mu_q}$ and define the upward and downward intensities by

$$
I^\uparrow_{0,g,q}=B_s,\qquad I^\uparrow_{j,g,q}=t_{j,g,q}\,I^\uparrow_{j-1,g,q}+(1-t_{j,g,q})\,B_j,
$$

$$
I^\downarrow_{N,g,q}=C,\qquad I^\downarrow_{j-1,g,q}=t_{j,g,q}\,I^\downarrow_{j,g,q}+(1-t_{j,g,q})\,B_j
$$

for $1\le j\le N$. The fluxes at level $j$ are

$$
F^\uparrow_j=\sum_{g,q}w_g\,a_q\,I^\uparrow_{j,g,q},\qquad F^\downarrow_j=\sum_{g,q}w_g\,a_q\,I^\downarrow_{j,g,q}.
$$

Take a second column with the same $N$, $B_s$, $B_j$, $C$, bins, directions and weights, and with optical depths $\tilde\tau_{j,g}\ge\tau_{j,g}$ for every layer $j$ and bin $g$. Write $\tilde F^\uparrow_j$ and $\tilde F^\downarrow_j$ for its fluxes. If the sources do not increase with height,

$$
B_s\ge B_1\ge\cdots\ge B_N\ge C,
$$

then at every level $0\le j\le N$

$$
\tilde F^\uparrow_j\le F^\uparrow_j,\qquad \tilde F^\downarrow_j\ge F^\downarrow_j,\qquad \tilde F^\uparrow_j-\tilde F^\downarrow_j\le F^\uparrow_j-F^\downarrow_j.
$$

If instead $B_s\le B_1\le\cdots\le B_N\le C$, all three inequalities are reversed.

## Depends on

- [Explicit solution of the nonscattering transfer equation](../radiative-transfer-without-scattering/explicit-form.md), for the intensity leaving a layer with constant source

## Proof depends on

None.

## Sources

- The comparison is derived here.
- A. A. Lacis and V. Oinas, [*A Description of the Correlated k Distribution Method for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in Vertically Inhomogeneous Atmospheres*](https://www.giss.nasa.gov/pubs/docs/1991/1991_Lacis_la01100t.pdf), J. Geophys. Res. 96 (1991) (not read; unverified), for the use of common bins in all layers and the sum of layer emission and transmission.
