# Crossing point of the Marcus free-energy curves

Consider the Marcus two-parabola model with curvature $k > 0$, distinct centres $d_D, d_A \in \mathbb{R}$ and standard free energy change $\Delta G^\circ \in \mathbb{R}$. Let $G_D$ and $G_A$ be the [donor](marcus-donor-free-energy.md) and the [acceptor](marcus-acceptor-free-energy.md) free energy. For a solvent coordinate $q \in \mathbb{R}$ one has $G_D(q) = G_A(q)$ if and only if

$$
q = d_C = \frac{d_D + d_A}{2} + \frac{\Delta G^\circ}{k(d_A - d_D)}.
$$

So the two curves cross at exactly one point.

## Remarks

The source's claims beyond the statement above. With the [reorganization energy](marcus-reorganization-energy.md) $\lambda = \tfrac12 k(d_D - d_A)^2$ the crossing point is

$$
d_C = \frac{\Delta G^\circ}{2\lambda}(d_A - d_D) + \frac{d_A + d_D}{2}.
$$

The height of the crossing above the donor minimum is the [activation free energy](marcus-activation-free-energy.md).

## Proof sketch

The difference $G_A(q) - G_D(q) = \tfrac12 k\,[(d_A^2 - d_D^2) - 2q(d_A - d_D)] + \Delta G^\circ$ is affine in $q$ with the slope $-k(d_A - d_D) \ne 0$, so it has exactly one zero, and solving for $q$ gives $d_C$.

## Sources

- A. Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, Chemistry LibreTexts edition, Section 19.4 (Marcus Theory for Electron Transfer), Eq. 19.4.4. [Section 19.4](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Time-Dependent_Quantum_Mechanics_and_Spectroscopy_2025e_%28Tokmakoff%29/19%3A_Energy_and_Charge_Transfer/19.04%3A_Marcus_Theory_for_Electron_Transfer)
