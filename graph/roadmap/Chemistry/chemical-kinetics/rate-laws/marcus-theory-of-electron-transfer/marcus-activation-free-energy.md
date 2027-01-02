# Marcus activation free energy

Consider the Marcus two-parabola model with curvature $k > 0$, distinct centres $d_D, d_A \in \mathbb{R}$ and standard free energy change $\Delta G^\circ \in \mathbb{R}$. Let $G_D$ be the [donor free energy](marcus-donor-free-energy.md), $\lambda = \tfrac12 k(d_D - d_A)^2 > 0$ the [reorganization energy](marcus-reorganization-energy.md) and

$$
d_C = \frac{d_D + d_A}{2} + \frac{\Delta G^\circ}{k(d_A - d_D)}
$$

the [crossing point of the two free-energy curves](marcus-free-energy-crossing.md). The *activation free energy* is $\Delta G^\ddagger = G_D(d_C) - G_D(d_D)$, the height of the crossing above the donor minimum. Then

$$
\Delta G^\ddagger = \frac{(\Delta G^\circ + \lambda)^2}{4\lambda}.
$$

## Remarks

The source's claims beyond the statement above. Another form is $\Delta G^\ddagger = \frac{\lambda}{4}\bigl(1 + \frac{\Delta G^\circ}{\lambda}\bigr)^2$. So $\Delta G^\ddagger \ge 0$, with $\Delta G^\ddagger = 0$ exactly when $-\Delta G^\circ = \lambda$. For a self-exchange reaction, with $\Delta G^\circ = 0$, one has $\Delta G^\ddagger = \lambda/4$.

With electrostatic work terms $w^r, w^p$ for bimolecular reactions, $\Delta G^\circ$ is replaced by $\Delta G^\circ + w^p - w^r$, and $w^r$ is added to the barrier (Bertini et al., Eqs. 6.17–6.18).

## Proof sketch

Since $k(d_A - d_D)^2 = 2\lambda$, one has $d_C - d_D = \frac{d_A - d_D}{2} + \frac{\Delta G^\circ}{k(d_A - d_D)} = (d_A - d_D)\,\frac{\Delta G^\circ + \lambda}{2\lambda}$. So $\Delta G^\ddagger = \tfrac12 k(d_C - d_D)^2 = \lambda\,\frac{(\Delta G^\circ + \lambda)^2}{4\lambda^2}$ (Tokmakoff, Eq. 19.4.5).

## Context

Graduate physical chemistry; the central formula of Marcus theory.

## Sources

- A. Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, Chemistry LibreTexts edition, Section 19.4 (Marcus Theory for Electron Transfer), Eqs. 19.4.4–19.4.5. [Section 19.4](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Time-Dependent_Quantum_Mechanics_and_Spectroscopy_2025e_%28Tokmakoff%29/19%3A_Energy_and_Charge_Transfer/19.04%3A_Marcus_Theory_for_Electron_Transfer)
- I. Bertini, H. B. Gray, S. J. Lippard and J. S. Valentine, *Bioinorganic Chemistry*, University Science Books, 1994, Chemistry LibreTexts edition, Section 6.8 (Marcus Theory), Eqs. 6.17–6.18 (barrier with work terms). [Section 6.8](https://chem.libretexts.org/Bookshelves/Inorganic_Chemistry/Book3A_Bioinorganic_Chemistry_%28Bertini_et_al.%29/06%3A_Electron_Transfer/6.08%3A_Marcus_Theory)
