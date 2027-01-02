# Transformed Gibbs energy at specified pH

**Data.** Let $J$ be the finite set of species of an aqueous solution, among them the free hydrogen ion $\mathrm{H^+}$. Species $j$ has an integer atom count $N_{\mathrm H}(j)\ge0$, where $N_{\mathrm H}(\mathrm{H^+})=1$. Any magnesium species is an ordinary member of $J$. If no magnesium species is present, omit $\mathrm{Mg^{2+}}$ from $J$ rather than retaining it with zero amount.

The solution is in an equilibrium state with internal energy $U>0$, volume $V>0$ in litres and amounts $n_j>0$ in moles. Let $N_A>0$ be the Avogadro constant and $N_j=N_An_j$ the particle numbers. The state $(U,V,(N_j)_{j\in J})$ lies in the domain of an entropy function $S$ that satisfies the [equilibrium postulates](../fundamental-relation-of-thermodynamics/fundamental-relation.md). The [temperature](../fundamental-relation-of-thermodynamics/temp.md) $T$, which is positive, and the [pressure](../fundamental-relation-of-thermodynamics/press.md) $P$ are those that $S$ gives at this state, and $\mu_j=N_A\mu_j^{\mathrm{particle}}$ is the molar chemical potential of species $j$, where $\mu_j^{\mathrm{particle}}$ is its [chemical potential](../fundamental-relation-of-thermodynamics/chem-pot.md) per particle. The Gibbs energy of the state is $G=U-TS+PV$.

**Component amount.** The amount of the hydrogen component is the total amount of its atoms,

$$
n_c(\mathrm H)=\sum_{j\in J}N_{\mathrm H}(j)\,n_j .
$$

**Fixed free-ion potential.** Let $[\mathrm{H^+}]$ be the [molarity](../../solutions-and-aqueous-equilibria/concentration-units-of-solutions/molarity.md) $n_{\mathrm{H^+}}/V$ of the free hydrogen ion divided by $c^\circ=1\ \mathrm{mol\,L^{-1}}$, so $[\mathrm{H^+}]$ is dimensionless. Then $\mathrm{pH}=-\log_{10}[\mathrm{H^+}]$ uses the concentration, not the activity. Let $\Delta_fG^\circ(\mathrm{H^+})$ be the standard molar Gibbs energy of formation of the ion at the temperature $T$ and the ionic strength $I$ of the medium. By convention it is zero when $I=0$; this convention is not made for $I>0$. With the gas constant $R>0$, the medium fixes

$$
\mu(\mathrm{H^+})=\Delta_fG^\circ(\mathrm{H^+})-RT\ln(10)\,\mathrm{pH}.
$$

**Definition.** The transformed Gibbs energy of the state at specified pH, with pMg not specified, is

$$
G'=G-n_c(\mathrm H)\,\mu(\mathrm{H^+}).
$$

This is the pH-only variant of the [transformed Gibbs energy at specified pH and pMg](transformed-gibbs-energy-at-specified-ph-and-pmg.md): it omits the magnesium reservoir terms. See [Transformed chemical potential of a species at specified pH](transformed-chemical-potential-at-specified-ph.md) for the potentials $\mu_j'$ of the species in this variant.

## Remarks

The condition $U>0$ is part of the domain on which the equilibrium postulates are stated. The remark on states with $U\le0$ on the page [Transformed Gibbs energy at specified pH and pMg](transformed-gibbs-energy-at-specified-ph-and-pmg.md) holds for this variant too.

## Sources

- R. A. Alberty, A. Cornish-Bowden, R. N. Goldberg, G. G. Hammes, K. Tipton and H. V. Westerhoff, *Recommendations for terminology and databases for biochemical thermodynamics*, IUBMB Recommendations, Biophysical Chemistry 155 (2011) 89–103, <https://doi.org/10.1016/j.bpc.2011.03.007>. Section and equation numbers are those of the official IUBMB-hosted author manuscript (August 2010, 53 pages): Section 5 for the transform at specified pH.
