# Transformed Gibbs energy at specified pH and pMg

**Data.** Let $J$ be the finite set of species of an aqueous solution, among them the free hydrogen ion $\mathrm{H^+}$ and the free magnesium ion $\mathrm{Mg^{2+}}$. Species $j$ has integer atom counts $N_{\mathrm H}(j)\ge0$ and $N_{\mathrm{Mg}}(j)\ge0$, where

$$
N_{\mathrm H}(\mathrm{H^+})=1,\quad N_{\mathrm{Mg}}(\mathrm{H^+})=0,\quad N_{\mathrm H}(\mathrm{Mg^{2+}})=0,\quad N_{\mathrm{Mg}}(\mathrm{Mg^{2+}})=1 .
$$

The solution is in an equilibrium state with internal energy $U>0$, volume $V>0$ in litres and amounts $n_j>0$ in moles. Let $N_A>0$ be the Avogadro constant and $N_j=N_An_j$ the particle numbers. The state $(U,V,(N_j)_{j\in J})$ lies in the domain of an entropy function $S$ that satisfies the [equilibrium postulates](../fundamental-relation-of-thermodynamics/fundamental-relation.md). The [temperature](../fundamental-relation-of-thermodynamics/temp.md) $T$, which is positive, and the [pressure](../fundamental-relation-of-thermodynamics/press.md) $P$ are those that $S$ gives at this state, and $\mu_j=N_A\mu_j^{\mathrm{particle}}$ is the molar chemical potential of species $j$, where $\mu_j^{\mathrm{particle}}$ is its [chemical potential](../fundamental-relation-of-thermodynamics/chem-pot.md) per particle. The Gibbs energy of the state is $G=U-TS+PV$.

**Component amounts.** The amounts of the hydrogen and magnesium components are the total amounts of these atoms,

$$
n_c(\mathrm H)=\sum_{j\in J}N_{\mathrm H}(j)\,n_j,\qquad n_c(\mathrm{Mg})=\sum_{j\in J}N_{\mathrm{Mg}}(j)\,n_j .
$$

**Fixed free-ion potentials.** For a free ion $\mathrm B$, let $[\mathrm B]$ be its [molarity](../../solutions-and-aqueous-equilibria/concentration-units-of-solutions/molarity.md) $n_{\mathrm B}/V$ divided by $c^\circ=1\ \mathrm{mol\,L^{-1}}$, so $[\mathrm B]$ is dimensionless. Then $\mathrm{pH}=-\log_{10}[\mathrm{H^+}]$ and $\mathrm{pMg}=-\log_{10}[\mathrm{Mg^{2+}}]$ use concentrations, not activities. Let $\Delta_fG^\circ(\mathrm{H^+})$ and $\Delta_fG^\circ(\mathrm{Mg^{2+}})$ be the standard molar Gibbs energies of formation of the two ions at the temperature $T$ and the ionic strength $I$ of the medium. By convention the first is zero when $I=0$; this convention is not made for $I>0$. With the gas constant $R>0$, the medium fixes

$$
\mu(\mathrm{H^+})=\Delta_fG^\circ(\mathrm{H^+})-RT\ln(10)\,\mathrm{pH},\qquad \mu(\mathrm{Mg^{2+}})=\Delta_fG^\circ(\mathrm{Mg^{2+}})-RT\ln(10)\,\mathrm{pMg}.
$$

**Definition.** The transformed Gibbs energy of the state at specified pH and pMg is

$$
G'=G-n_c(\mathrm H)\,\mu(\mathrm{H^+})-n_c(\mathrm{Mg})\,\mu(\mathrm{Mg^{2+}}).
$$

See [Transformed chemical potential of a species at specified pH and pMg](transformed-chemical-potential-at-specified-ph-and-pmg.md) for the potentials $\mu_j'$ of the species, [Transformed chemical potentials of the free hydrogen and magnesium ions](transformed-potentials-of-the-free-hydrogen-and-magnesium-ions.md) for their values at the two free ions, and [Transformed Gibbs energy as a sum over species](transformed-gibbs-energy-as-a-sum-over-species.md) for $G'$ in terms of the $\mu_j'$.

## Remarks

The condition $U>0$ is part of the domain on which the equilibrium postulates are stated. For a state with $U\le0$ in the domain of a differentiable homogeneous fundamental relation, with $T>0$ and $U=TS-PV+\sum_{j\in J}\mu_jn_j$, the component amounts, the fixed potentials, $G'$ and $\mu_j'$ are defined by the same formulas. Then $G'=\sum_{j\in J}\mu_j'\,n_j$, and if $\mu_{\mathrm{H^+}}=\mu(\mathrm{H^+})$ and $\mu_{\mathrm{Mg^{2+}}}=\mu(\mathrm{Mg^{2+}})$, then $\mu'_{\mathrm{H^+}}=\mu'_{\mathrm{Mg^{2+}}}=0$: the computations on the pages on these two results do not use the sign of $U$. The same holds for the pH-only variant.

The source's claims beyond the statement above.

The transformed Gibbs energy is the partial Legendre transform of the Gibbs energy that subtracts, for hydrogen and for magnesium, the total amount of the element times the chemical potential of its free ion, which the medium keeps fixed. It makes pH and pMg independent variables of biochemical thermodynamics.

**pH-only variant.** At specified pH only, omit the magnesium term: $G'=G-n_c(\mathrm H)\,\mu(\mathrm{H^+})$. If no magnesium species is present, omit $\mathrm{Mg^{2+}}$ from $J$ rather than retaining it with zero amount.

**Sign convention.** Both exchanged terms are subtracted. The 2011 manuscript prints its magnesium transform with $+\,n_c(\mathrm{Mg})\mu(\mathrm{Mg^{2+}})$. With that sign the transformed potential of a free magnesium ion whose chemical potential is $\mu(\mathrm{Mg^{2+}})$ would be $2\mu(\mathrm{Mg^{2+}})$, which is zero only if $\mu(\mathrm{Mg^{2+}})=0$, and the reciprocal relation printed in the same section would change sign. The minus sign is the one consistent with that manuscript's pH transform and with that relation, and the 1994 recommendations print the two-reservoir transform and the transformed species potentials with both terms subtracted.

Holding further component potentials fixed, such as that of solvent water or of coenzymes, gives the 2011 manuscript's further transformed Gibbs energies $G''$; those transforms are not part of this page.

## Sources

- R. A. Alberty, A. Cornish-Bowden, R. N. Goldberg, G. G. Hammes, K. Tipton and H. V. Westerhoff, *Recommendations for terminology and databases for biochemical thermodynamics*, IUBMB Recommendations, Biophysical Chemistry 155 (2011) 89–103, <https://doi.org/10.1016/j.bpc.2011.03.007>. Section and equation numbers are those of the official IUBMB-hosted author manuscript (August 2010, 53 pages), <https://iubmb.qmul.ac.uk/thermod2/BiochemThermodynamics.pdf>: Section 3, equations (3-1)–(3-4) for Legendre transforms and $G=\sum\mu_jn_j$; Section 5, equations (5-1) and (5-3); Section 7, equation (7-12) for the magnesium transform and equations (7-14) and (7-16) for the further transforms.
- R. A. Alberty, A. Cornish-Bowden, Q. H. Gibson, R. N. Goldberg, G. G. Hammes, W. Jencks, K. F. Tipton, R. Veech, H. V. Westerhoff and E. C. Webb (IUPAC–IUBMB Panel on Biochemical Thermodynamics), *Recommendations for nomenclature and tables in biochemical thermodynamics* (Recommendations 1994), Pure Appl. Chem. 66 (1994) 1641–1666, reprinted in Eur. J. Biochem. 240 (1996) 1–14. Equation numbers are those of the IUBMB web version, Section 5, <https://iubmb.qmul.ac.uk/thermod/noGreek/th5.html>: equations (46) and (48), with (47) and the concentration definitions of pH and pMg in Section 5.3.
