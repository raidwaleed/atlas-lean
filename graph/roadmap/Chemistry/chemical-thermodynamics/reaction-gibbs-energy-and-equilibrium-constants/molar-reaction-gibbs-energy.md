# Molar reaction Gibbs energy

The molar reaction Gibbs energy of a reaction is $\Delta_rG=\sum_i\nu_i\mu_i$, per unit advancement of the reaction as written, with the chemical potential of each species taken in the phase where the species is.

Consider a reaction among finitely many species $i$ with real stoichiometric numbers $\nu_i$, positive for
products and negative for reactants. Let $\mu_i$ be the chemical potential (J mol$^{-1}$) of species $i$ in
the phase where it is; for a charged species this is its electrochemical potential at the inner electric
potential of that phase. A species that takes part in several phases is indexed separately in each of them.
The **molar reaction Gibbs energy** is

$$\Delta_rG=\sum_i\nu_i\mu_i ,$$

and $-\Delta_rG$ is the **affinity** of the reaction. Both are in J mol$^{-1}$.

Let the species have [relative activities](chemical-potential-in-terms-of-relative-activity.md) $a_i>0$ at the
temperature $T>0$, standard chemical potentials $\mu_i^\circ(T)$ for chosen standard states, and integer
charge numbers $z_i$, and let $\phi_i$ be the inner electric potential of the phase of species $i$. With the
gas constant $R$ and the Faraday constant $F$, $\mu_i=\mu_i^\circ(T)+RT\ln a_i+z_iF\phi_i$, so

$$\Delta_rG=\sum_i\nu_i\bigl(\mu_i^\circ(T)+RT\ln a_i+z_iF\phi_i\bigr).$$

The potentials $\phi_i$ may differ from one species to another. $\Delta_rG$ depends on how the reaction
equation is written: scaling every $\nu_i$ by a real number $c$ scales it by $c$.

See [Molar reaction Gibbs energy at zero inner potential, its standard value and the affinity](molar-reaction-gibbs-energy-2.md)
for the case without electrical terms and for the standard molar reaction Gibbs energy $\Delta_rG^\circ$.

## Context

Undergraduate chemical thermodynamics. In a galvanic cell the chemical potentials of ions are taken at the electric potential of their own phase; this gives the molar reaction Gibbs energy of the cell reaction.

## Depends on

- [Chemical potential in terms of relative activity](chemical-potential-in-terms-of-relative-activity.md)

## Proof depends on

None.

## Expansion

A definition. Interpretation (not part of the definition): for a closed system whose amounts change only through this reaction, $n_i=n_i^{(0)}+\nu_i\xi$ ([amounts after advancing by an extent](../../amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/amount-after-extents.md)), and if $G(T,p,n)$ is differentiable with $\mu_i=\partial G/\partial n_i$ at fixed $T,p$ and other amounts, the chain rule gives $\Delta_rG=(\partial G/\partial\xi)_{T,p}$ and, if also $\partial G/\partial T=-S$ and $\partial G/\partial p=V$, each at fixed other variables, $dG=-S\,dT+V\,dp+\Delta_rG\,d\xi$ (DeVoe Eqs. 11.7.1–11.7.3).

## Sources

- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, Chemistry LibreTexts edition, Section 11.8.1, Eq. 11.8.3 (standard molar reaction Gibbs energy), with $\Delta_rG=\sum_i\nu_i\mu_i$ as used in Eq. 11.8.2. [Section 11.8.1](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant)
- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, Chemistry LibreTexts edition, Section 11.7, Eqs. 11.7.1–11.7.3 (derivative with respect to the advancement in a closed system) and the definition of the affinity. [Section 11.7](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.07%3A_Gibbs_Energy_and_Reaction_Equilibrium)
