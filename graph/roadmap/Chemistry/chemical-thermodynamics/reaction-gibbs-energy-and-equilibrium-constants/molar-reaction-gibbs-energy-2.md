# Molar reaction Gibbs energy at zero inner potential, its standard value and the affinity

Consider a reaction among finitely many species $i$ with real stoichiometric numbers $\nu_i$, positive for
products and negative for reactants. Let $R>0$ be the gas constant, $T$ the absolute temperature, and
$\mu_i^\circ(T)$ the standard chemical potential of species $i$, a function of the temperature that the choice
of standard state fixes. For activities $a=(a_i)_i$, the **molar reaction Gibbs energy at zero inner potential**,
the **standard molar reaction Gibbs energy** and the **affinity** are

$$\Delta_rG(T,a)=\sum_i\nu_i\bigl(\mu_i^\circ(T)+RT\ln a_i\bigr),\qquad
\Delta_rG^\circ(T)=\sum_i\nu_i\mu_i^\circ(T),\qquad
A(T,a)=-\Delta_rG(T,a).$$

All three are in J mol$^{-1}$, per unit advancement of the reaction as written. For a given reaction and given
standard states, $\Delta_rG^\circ$ depends on $T$ alone. The physical range is $T>0$ and $a_i>0$. The formulas
are read for all real $T$ and $a_i$, with $\ln 0=0$ and $\ln x=\ln|x|$ for $x<0$. An empty species sum is zero.

For $T>0$ these quantities satisfy:

1. If the activities are inferred from real numbers $\mu_i$ (J mol$^{-1}$) at zero inner potential,
   $a_i=\exp\bigl((\mu_i-\mu_i^\circ(T))/(RT)\bigr)$, then $\Delta_rG(T,a)=\sum_i\nu_i\mu_i$.
2. For all $a_i>0$ and every real $c$, replacing every $\nu_i$ by $c\nu_i$ multiplies $\Delta_rG$ and
   $\Delta_rG^\circ$ by $c$.

For all real $T$ and activities under the stated logarithm convention, scaling all stoichiometric numbers by
any real $c$ scales both energies by $c$, by linearity of the finite sums.

See [Chemical potential in terms of relative activity](chemical-potential-in-terms-of-relative-activity.md) for
the activity at any inner potential, and [Molar reaction Gibbs energy](molar-reaction-gibbs-energy.md) for the
sum $\sum_i\nu_i\mu_i$ over species at their own inner potentials.

## Remarks

The electrical term $z_iF\phi_i$ of the chemical potential vanishes for a neutral species at every inner
potential $\phi_i$, and for a charged species where $\phi_i=0$. The formula for $\Delta_rG$ therefore applies when
each species is neutral or in a phase of zero inner potential. This is not part of the definition.

## Sources

- H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition, §11.8.1, Eqs. (11.8.2)–(11.8.3), and §11.7, Eqs. (11.7.1)–(11.7.3) and the definition of reaction affinity.
