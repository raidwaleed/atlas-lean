# Threshold of the seasonal brucellosis model with livestock vaccination

Use the livestock subsystem, the set $X=[0,\infty)^4$ and the disease-free state $P_0=(S^*,0,0,V^*)$ of the [seasonal model of brucellosis](seasonal-model-of-brucellosis-in-livestock-and-humans.md). Assume $\mu>0$. Nothing else is assumed beyond the ranges of the parameters on that page, and the parameters of the human equations play no part. Let

$$
F(t)=\beta(t)(S^*+\epsilon V^*)\begin{pmatrix}1&1\\0&0\end{pmatrix},\qquad W=\begin{pmatrix}\lambda+\mu&0\\-\lambda&\mu+f\end{pmatrix}.
$$

The $4$-periodic $F$ and the constant $W$, in the place of $V$ there, satisfy the assumptions of the [next-generation operator in a periodic environment](next-generation-operator-in-a-periodic-environment.md). Let $\mathcal R_0=\rho(L)$ be the reproduction number that they define.

1. If $\mathcal R_0<1$, then $P_0$ is globally asymptotically stable in $X$: every solution in $X$ tends to $P_0$, and for every neighbourhood $N$ of $P_0$ there is a neighbourhood $N'$ such that a solution in $X$ that is in $N'$ at any time $t_0$ is in $N$ for all $t\ge t_0$.
2. If $\mathcal R_0>1$, then $P_0$ is unstable in $X$: there is a neighbourhood $N$ of $P_0$ such that every neighbourhood of $P_0$ contains the value at time $0$ of a solution in $X$ that leaves $N$ at some positive time.

## Remarks

If $\beta$ is constant, then

$$
\mathcal R_0=\beta\,(S^*+\epsilon V^*)\Bigl(\frac{1}{\lambda+\mu}+\frac{\lambda}{(\lambda+\mu)(\mu+f)}\Bigr),
$$

the sum of the transmission during the exposed and the infected stage. The effective susceptible population $S^*+\epsilon V^*$ is at most $A/\mu$, its value without vaccination, with equality exactly if $A=0$, $\nu=0$ or $\epsilon=1$. With seasonal forcing $\mathcal R_0$ is defined by the periodic operator, and the theorem does not assume that this formula with the averaged rate gives its value. The theorem concerns the livestock subsystem only and says nothing about the human variables.

Global stability follows the Floquet comparison argument: livestock $S, V$ eventually lie below $S^* + \eta, V^* + \eta$, the $(E, I)$ subsystem is then bounded by a cooperative irreducible periodic linear system whose principal Floquet exponent is negative when $\mathcal{R}_0 < 1$, and $E, I \to 0$. Because humans are dead-end hosts, human brucellosis control reduces to reducing $\mathcal{R}_0$ in livestock (vaccination, culling, lowering $\alpha$), with human incidence tracking $\beta_h(t)(E + I)$.

## Depends on

- [Seasonal model of brucellosis in livestock and humans](seasonal-model-of-brucellosis-in-livestock-and-humans.md)
- [Next-generation operator and reproduction number in a periodic environment](next-generation-operator-in-a-periodic-environment.md)

## Proof depends on

- [The disease-free state bounds the livestock populations in the seasonal brucellosis model](disease-free-state-bounds-the-livestock-populations.md)
- [The periodic reproduction number and the Floquet multipliers of the infected subsystem](periodic-reproduction-number-by-floquet-multipliers.md), item 3
- [Comparison for linear systems with nonnegative off-diagonal entries](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/comparison-for-systems-with-nonnegative-off-diagonal-entries.md)
- [Uniform convergence of the linear Picard iterates](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/tendsto-uniformly-on-linear-picard-itera.md) and [continuity of the roots of a polynomial](../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md), for monodromy matrices that depend on a parameter
- [Shift invariance of the principal matrix solution of a periodic linear system](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md)
- [Powers of a matrix tend to zero exactly when its spectral radius is less than one](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/matrix-powers-tend-to-zero.md)
- [Perron eigenvector of a nonnegative matrix](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/perron-eigenvector-of-a-nonnegative-matrix.md)
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)

## Related results

- [Stability of a disease-free periodic solution of a periodic compartmental model](stability-of-a-disease-free-periodic-solution.md), the local statement for general models

## Expansion

The steps of the proof have pages, listed above. It remains to compare the statement with the cited theorem, in particular the ranges of the parameters and the set on which the stability is global.

## Sources

- P. Lou, L. Wang, X. Zhang, J. Xu, K. Wang, "Modelling Seasonal Brucellosis Epidemics in Bayingolin Mongol Autonomous Prefecture of Xinjiang, China, 2010–2014", BioMed Research International (2016) 5103718, Section 2, matrices (10), and Section 3, Theorem 4, <https://doi.org/10.1155/2016/5103718> (not read; unverified), for the threshold.

The statement in this form and its proof are derived here.
