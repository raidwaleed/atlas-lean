# The disease-free state bounds the livestock populations in the seasonal brucellosis model

Use the livestock subsystem, the set $X=[0,\infty)^4$ and the disease-free state $P_0=(S^*,0,0,V^*)$ of the [seasonal model of brucellosis](seasonal-model-of-brucellosis-in-livestock-and-humans.md), and put

$$
M=\begin{pmatrix}-(\mu+\nu)&\delta\\ \nu&-(\mu+\delta)\end{pmatrix}.
$$

Assume $\mu>0$. Nothing else is assumed beyond the ranges of the parameters on that page, and the parameters of the human equations play no part.

1. For every $t_0\in\mathbb R$ and every point of $X$ there is exactly one solution on $[t_0,\infty)$ with this value at $t_0$. It stays in $X$, and $S+E+I+V$ is at most the larger of its value at $t_0$ and $A/\mu$.
2. $P_0$ is the only equilibrium with $E=I=0$. The matrix $M$ has the eigenvalues $-\mu$ and $-(\mu+\nu+\delta)$. So all solutions with $E=I=0$ tend to $P_0$, which is globally asymptotically stable for the system with $E=I=0$.
3. For every solution in $X$ and all $t\ge t_0$, entrywise,

    $$
    \begin{pmatrix}S(t)-S^*\\ V(t)-V^*\end{pmatrix}\le e^{(t-t_0)M}\begin{pmatrix}S(t_0)-S^*\\ V(t_0)-V^*\end{pmatrix}.
    $$

    So $\limsup_{t\to\infty}S(t)\le S^*$ and $\limsup_{t\to\infty}V(t)\le V^*$.

## Depends on

- [Seasonal model of brucellosis in livestock and humans](seasonal-model-of-brucellosis-in-livestock-and-humans.md)

## Proof depends on

- [Comparison for linear systems with nonnegative off-diagonal entries](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/comparison-for-systems-with-nonnegative-off-diagonal-entries.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md), for the existence of the solutions on $[t_0,\infty)$

## Expansion

Compare the statement with the lemmas of the cited article. No further steps need pages.

## Sources

- P. Lou, L. Wang, X. Zhang, J. Xu, K. Wang, "Modelling Seasonal Brucellosis Epidemics in Bayingolin Mongol Autonomous Prefecture of Xinjiang, China, 2010–2014", BioMed Research International (2016) 5103718, Section 2, Lemmas 1–2, <https://doi.org/10.1155/2016/5103718> (not read; unverified), for the disease-free equilibrium and the bounds.

The statement in this form and its proof are derived here.
