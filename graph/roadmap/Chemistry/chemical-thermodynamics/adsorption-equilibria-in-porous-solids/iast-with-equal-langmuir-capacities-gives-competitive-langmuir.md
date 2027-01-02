# IAST with equal Langmuir capacities gives competitive Langmuir adsorption

Let $n \ge 2$ components have the pure-component [Langmuir isotherms](langmuir-isotherm.md) $L_i(f) = MK_if/(1+K_if)$ in the fugacity $f$, with a
common saturation loading $M > 0$ and constants $K_i > 0$, all at one temperature on one adsorbent. Let $f_i > 0$ be the partial
fugacities of the bulk mixture (partial pressures for an ideal-gas bulk). Then [ideal adsorbed solution theory](ideal-adsorbed-solution-theory.md) (IAST) has
exactly one solution: the adsorbed fractions, the reference fugacities, the total loading and the loadings are all unique. Its loadings are

$$
N_i = M\,\frac{K_if_i}{1 + \sum_{j=1}^n K_jf_j} \qquad (i = 1, \dots, n),
$$

the competitive (extended) Langmuir model. For all components $i$ and $j$ the fugacity-normalized [adsorption selectivity](adsorption-selectivity.md) of $i$ over $j$ is
$K_i/K_j$, independent of composition and pressure.

## Remarks

The source's claims beyond the statement above. For arbitrary unequal capacities the conclusion fails in general. The following example is derived here. With unequal capacities $M_i$ the loadings can differ from $M_iK_if_i/(1+\sum_jK_jf_j)$, and the selectivity from $K_i/K_j$. An example, in any fixed
units, is $n = 2$ with $M_1 = 1$, $M_2 = 2$, $K_1 = K_2 = 1$, $f_1 = 3/2$ and $f_2 = 1/2$. The reference fugacities $3$ and $1$, the fractions $1/2$ and
$1/2$, the total loading $6/7$ and the loadings $3/7$ and $3/7$ solve the equations, while $M_1K_1f_1/(1+K_1f_1+K_2f_2) = 1/2$. The selectivity of the first component over
the second is $1/3$, while $K_1/K_2 = 1$.

## Proof sketch

For a Langmuir isotherm the integrand of the [reduced spreading pressure](reduced-spreading-pressure.md) is $MK_i/(1+K_if)$, so
$\Pi_i(P) = M\ln(1+K_iP)$ ([formula](reduced-spreading-pressure-langmuir.md)), and equal spreading pressures force $K_iP_i^0 = s$ for a common $s > 0$. Then
$x_i = f_i/P_i^0 = K_if_i/s$, and $\sum_ix_i = 1$ gives $s = \sum_jK_jf_j$. So there is at most one solution, and these values solve the equations.
Each $L_i(P_i^0)$ equals $Ms/(1+s)$, so $q_t = Ms/(1+s)$ and $N_i = x_iq_t = MK_if_i/(1+s)$.

## Context

Graduate level. This is an exactly solvable case of IAST, used to test IAST solvers and to read Langmuir affinity ratios as selectivities.

## Sources

- C. M. Simon, B. Smit and M. Haranczyk, *pyIAST documentation*, sections "Competitive Langmuir adsorption" and "ModelIsotherm" (model list and `spreading_pressure`), [pyiast.readthedocs.io](https://pyiast.readthedocs.io/en/latest/), section "Competitive Langmuir adsorption".
- R. Krishna and J. M. van Baten, "How Reliable Is the Ideal Adsorbed Solution Theory for the Estimation of Mixture Separation Selectivities in Microporous Crystalline Adsorbents?", *ACS Omega* 6, 15499–15513 (2021), [doi.org](https://doi.org/10.1021/acsomega.1c02136), Eqns (1)–(7).
