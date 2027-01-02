# Dual-site Langmuir isotherm

The dual-site Langmuir isotherm adds two independent [Langmuir](langmuir-isotherm.md) terms, modelling an adsorbent with two kinds of sites.

For pressure (fugacity) $P \ge 0$ the dual-site Langmuir loading is

$$
L(P) = M_1\frac{K_1P}{1+K_1P} + M_2\frac{K_2P}{1+K_2P},
$$

with site capacities $M_1, M_2 > 0$ and affinity constants $K_1, K_2 > 0$ (inverse pressure).

The same formula defines $L(P)$ for all real $M_1, K_1, M_2, K_2, P$, where a quotient with denominator $0$ has the value $0$. The physical model assumes the range above.

## Remarks

The source's claims beyond the statement above. For $M_1, M_2, K_1, K_2 > 0$ the following holds; the first three properties follow term by term. The function $L$ is strictly increasing on $P \ge 0$, tends to $M_1 + M_2$ as $P \to \infty$, and has the finite Henry constant
$L'(0) = M_1K_1 + M_2K_2$. For $K_1 = K_2$ it is a single Langmuir isotherm with capacity $M_1+M_2$ and the same affinity constant.

## Context

Graduate level. Dual-site fits are a common description of CO2 and hydrocarbon isotherms in metal–organic frameworks with strong open-metal sites plus weaker pore-wall sites, and they feed directly into [ideal adsorbed solution theory](ideal-adsorbed-solution-theory.md) because they obey Henry's law. The model is a fitted description; its two sites
need not correspond to crystallographically distinct sites.

## Sources

- C. M. Simon, B. Smit and M. Haranczyk, *pyIAST documentation*, sections "Competitive Langmuir adsorption" and "ModelIsotherm" (model list and `spreading_pressure`), [pyiast.readthedocs.io](https://pyiast.readthedocs.io/en/latest/)
