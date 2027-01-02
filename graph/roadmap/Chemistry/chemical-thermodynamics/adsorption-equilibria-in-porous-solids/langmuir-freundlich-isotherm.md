# Langmuir–Freundlich isotherm

The Langmuir–Freundlich isotherm adds a heterogeneity exponent $c$ to the [Langmuir law](langmuir-isotherm.md).

For pressure $p \ge 0$ the Langmuir–Freundlich loading is

$$
n(p) = \frac{a\,b\,p^{c}}{1 + b\,p^{c}},
$$

with maximal loading $a > 0$, affinity constant $b > 0$ and heterogeneity exponent $c > 0$. With $p$ in $\mathrm{kPa}$, the constant $b$ has the unit
$\mathrm{kPa}^{-c}$, so that $b\,p^c$ is dimensionless.

The same formula defines $n(p)$ for all real $a$, $b$, $c$ and $p$, with $0^0 = 1$, $0^c = 0$ for $c \ne 0$, $p^c = |p|^c\cos(\pi c)$ for $p < 0$, and the value $0$ where the denominator is $0$. The
physical model assumes the range above.

## Remarks

The source's claims beyond the statement above. For $a, b, c > 0$ the following holds. For $c = 1$ the loading is the loading form of the Langmuir isotherm, with capacity $a$ and affinity constant $b$. The function is strictly
increasing on $p \ge 0$, it is less than $a$ for every $p \ge 0$, and it tends to $a$ as $p \to \infty$. As $p \to 0^+$ one has $n(p) \sim a\,b\,p^c$. So the slope
at $p = 0^+$, the limit of $n(p)/p$, is infinite for $c < 1$, equals $a\,b$ for $c = 1$ and is zero for $c > 1$: there is a finite nonzero Henry constant exactly when $c = 1$.
With $b' = b^{1/c}$, in units of $\mathrm{kPa}^{-1}$, the term $b\,p^c$ is $(b'p)^c$; the literature also uses this form. The bound $n(p) < a$ and the slope $a\,b$ for $c = 1$ are derived here.

For $c \ne 1$ the slope at zero is not finite and nonzero. The source therefore calls the model thermodynamically inconsistent at low coverage and unsuitable as input to [ideal adsorbed solution theory](ideal-adsorbed-solution-theory.md) (pyIAST documentation, the FAQ entry named below; not read; unverified). The equations of that theory can still have a solution: for two components with $a = b = 1$, $c = 2$ and $f_1 = f_2 = 1$, the reference fugacities $2$ and $2$ and the fractions $1/2$ and $1/2$ solve them, with the loadings $2/5$ and $2/5$. This example is derived here.

## Context

Graduate level. The (dual-site) Langmuir–Freundlich fit is a common interpolant of measured CO2 isotherms of metal–organic frameworks before isosteric enthalpies are extracted.

## Sources

- A. Nuhnen and C. Janiak, "A practical guide to calculate the isosteric heat/enthalpy of adsorption via adsorption isotherms in metal–organic frameworks, MOFs", *Dalton Transactions* 49, 10295–10307 (2020), [doi.org](https://doi.org/10.1039/d0dt01784a), Eqn (4) and the remark on the form $(b\,p)^c$.
- C. M. Simon, B. Smit and M. Haranczyk, *pyIAST documentation*, sections "Competitive Langmuir adsorption" and "ModelIsotherm" (model list and `spreading_pressure`), [pyiast.readthedocs.io](https://pyiast.readthedocs.io/en/latest/), FAQ "Why don't you include the commonly-used Freundlich or Langmuir-Freundlich isotherms?".
