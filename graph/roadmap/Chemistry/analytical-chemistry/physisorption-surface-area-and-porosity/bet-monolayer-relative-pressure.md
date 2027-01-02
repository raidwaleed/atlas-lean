# BET monolayer relative pressure

Let $n_m > 0$ and $C > 0$, and let

$$
n(x) = \frac{n_m\,C\,x}{(1-x)\,(1-x+Cx)}
$$

be the amount adsorbed at relative pressure $x$ on the [BET isotherm](bet-isotherm.md). For every $x$ with $0 < x < 1$,

$$
n(x) = n_m \quad\Longleftrightarrow\quad x = \frac{1}{1+\sqrt{C}} .
$$

## Proof sketch

(outline; not compared with the source's proof)

On $0 < x < 1$, $n(x) = n_m$ is $Cx = (1-x)^2 + Cx(1-x)$, i.e. $Cx^2 = (1-x)^2$. Since $x > 0$ and $1 - x > 0$,
taking positive square roots gives $\sqrt{C}\,x = 1 - x$, so $x = 1/(1+\sqrt{C})$; at $x = 0$ the amount is
$0 \ne n_m$.

## Remarks

The source's claims beyond the statement above. Write $x_m = 1/(1+\sqrt{C})$. Since $\sqrt{C} > 0$, $x_m \in (0,1)$, and
at $x = 0$ the amount is $n(0) = 0 \ne n_m$; so $x_m$ is the only $x \in [0,1)$ with $n(x) = n_m$. In particular
$x_m = 1/2$ for $C = 1$, and $x_m$ decreases toward $0$ as $C$ grows.

This is the model-side relative pressure of monolayer completion; a measured isotherm can reach the fitted $n_m$ at a
different relative pressure, and comparing the two is an additional consistency check.

## Context

Undergraduate level. The model-side monolayer pressure is compared with the measured crossing when BET areas of microporous frameworks are screened.

## Sources

- M. Thommes, K. Kaneko, A. V. Neimark, J. P. Olivier, F. Rodriguez-Reinoso, J. Rouquerol and K. S. W. Sing, "Physisorption of gases, with special reference to the evaluation of surface area and pore size distribution (IUPAC Technical Report)", *Pure and Applied Chemistry* 87, 1051–1069 (2015), [doi.org](https://doi.org/10.1515/pac-2014-1117), Section 5.1.1, Eqn (4).
- E. Bell, D. Morris, M. A. Sadeghi and J. Gostick, "BEaTmap: Simplified Rigorous BET Analysis of Isothermal Adsorption Data", *Journal of Open Research Software* (2024), [doi.org](https://doi.org/10.5334/jors.403), consistency criterion 4, which solves their Eq. (1) for $P/P_o$ at $n = n_m$;
  the closed form $1/(1+\sqrt{C})$ is that solution, derived in the proof sketch.
