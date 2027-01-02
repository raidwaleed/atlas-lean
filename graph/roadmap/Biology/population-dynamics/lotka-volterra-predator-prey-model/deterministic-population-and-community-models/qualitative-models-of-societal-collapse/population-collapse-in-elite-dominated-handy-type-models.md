# Population collapse along H$^*$ trajectories in HANDY-type models

Let $(B,C,E)$ be an [H$^*$ trajectory](h-star-trajectories-in-handy-type-models.md), with total food resources $B$, Commoners $C$ and Elites $E$. Then

$$
C(t)\to0\qquad\text{and}\qquad E(t)\to0\qquad\text{as }t\to\infty.
$$

See [H trajectories are H$^*$ trajectories](h-trajectories-are-h-star-trajectories.md) for trajectories of a differential equation to which this applies, and [Population collapse along positive trajectories of the Elite-dominated HANDY model](population-collapse-along-positive-trajectories-of-the-elite-dominated-handy-model.md) for an explicit model.

## Proof sketch

Take $\varepsilon,\delta>0$ from H$^*_2$. By H$_3$, $\log(E/C)$ is nondecreasing on $[0,\infty)$, so the fraction of Elites never declines. By H$^*_2$, $\log(E/C)$ grows at a rate above $\varepsilon$ whenever $|C'/C|\le\delta$.

Suppose first that $|C'/C|>\delta/2$ for all large $t$. By continuity $C'/C$ then keeps one sign for all large $t$, so $C$ tends to infinity or to $0$. Boundedness excludes the first case. In the second case H$_Z$ gives $E\to0$.

Otherwise $|C'/C|\le\delta/2$ at arbitrarily large times. By uniform continuity of $C'/C$, each such time starts an interval of a fixed length on which $|C'/C|\le\delta$. By H$^*_2$, $\log(E/C)$ gains at least a fixed positive amount on this interval. Since $\log(E/C)$ is nondecreasing, these gains add up and $E/C\to\infty$. Since $E$ is bounded, $C\to0$, and H$_Z$ gives $E\to0$.

## Remarks

The source's claims beyond the statement above. A generalized Barbashin–Krasovskii–LaSalle invariance principle handles the limit sets. The point is structural: under the regularity condition H$^*_1$, collapse follows from Elite domination (H$_3$) plus dependence on Commoners' labor (H$_Z$), together with H$^*_2$ and boundedness (H$_B$), not from the particular functional forms of HANDY.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Section 2 (H model, hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3, Propositions 4–5, Theorem 6 and Proposition 8, <https://doi.org/10.48550/arXiv.1908.02870>.
