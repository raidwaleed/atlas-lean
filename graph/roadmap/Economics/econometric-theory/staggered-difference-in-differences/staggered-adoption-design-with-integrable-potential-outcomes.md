# Staggered-adoption panel design with integrable potential outcomes

Let $T \ge 2$ be an integer. The units $i$ form a probability space, and $\mathbb{P}$ and $\mathbb{E}$ refer to it. A **staggered-adoption panel design** over the periods $t \in \{1, \dots, T\}$ consists of:

- for each period $t$ a measurable binary treatment indicator $D_{it} \in \{0, 1\}$, with $D_{i1} = 0$ for every unit and irreversible treatment, $D_{it} \le D_{i,t+1}$ for every unit and every $t \lt T$. The **adoption cohort** of a unit is $G_i = \min\{t : D_{it} = 1\}$, with $G_i = \infty$ for a never-treated unit, one with $D_{it} = 0$ in every period. Never-treated units have positive probability, $\mathbb{P}(G_i = \infty) > 0$, and $\mathcal{G} \subseteq \{2, \dots, T\} \cup \{\infty\}$ is the set of all $g$ with $\mathbb{P}(G_i = g) > 0$;
- for each period $t$ and each $g \in \{1, \dots, T\} \cup \{\infty\}$ an integrable real-valued potential outcome $Y_{it}(g)$, the outcome of unit $i$ in period $t$ had it been first treated in period $g$, or never treated if $g = \infty$;
- **no anticipation:** $\mathbb{E}\bigl[Y_{it}(g) \mid G_i = g\bigr] = \mathbb{E}\bigl[Y_{it}(\infty) \mid G_i = g\bigr]$ for every $g \in \mathcal{G} \setminus \{\infty\}$ and every $t < g$ (Callaway and Sant'Anna's Assumption 3 with $\delta = 0$, without covariates);
- **parallel trends (never-treated comparison):** for every $g \in \mathcal{G} \setminus \{\infty\}$ and every $t \ge g$ (their Assumption 4 with $\delta = 0$, without covariates),

    $$
    \mathbb{E}\bigl[Y_{it}(\infty) - Y_{i,t-1}(\infty) \mid G_i = g\bigr] = \mathbb{E}\bigl[Y_{it}(\infty) - Y_{i,t-1}(\infty) \mid G_i = \infty\bigr].
    $$

## Remarks

The [staggered-adoption panel design](staggered-adoption-panel-and-parallel-trends.md) without integrability asks only for the conditional means that its definition uses. That page also defines the observed outcome and the group-time average treatment effects. This is not part of the formal statement.

## Sources

- Brantly Callaway and Pedro H. C. Sant’Anna, "Difference-in-Differences with multiple time periods", *Journal of Econometrics* 225(2):200–230, 2021, [doi:10.1016/j.jeconom.2020.12.001](https://doi.org/10.1016/j.jeconom.2020.12.001), Section 2 (Assumptions 1–4, pp. 202–206).
- Andrew Goodman-Bacon, "Difference-in-differences with variation in treatment timing", *Journal of Econometrics* 225(2):254–277, 2021, [doi:10.1016/j.jeconom.2021.03.014](https://doi.org/10.1016/j.jeconom.2021.03.014), Section 2 (pp. 255–257).
