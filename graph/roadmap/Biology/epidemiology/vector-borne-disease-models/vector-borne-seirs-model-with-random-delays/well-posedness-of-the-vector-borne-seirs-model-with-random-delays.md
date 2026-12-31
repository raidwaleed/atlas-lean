# Well-posedness of the vector-borne SEIRS model with random delays

Consider the vector-borne SEIRS model with random delays: natural death rate $\mu > 0$ of the hosts, host birth rate $B = \mu$, disease death rate $d \ge 0$, recovery rate $\alpha \ge 0$, vector death rate $\mu_v \ge 0$, effective contact rate $\beta > 0$, initial time $t_0 \ge 0$, an incubation period $T_1$ in the vector with density $f_{T_1}$ on $[t_0, h_1]$, an incubation period $T_2$ in the host with density $f_{T_2}$ on $[t_0, h_2]$, an immunity period $T_3$ with density $f_{T_3}$ on $(t_0, \infty)$, and an incidence function $G$. See [Positive solution of the vector-borne SEIRS model with random delays](positive-solution-of-the-vector-borne-seirs-model-with-random-delays.md) for the equations, the conditions on the densities and the definition of a positive solution, and [Incidence function of the vector-borne SEIRS model](incidence-function-of-the-vector-borne-seirs-model.md) for the conditions on $G$.

Let $S_0, I_0 : (-\infty, t_0] \to (0, \infty)$ be continuous functions with $I_0$ bounded. Then there is exactly one pair of continuous functions $S, I : \mathbb{R} \to (0, \infty)$ such that $S = S_0$ and $I = I_0$ on $(-\infty, t_0]$ and such that $S$ and $I$ have at every $t \ge t_0$ the right derivatives given by the equations for $S$ and for $I$ of the model.

## Depends on

- [Positive solution of the vector-borne SEIRS model with random delays](positive-solution-of-the-vector-borne-seirs-model-with-random-delays.md)
- [Incidence function of the vector-borne SEIRS model](incidence-function-of-the-vector-borne-seirs-model.md)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

The proof solves the integral equations for $S$ and $I$ on short intervals, shows that $S$ and $I$ stay positive, and bounds them on every bounded interval. A good expansion

- gives each of these three steps a page of its own;
- compares the statement, which is derived here for continuous positive histories with $I$ bounded, with the source's result for its space of initial histories.

## Sources

- Divine Wanduku, "Some asymptotic properties of SEIRS models with nonlinear incidence and random delays", arXiv:1809.08951 (2018), Section 2 (model and Assumption 2.1, Definition 2.1) (not read; unverified), <https://doi.org/10.48550/arXiv.1809.08951>. Published version: Divine Wanduku, B. O. Oluyede, Nonlinear Analysis: Modelling and Control 25(3) (2020), 461–481, <https://doi.org/10.15388/namc.2020.25.16660>; locators above refer to the arXiv version. The form given here and its proof are derived here; the source's own well-posedness result is in Theorems 3.1–3.3 (not read; unverified).
