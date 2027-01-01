# SEAIR model on a weighted mobility graph

Let finitely many cities $x$ carry mobility weights $\omega(x,y) \ge 0$, the flow from city $y$ to city $x$, with $\omega(x,x) = 0$. For a function $f$ on the cities, the discrete Laplacian and the travel-contact operator are

$$\Delta_\omega f(x) = \sum_y \big(\omega(x,y) f(y) - \omega(y,x) f(x)\big), \qquad \nabla_\omega f(x) = \sum_y \omega(x,y) f(y),$$

where the sums run over all cities, a city $y$ that is not a neighbour of $x$ having $\omega(x,y) = \omega(y,x) = 0$.

The *SEAIR model* on this graph is the following system of differential equations for the numbers $S, E, A, I, R$ of susceptible, exposed, asymptomatic, symptomatic and removed individuals of each city, with $N = S + E + A + I + R$. Its constant parameters are the transmission rate $\beta$, the relative infectiousness $\xi$ of asymptomatics, the incubation rate $\sigma$, the symptomatic fraction $\theta$, the removal rates $\gamma_A, \gamma_I$, the fraction $\varepsilon$ of symptomatics able to travel and the in-transit transmission rate $\beta^* = k\beta$.

$$\partial_t S = \Delta_\omega S - \beta^*\nabla_\omega(\varepsilon I + \xi A) - \beta S\frac{I + \xi A}{N},$$

$$\partial_t E = \Delta_\omega E + \beta^*\nabla_\omega(\varepsilon I + \xi A) + \beta S\frac{I + \xi A}{N} - \sigma E,$$

$$\partial_t A = \Delta_\omega A + (1-\theta)\sigma E - \gamma_A A,$$

$$\partial_t I = \varepsilon\Delta_\omega I + \theta\sigma E - \gamma_I I,$$

$$\partial_t R = \Delta_\omega R + \gamma_A A + \gamma_I I.$$

In a city with $N = 0$ the term $\beta S(I + \xi A)/N$ is read as $0$. The definition makes sense for all real weights and parameters.

See [Next-generation reproduction number of an SEAIR model on a weighted mobility graph](next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md) and [Total population and disease-free equilibrium of the SEAIR mobility model](total-population-and-disease-free-equilibrium-of-the-seair-mobility-model.md).

## Remarks

The source's claims beyond the statement above. The in-transit transmission rate is taken to be elevated, $\beta^* > \beta$; the definition above holds for every real $k$.

## Sources

- J. Ge, D. He, Z. Lin and H. Zhu, "Four-tier response system and spatial propagation of COVID-19 in China by a network model", arXiv:2008.08152 (2020), Section 2 (weighted network model and graph operators), <https://doi.org/10.48550/arXiv.2008.08152>.
