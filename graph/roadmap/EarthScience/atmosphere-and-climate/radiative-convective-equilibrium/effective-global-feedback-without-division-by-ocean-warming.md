# Effective global feedback without division by ocean warming

Fix an atmospheric model, a reference climate, sea ice cover and external forcing. Partition the surface into ice-free water, land and sea ice of areas $A>0$, $B\ge0$ and $C\ge0$, respectively. On a finite nonempty set $I$ of ice-free ocean cells let $a_i>0$ denote area and $x_i$ the sea surface temperature change, with $A=\sum_i a_i$ and $x\in\mathbb R^I$. Write $m$ for their area-weighted mean warming, and $\ell,s$ for the mean surface temperature changes over land and sea ice. The global mean surface temperature change $T$ is

$$
m=\frac{\sum_i a_i x_i}{A},\qquad
T=\frac{Am+B\ell+Cs}{A+B+C}.
$$

A region of zero area contributes zero without requiring a mean for it. Fixing the area covered by ice does not set the ice surface temperature change to zero.

On time scales of a month or more, suppose the change $Y$ in globally averaged net downward radiative flux at the top of the atmosphere is an instantaneous linear response $L(x)$ to the ocean pattern. Define $G_i=A L(e_i)/a_i$, where $e_i$ warms cell $i$ alone by one unit. For $T\ne0$ the effective global feedback is

$$
R=\frac{Y}{T}=\frac{\sum_i a_i G_i x_i}{A T}.
$$

This ratio is defined even if $m=0$. Only for $m\ne0$ and $T\ne0$ may it be written as $(Y/m)(m/T)$. No ocean-normalized response is assigned at $m=0$, and no global ratio is assigned at $T=0$. With the land and ice contributions fixed, equal $T$ implies equal $Y$ for every pair of patterns in $\mathbb R^I$ if and only if all the $G_i$ are equal.

Two other slopes need not equal $R$:

- Along a differentiable path $u\mapsto(x(u),T(u))$ at fixed control, the limiting ratio of flux and temperature increments is $L(x'(u))/T'(u)$ when $T'(u)\ne0$.
- On a specified nonempty finite window of equally weighted pairs $(T_j,Y_j)$, the least-squares slope of $Y$ on $T$ with an intercept is

    $$
    \frac{\sum_j(T_j-\bar T)(Y_j-\bar Y)}{\sum_j(T_j-\bar T)^2}
    =\frac{\operatorname{Cov}(T,Y)}{\operatorname{Var}(T)}
    $$

    when $T$ varies. The bars, covariance and variance use the uniform distribution on that window. If $T$ is constant, the fit does not identify a slope.

## Depends on

- [Green’s-function flux response to an ocean warming pattern](ocean-warming-pattern-response.md)
- [Linear climate feedback decomposition and feedback gain](linear-climate-feedback-decomposition.md): take downward flux as positive and hold external forcing fixed.
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Centered cross-product sum](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/sxy.md)

## Proof depends on

- [Derivative within a set of a finite sum](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-of-a-finite-sum.md): take the whole parameter line.
- [Unique least-squares line](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/ols-unique-minimizer-iff.md)
- [Least-squares slope](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/ols-slope.md): use the quotient only for positive predictor variance.

## Sources

The normalization, pattern comparison and distinction between slopes are derived here. The references give context for the conventions.

- J. Bloch-Johnson et al., [*The Green’s Function Model Intercomparison Project (GFMIP) Protocol*](https://centaur.reading.ac.uk/115194/), J. Adv. Model. Earth Syst. 16 (2024), e2023MS003700. For global feedback, §1, p. 2 (not read; unverified). For the ocean domain and flux estimate, §2, pp. 4–7, in particular (5) (not read; unverified).
- A. Modak and T. Mauritsen, [*Better-constrained climate sensitivity when accounting for dataset dependency on pattern effect estimates*](https://acp.copernicus.org/articles/23/7535/2023/acp-23-7535-2023.pdf), Atmos. Chem. Phys. 23 (2023), for feedback slopes and choice of experiments: §2, p. 7536 (not read; unverified), Fig. 1 on p. 7537 (not read; unverified), and §§3–4.1, pp. 7537–7539 (not read; unverified).
- S. C. Sherwood et al., [*An Assessment of Earth’s Climate Sensitivity Using Multiple Lines of Evidence*](https://agupubs.onlinelibrary.wiley.com/doi/10.1029/2019RG000678), Rev. Geophys. 58 (2020), e2019RG000678, §§3 and 5 (not read; unverified).
