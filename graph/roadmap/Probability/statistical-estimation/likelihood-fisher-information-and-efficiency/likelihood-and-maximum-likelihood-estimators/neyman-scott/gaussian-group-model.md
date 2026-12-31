# Gaussian groups with incidental means

Let $n\ge1$ and $T\ge2$ be integers, let $\alpha_1,\ldots,\alpha_n\in\mathbb R$ and let $\sigma^2>0$. Let $Y_{it}$, for $1\le i\le n$ and $1\le t\le T$, be real random variables on one probability space. They are said to follow the Neyman–Scott model with group means $\alpha_i$ and common variance $\sigma^2$ when the errors $U_{it}$ in

$$
Y_{it}=\alpha_i+U_{it}
$$

are mutually independent over all $nT$ pairs $(i,t)$ and each has the Gaussian law $N(0,\sigma^2)$. Here a random variable is a function that is equal almost everywhere to a measurable function, and independence and laws are those of the measurable functions.

See [Sum of squares about the mean of one group](sum-of-squares-about-one-group-mean.md) and [Likelihood of one Gaussian group](gaussian-group-likelihood.md) for two notions that belong to one group.

## Remarks

There are $n$ groups of the common size $T$. The means $\alpha_i$ are separate nuisance parameters, and the parameter of interest is $\sigma^2$. When $n$ increases at fixed $T$, each new group brings one more unknown mean. This is not part of the definition.

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=17), Journal of Econometrics 235(2) (2023), 1215–1238, Example 6.1, p. 1219, and Appendix B.1, (B.1), p. 1230, for the model conditional on the group effect.
- R. Koenker, [*Incidental Parameters and Dynamic Bias in Panel Data*](http://www.econ.uiuc.edu/~roger/courses/508/lectures/L18.pdf), University of Illinois, Economics 536, Lecture 18, Fall 2016, p. 1, opening model with one mean per group and independent Gaussian errors.
