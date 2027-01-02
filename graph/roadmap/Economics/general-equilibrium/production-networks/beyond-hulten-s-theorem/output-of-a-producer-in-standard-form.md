# Output of a producer in a CES economy in standard form

In a [CES economy in standard form](nested-ces-economy-in-standard-form.md) with producers $0, \dots, N$, factors $N+1, \dots, N+F$, input-output parameters $\omega_{ij}$, elasticities of substitution $\theta_i$ and normalizing constants $\bar y_i$ and $\bar x_{ij}$, let $A_i \in \mathbb{R}$ be the *Hicks-neutral technology* of a producer $i$. The *output* of $i$ from the inputs $x_{i1}, \dots, x_{i,N+F} \in \mathbb{R}$ is

$$y_i = \bar y_i\, A_i \Bigl(\sum_{j=1}^{N+F} \omega_{ij} \Bigl(\frac{x_{ij}}{\bar x_{ij}}\Bigr)^{\frac{\theta_i - 1}{\theta_i}}\Bigr)^{\frac{\theta_i}{\theta_i - 1}}.$$

Since $\bar y_i \ne 0$, this is the same as

$$\frac{y_i}{\bar y_i} = A_i \Bigl(\sum_{j=1}^{N+F} \omega_{ij} \Bigl(\frac{x_{ij}}{\bar x_{ij}}\Bigr)^{\frac{\theta_i - 1}{\theta_i}}\Bigr)^{\frac{\theta_i}{\theta_i - 1}}.$$

The formula is used for all real inputs, with these conventions: a quotient with denominator $0$ is $0$; for $s \ne 0$, $0^s = 0$, also when $s < 0$; and $z^s = |z|^s \cos(\pi s)$ for $z < 0$. Neither exponent in the formula is $0$. So if $x_{ij} = 0$, the term of the input $j$ is $0$, also when $\theta_i < 1$.

See [Feasible allocation of a CES economy in standard form](feasible-allocation-in-standard-form.md) for the use of this output in an allocation.

## Remarks

The source's claims beyond the statement above.

- The Cobb–Douglas case, $y_i = \bar y_i A_i \prod_{j=1}^{N+F} (x_{ij}/\bar x_{ij})^{\omega_{ij}}$ with $0^0 = 1$, is the limit of the formula as $\theta_i \to 1$, if the constants $\bar x_{ij}$ are positive, the inputs are nonnegative and every input with $\omega_{ij} > 0$ is positive.
- If the constants $\bar x_{ij}$ are positive, the inputs are nonnegative and some input with $\omega_{ij} > 0$ is $0$, the Cobb–Douglas value is $0$, and the formula tends to it as $\theta_i \downarrow 1$ (derived here), since the sum tends to a number less than $1$ and the outer exponent to $+\infty$.
- Let $\theta_i < 1$, let the constants $\bar x_{ij}$ be positive and the inputs nonnegative, and let some input with $\omega_{ij} > 0$ be $0$. The value of the formula there is only a convention of this page: the output tends to $0$ when the zero inputs with $\omega_{ij} > 0$ are approached from positive values, with the other inputs fixed. With this limit $0$ in the place of the conventional value, the Cobb–Douglas case is the limit also as $\theta_i \uparrow 1$. If some other input with $\omega_{ij} > 0$ is positive and $A_i \ne 0$, the formula gives a value other than $0$, so an equilibrium analysis that takes the limit $0$ as the output then uses another production rule.

This is not part of the definition.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
