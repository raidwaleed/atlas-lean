# A Poisson mutation load stays Poisson in an asexual population

**Model.** In an infinite asexual population with discrete generations, an individual with $k$ deleterious mutations has [fitness](fitness.md) $(1-s)^k$, where $0<s<1$. In [one generation](generation.md), individuals leave offspring in proportion to their fitness. Each offspring inherits the mutations of its parent and acquires a Poisson distributed number of new ones with mean $U\ge0$, independent of the inherited number. Mutations are never lost. Let $K_t$ be the number of mutations of a random individual in generation $t$, counted after mutation and before selection.

**Theorem.** Suppose that $K_0$ has the [Poisson law](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md) with mean $\lambda\ge0$. Then for every $t\ge0$, $K_t$ has the Poisson law with mean

$$
\lambda_t=\frac Us+(1-s)^t\Bigl(\lambda-\frac Us\Bigr),
$$

and the mean fitness in generation $t$ is $\mathbb E\bigl[(1-s)^{K_t}\bigr]=e^{-s\lambda_t}$.

The means satisfy $\lambda_0=\lambda$ and $\lambda_{t+1}=(1-s)\lambda_t+U$, the [linear recursion](lin-step.md) of mutation and selection. The Poisson law with mean $0$ is the [point mass at $0$](../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/poisson-measure-zero.md). So the theorem covers a population that starts without mutations ($\lambda=0$) and one that acquires none ($U=0$). For $U>0$ and $\lambda=U/s$ the law is the same in every generation, which is the [Poisson equilibrium](poisson-equilibrium-of-asexual-mutation-selection-balance.md).

## Depends on

- [Fitness](fitness.md)
- [One generation of selection and Poisson mutation](generation.md)
- [Poisson law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Proof depends on

- [Finite sums of independent Poisson variables are Poisson](../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/poisson-distribution/has-law-sum-poisson-measure.md): for the inherited and the new mutations
- [Closed-form orbit of the linear mutation–selection recursion](lin-step-iterate.md): for the means

## Expansion

- Establish the theorem in Lean or locate a settling source for it.

## Sources

- The theorem is derived here, for the model of its linked pages.
