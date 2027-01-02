# Subtracting a row-normalized Gaussian variance profile

Let $N\ge2$, $\beta\in\{1,2\}$ and $c,C>0$. Suppose a symmetric $N\times N$ array $v_{ij}$ has row sums one and $c\le Nv_{ij}\le C$. Define

$$
a_N=\frac{N}{N+2/\beta-1},\qquad d_{ij}=\frac{a_N}{N}\begin{cases}2/\beta&i=j,\\1&i\ne j.\end{cases}
$$

For $0<s<\min(1/2,c/4)$ the array $u_{ij}=(v_{ij}-sd_{ij})/(1-s)$ has row sums one and $c/2\le Nu_{ij}\le 2C$. The array $d$ is the entry variance profile of $\sqrt{a_N}$ times a GOE or GUE matrix with off-diagonal variance $1/N$ and diagonal variance $2/(\beta N)$. For a centered complex entry, variance means the expectation of its squared modulus.

## Depends on

- [Variance of a real random variable](../../../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [Expected value of a random variable](../../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md), for the variances of the entries only.

## Proof depends on

- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Expansion

Scaling multiplies every entry variance by $a_N$. In the complex case add the two coordinate variances. Sum one diagonal term and $N-1$ off-diagonal terms before subtracting the two profiles. Bound $Nd_{ij}$ by two, including the real diagonal.

## Sources

- The statement and argument are derived here.
