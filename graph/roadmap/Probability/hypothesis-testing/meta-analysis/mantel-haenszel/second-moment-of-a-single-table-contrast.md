# Second moment of a single-table contrast

Consider one table under the fixed-margin conditional law, with integer
total $T\ge2$, case count $N$ and exposed count $M$ in $\{0,\ldots,T\}$,
and odds ratio $\psi>0$. Write $A$ for the exposed-case count and put
$B=N-A$, $C=M-A$, $D=T-N-M+A$. Define $F=AD-\psi BC$.
Then

$$
\mathbb E[F^2]\le \psi\max(1,\psi)\,T\,\mathbb E[BC].
$$

The estimate does not require positive margins.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Shifting the exposed-case count by one](shifting-the-exposed-case-count-by-one.md): test with $g(a)=a(T-N-M+a)-\psi(N-a)(M-a)$.
- [Additivity of expectation on a finite type](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-add.md): separate the two terms in the contrast times the test function.
- [Homogeneity of expectation on a finite type](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-const-mul.md): move constant factors outside the expectation.
- [Monotonicity of expectation](../../../distributions/discrete/expectation-under-a-probability-mass-function/expect-le-expect.md): compare the increment on $BC>0$ with $T\max(1,\psi)$ before averaging over feasible tables.

## Expansion

Formalize the increment estimate on $BC>0$ separately from the upper
endpoint where the factor $BC$ is zero.

## Sources

Derived from the one-step shift identity.
