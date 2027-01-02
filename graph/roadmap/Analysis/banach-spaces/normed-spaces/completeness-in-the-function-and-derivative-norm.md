# Completeness in the function-and-derivative norm on an interval

On a compact interval $I=[a,b]$ with $a<b$, give the complex vector space $C^1(I)$ the norm

$$N(f)=\max_{x\in I}|f(x)|+\max_{x\in I}|f'(x)|.$$

Then $C^1(I)$ is a Banach space. The derivative extends continuously to the endpoints, where it is the corresponding one-sided derivative. Thus for any $N$-Cauchy sequence of functions, the uniform limit of their derivatives is the derivative of their uniform limit.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the independent variable is real; the complex values have their usual absolute value norm.
- [Normed vector space](normed-space.md): the sum is homogeneous and satisfies the triangle inequality because each maximum does; definiteness follows already from the function term.
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md): for a norm metric, completeness means that every Cauchy sequence converges in that metric.

## Proof depends on

- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the moduli of $f$ and its continuous derivative attain finite maxima on $I$.
- [Limits of $C^1$ functions with uniformly Cauchy derivatives on an interval](../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/limits-of-c1-functions-with-uniformly-cauchy-derivatives.md): let $(f_n)$ be $N$-Cauchy. Since $|\operatorname{Re}z|\le|z|$ and $|\operatorname{Im}z|\le|z|$, the real parts and the imaginary parts of the $f_n$ satisfy the hypotheses. Their limits $u$ and $v$ give $f=u+iv\in C^1(I)$ with $f_n\to f$ and $f_n^\prime\to f^\prime$ uniformly on $I$, that is, $N(f_n-f)\to0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=42), AMS Graduate Studies in Mathematics 157 (2014), §0.5. Completeness for the sum of the two maxima is posed as an exercise in Problem 0.29, printed p. 30. See §0.2 for the maximum norm on continuous functions, (0.19), p. 14.
