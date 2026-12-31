# Interval and real-line tests for the Wright–Fisher generator

Let $\sigma\in\mathbb R$. Use $C^2([0,1])$ for functions with continuous derivatives through
order two up to the endpoints, with one-sided derivatives there. Every such $f$ has a
$C^2(\mathbb R)$ extension $F$, and the value

$$
L_\sigma f(x)=x(1-x)\left(\tfrac12 F''(x)+\sigma F'(x)\right),\qquad 0\le x\le 1,
$$

is independent of the extension. Both $f$ and $L_\sigma f$ are bounded on the interval.

Let $X$ be a continuous $[0,1]$-valued process on a filtered probability space with
$X_0$ of law $\mu$. For the same filtration, the following are equivalent:

1. $X$ solves the $(A,\mu)$ martingale problem on $[0,1]$ for
   $A=\{(f,L_\sigma f):f\in C^2([0,1])\}$.
2. Viewed as a real process, $X$ solves the Wright–Fisher martingale problem: it is
   adapted and for every $F\in C^2(\mathbb R)$ the process

    $$
    F(X_t)-F(X_0)-\int_0^t X_s(1-X_s)\left(\tfrac12 F''(X_s)+\sigma F'(X_s)\right)\,ds
    $$

   is a martingale.

Only the test functions are extended. They need not be bounded on the real line.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Martingale problem for the Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Backward generator of the Wright–Fisher diffusion with selection](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Time integrals along adapted right-continuous metric-space paths](time-integrals-along-adapted-right-continuous-metric-space-paths.md)

## Expansion

Separate existence of the extension from agreement of the generators and of the two
families of compensated processes.

## Sources

The extension and equivalence are derived here from the linked generator and solution definitions.
