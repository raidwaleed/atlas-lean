# Derivative of the maternal-transmission map

Let $F$ be the maternal-transmission map with reproductive weights
$w_I,w_U>0$ of infected and uninfected mothers and transmission failure
probability $0\le\mu<1$. Set $A=(1-\mu)w_I$ and $B=w_I-w_U$, so that
$F(c)=Ac/(w_U+Bc)$ on $[0,1]$. For every $c\in[0,1]$, including the
endpoints, this rational formula, as a function of a real variable, has
derivative

$$
F'(c)=\frac{Aw_U}{(w_U+Bc)^2}.
$$

In particular, zero is a fixed point of $F$ with multiplier
$F'(0)=A/w_U$: to first order, one generation multiplies a small
infection frequency by this factor.

## Depends on

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)
- [A derivative vector at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Frequency bounds and endpoints under maternal transmission](maternal-transmission-bounds.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of a pointwise reciprocal](../../../../Physics/physical-cosmology/binary-pulsar-timing/derivative-of-a-pointwise-reciprocal.md)

## Sources

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)
  defines the update rule. The formula for its derivative is derived here.
