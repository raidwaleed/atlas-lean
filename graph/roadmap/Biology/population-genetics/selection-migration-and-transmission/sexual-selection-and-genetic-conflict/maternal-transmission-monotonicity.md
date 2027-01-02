# Strict monotonicity of the maternal-transmission map

Let $F$ be the maternal-transmission map with reproductive weights
$w_I,w_U>0$ of infected and uninfected mothers and transmission failure
probability $0\le\mu<1$, that is,

$$
F(c)=\frac{(1-\mu)w_Ic}{w_Ic+w_U(1-c)}\qquad (0\le c\le 1).
$$

The map is strictly increasing on $[0,1]$: if $0\le x < y\le 1$, then
$F(x) < F(y)$. In other words, for fixed parameters a higher female
infection frequency in one generation gives a higher one in the next,
whatever the relation between $w_I$ and $w_U$.

## Depends on

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)

## Proof depends on

- [Frequency bounds and endpoints under maternal transmission](maternal-transmission-bounds.md)
- [A ratio of affine functions with positive determinant is strictly increasing](../../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/ordered-fields-and-semifields/strict-mono-on-affine-ratio.md)

## Sources

- The [maternal-transmission model](maternal-transmission-map.md) defines
  the update rule. The strict monotonicity is derived here.
