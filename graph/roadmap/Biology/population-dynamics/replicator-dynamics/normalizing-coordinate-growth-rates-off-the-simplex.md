# Normalizing coordinate growth rates off the simplex

Let $n\ge 1$ be an integer. Write

$$
H=\left\{x\in\mathbb R^n:\sum_{i=1}^n x_i=1\right\},\qquad
\Delta=\{x\in H:x_i\ge 0\text{ for every }i\}.
$$

Let $U$ be an open subset of $H$ containing $\Delta$. For a function $g:U\to\mathbb R^n$, define its normalization $h$ by

$$
h_i(x)=g_i(x)-\sum_{j=1}^n x_j g_j(x)\qquad (x\in U,\ 1\le i\le n).
$$

Suppose $g$ is continuously differentiable in affine coordinates on $H$ and $\sum_i x_i g_i(x)=0$ for every $x\in\Delta$. Then $h$ is continuously differentiable on $U$ and agrees with $g$ on $\Delta$. Throughout $U$, including outside the simplex, it satisfies

$$
\sum_i x_i h_i(x)=0,\qquad h_i(x)-h_j(x)=g_i(x)-g_j(x)\quad(1\le i,j\le n).
$$

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Scalar multiplication of continuously differentiable maps on sets](../../../Analysis/calculus-in-normed-spaces/smooth-maps/scalar-multiplication-on-sets.md)

## Sources

The normalization result is derived here. The reference gives context for the growth-rate convention.

- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40 (2003), 479–519, Sec. 3.2 (not read; unverified), <https://doi.org/10.1090/S0273-0979-03-00988-1>.
