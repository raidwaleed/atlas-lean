# Simplex invariance for smooth coordinate growth fields

Let $n\ge 1$ and put

$$
H=\left\{x\in\mathbb R^n:\sum_{i=1}^n x_i=1\right\},\qquad
\Delta=\{x\in H:x_i\ge 0\text{ for all }i\}.
$$

Let $U$ be open in $H$ and contain $\Delta$. Suppose $g:U\to\mathbb R^n$ is continuously differentiable in affine coordinates on $H$ and

$$
\sum_{i=1}^n x_i g_i(x)=0\qquad(x\in U).
$$

For every $x_0\in\Delta$ the initial value problem

$$
\dot x_i(t)=x_i(t)g_i(x(t))\quad(1\le i\le n),\qquad x(0)=x_0
$$

has a unique solution $x:[0,\infty)\to U$, with the derivative at zero taken from the right.
It stays in $\Delta$ and preserves its initial support at every finite time:

$$
\{i:x_i(t)>0\}=\{i:(x_0)_i>0\}\qquad(t\ge 0).
$$

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [An integral curve on a set of times](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/integral-curves-of-time-dependent-vector-fields/an-integral-curve-on-a-set-of-times.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Uniqueness for scalar linear equations through an integrating factor](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

The existence, uniqueness and support statements are derived here. The following reference gives the growth-rate convention for payoff-monotonic dynamics.

- J. Hofbauer, *Deterministic evolutionary game dynamics*, in *Evolutionary Game Dynamics*, Proc. Sympos. Appl. Math. 69, Amer. Math. Soc., 2011, 61–79, Section 4, (4.2)–(4.3), p. 72 (not read; unverified), <https://doi.org/10.1090/psapm/069/2882634>.
