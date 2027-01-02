# The band count of least totient preimages is a difference of two counts

Let $k \ge 1$ be a natural number and $x > 0$. For the [count](weighted-totient-counts.md) $N_k$ and the count $T_k(x) = \#\{v \text{ a totient value} : v \le x,\ \ell(v) \le kx\}$ of totient values $v$ by their least preimages, with $r(v) = \ell(v) / v$,

$$
N_k(x) = T_{k+1}(x) - T_k(x), \qquad
T_k(x) = \#\Bigl\{v \text{ a totient value} : v \le \min\Bigl(1, \frac{k}{r(v)}\Bigr) x\Bigr\} .
$$

So a totient value $v$ is counted by $N_k(x)$ exactly if $\min(1, k / r(v))\, x < v \le \min(1, (k+1) / r(v))\, x$. If $k v < \ell(v)$ for no totient value $v$, then $N_k(x) = 0$ for every $x$.

## Depends on

- [Totients with least preimages in a moving band](weighted-totient-counts.md)

## Expansion

A good expansion proves the two equalities by comparing the conditions on a single $v$.

## Sources

- ATLAS, [Totients with least preimages in a moving band](weighted-totient-counts.md), for the definitions only. The main result is derived here.
