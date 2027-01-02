# Meta-day aggregated losses

Let the number of actions $n$ be any nonnegative integer and the target
$\varepsilon$ any real number. Write $S$ for the [number of levels](num-levels.md)
and $H$ for the [block size](block-size.md), the least nonnegative integer at
least $4(\ln n)2^{2S}$, with $\ln 0 = 0$. The [horizon](horizon.md) is $T = H^{2^S}$.

The zero-based thread index $k \in \{0,\ldots,2^S-1\}$ corresponds to the
source's [one-based level](thread-level.md) $q = k+1$. Write $R = H^q = H^{k+1}$
for its [run length](run-length.md) and $M = H^{q-1} = H^k$ for its
[meta-day length](meta-length.md).

Let $B$ be any real number and assign an arbitrary real reward $r(t,a)$ to
each pair of integer indices $0 \le t < T$ (day) and $0 \le a < n$ (action).
For each action $a$ and nonnegative integer day $t$, the [daily loss](day-loss.md)
$D(t,a)$ is $B-r(t,a)$ if $t < T$ and zero otherwise.

For any nonnegative integers $\ell$ and $j$ indexing runs and meta-days from
zero, the aggregate loss vector has one entry per action, given by the sum
over integer offsets $d$:

$$
L_{\ell,j}(a) = \sum_{0 \le d < M} D(\ell R + jM + d,a).
$$

The same formula applies even for $j \ge H$ or $\ell R + jM \ge T$.
In particular, if $H = 0$ then $T = R = 0$ and each entry is zero: a single
zero term for $k = 0$ ($M = 0^0 = 1$), or an empty sum for $k > 0$ ($M = 0$).
For $n = 0$ the vector has no entries.
