# Restart count

Let the number of actions $n$ be any nonnegative integer and the target
$\varepsilon$ any real number. Write $S$ for the [number of levels](num-levels.md)
and $H$ for the [block size](block-size.md), the least nonnegative integer at
least $4(\ln n)2^{2S}$, with $\ln 0 = 0$.

The zero-based thread index $k \in \{0,\ldots,2^S-1\}$ corresponds to the
source's [one-based level](thread-level.md) $q = k+1$. The restart count is
the natural-number quotient of the [horizon](horizon.md) $T = H^{2^S}$ by the
[run length](run-length.md) $R = H^q = H^{k+1}$. For $H > 0$ this counts
$\lfloor T/R\rfloor$ complete runs, including the first. For $H = 0$ both
$T$ and $R$ are zero, and the quotient is defined to be zero.
