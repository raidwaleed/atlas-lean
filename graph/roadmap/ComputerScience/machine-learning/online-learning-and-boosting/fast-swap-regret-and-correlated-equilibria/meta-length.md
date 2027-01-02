# Meta-day length

Let the number of actions $n$ be any nonnegative integer and the target
$\varepsilon$ any real number. Write $S$ for the [number of levels](num-levels.md)
and $H$ for the [block size](block-size.md), the least nonnegative integer at
least $4(\ln n)2^{2S}$, with $\ln 0 = 0$.

The zero-based thread index $k \in \{0,\ldots,2^S-1\}$ corresponds to the
source's [one-based level](thread-level.md) $q = k+1$. The meta-day length is
$H^k = H^{q-1}$. For $H > 0$, this is the number of consecutive days of a run
grouped into one meta-day. For $H = 0$, the length is $1$ at $k = 0$ by the
convention $0^0 = 1$, and $0$ at every higher index.
