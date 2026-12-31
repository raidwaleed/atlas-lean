# Unknown series of a boundary-value problem

Let $d\ge1$, let $E\subset\mathbb Z^d$ be a finite set of shifts with [valley](valley-of-a-finite-set-of-shifts.md) $\boldsymbol p$, let $(c_{\boldsymbol s})_{\boldsymbol s\in E}$ be complex constants, let $B\subseteq\mathbb N^d$ with complement $Z=\mathbb N^d\setminus B$, and let $(a_{\boldsymbol r})_{\boldsymbol r\in\mathbb N^d}$ be an array of complex numbers, for example a solution of a [boundary-value problem](kernel-boundary-value-problem.md). Write $\boldsymbol z^{\boldsymbol t}=z_1^{t_1}\cdots z_d^{t_d}$ for $\boldsymbol t\in\mathbb Z^d$. The **unknown series** is the formal power series

$$U(\boldsymbol z)=\sum_{\boldsymbol r\in\mathbb Z^d\setminus Z}\ \sum_{\substack{\boldsymbol s\in E\\ \boldsymbol r-\boldsymbol s\in Z}}c_{\boldsymbol s}\,a_{\boldsymbol r-\boldsymbol s}\,\boldsymbol z^{\boldsymbol r-\boldsymbol p}\in\mathbb C[[z_1,\dots,z_d]].$$

The index $\boldsymbol r$ runs over $B$ and over the lattice points with a negative coordinate. If the inner sum has a term, then $\boldsymbol r-\boldsymbol p$ has nonnegative coordinates.

See [Known series of a boundary-value problem](known-series.md).

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, (2.6) and the definitions of $F_Z$, $F_B$, $K$ and $U$, printed pp. 50–51, for the boundary setup with nonzero valley. The extension of that setup to zero valley is introduced here. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
