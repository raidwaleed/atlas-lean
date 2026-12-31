# Known series of a boundary-value problem

Let $d\ge1$, let $E\subset\mathbb Z^d$ be a finite set of shifts with [valley](valley-of-a-finite-set-of-shifts.md) $\boldsymbol p$, let $(c_{\boldsymbol s})_{\boldsymbol s\in E}$ be complex constants, let $B\subseteq\mathbb N^d$ with complement $Z=\mathbb N^d\setminus B$, and let $(b_{\boldsymbol r})_{\boldsymbol r\in B}$ be complex numbers, for example the boundary values of a [boundary-value problem](kernel-boundary-value-problem.md). Write $\boldsymbol z^{\boldsymbol t}=z_1^{t_1}\cdots z_d^{t_d}$ for $\boldsymbol t\in\mathbb Z^d$. The **known series** is the formal power series

$$K(\boldsymbol z)=\sum_{\boldsymbol r\in Z}\ \sum_{\substack{\boldsymbol s\in E\\ \boldsymbol r-\boldsymbol s\in B}}c_{\boldsymbol s}\,b_{\boldsymbol r-\boldsymbol s}\,\boldsymbol z^{\boldsymbol r-\boldsymbol p}\in\mathbb C[[z_1,\dots,z_d]].$$

See [Unknown series of a boundary-value problem](unknown-series.md).

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, (2.6) and the definitions of $F_Z$, $F_B$, $K$ and $U$, printed pp. 50–51, for the boundary setup with nonzero valley. The extension of that setup to zero valley is introduced here. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
