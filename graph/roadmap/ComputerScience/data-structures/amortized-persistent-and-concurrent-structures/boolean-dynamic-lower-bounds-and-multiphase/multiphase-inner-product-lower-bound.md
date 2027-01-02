# Ko's $\Omega((\log n / \log\log n)^2)$ lower bound for the multiphase problem

Let $f$ be inner product over $\mathbb{F}_2$ and let $k = n^{1 + \Omega(1)}$. Every cell-probe structure for the multiphase problem for $f$ with $w$-bit cells, $w = (\log n)^{O(1)}$, and update time $t_u = n^{o(1)}$, with $t_u w \ge 2$, satisfies $t_{tot} \ge \Omega\!\left(\left(\frac{\log n}{\log(t_u w)}\right)^{2}\right)$, where $t_{tot}$ is the largest number of probes that a query makes; in particular $\max\{t_u, t_{tot}\} \ge \Omega\big((\log n / \log\log n)^2\big)$ (Theorem 1.1). This last bound holds without $t_u w \ge 2$: apply the first one with $\max\{t_u, 2\}$ in place of $t_u$. The bound on $t_{tot}$ also holds without $t_u w \ge 2$ if $t_u > 0$ and $|\log(t_u w)| \ge \varepsilon$ for a fixed $\varepsilon > 0$, where the constant may depend on $\varepsilon$: apply the first one with $\max\{t_u, 2/w\}$ in place of $t_u$. The same holds for every function $f$ that is hard in the sense of Ko's Definition B.1, small discrepancy under product distributions with large min-entropy (Theorem B.3). Some bound on $w$ is needed: with $w \ge n$ each vector fits in one cell.

## Proof sketch

Ko introduces a $2.5$-round *multiphase communication game* that augments the usual one-way simulation of a data structure with a verification round in which Bob checks that Alice's claimed simulation of the query's probes is consistent with the actual memory. Verification removes the need for the peak-to-average machinery that limited earlier one-way arguments to $\lg^{1.5} n$. The bits of $y$ are split into $\ell = \Theta(\log n/\log(t_u w))$ geometrically shrinking epochs (Fredman–Saks chronogram), and a simulation theorem converts the small discrepancy of inner product into a lower bound $\Omega(\log n/\log(t_u w))$ on the expected number of probes to cells last written in an epoch, for each of $\Omega(\ell)$ epochs and under one suitable distribution of the inputs and the query; summing over these epochs bounds the expected total, and so the largest number of probes, and gives the square.

## Depends on

- [Ko's single-bit normalization of the multiphase problem](ko-multiphase-normalization.md)
- [Amortized update and query cost of a dynamic cell-probe structure](../dynamic-information-transfer-lower-bounds/amortized-cell-probe-costs.md)

## Proof depends on

- [Distributional communication complexity](../../../../TheoryOfComputation/communication-complexity/randomized-and-distributional-communication/randomized-communication-protocols/dist-complexity.md)

## Sources

- Young Kun Ko, "An Omega((log n / log log n)^2) Cell-Probe Lower Bound for Dynamic Boolean Data Structures", FOCS (2026), arXiv:2603.25914.
