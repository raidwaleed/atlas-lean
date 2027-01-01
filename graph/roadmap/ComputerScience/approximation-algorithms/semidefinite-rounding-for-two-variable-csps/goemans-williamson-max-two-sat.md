# Goemans-Williamson rounding for MAX-2SAT

Let $v_0, \dots, v_n$ be unit vectors that are $\varepsilon$-optimal for the MAX-2SAT relaxation of a weighted 2-CNF formula $\varphi$. Draw a standard Gaussian vector $g$ and set $x_i$ true iff $\mathrm{sign}\langle g, v_i \rangle = \mathrm{sign}\langle g, v_0\rangle$. Then the expected satisfied weight is at least $\alpha_{GW}(Z_{\mathrm{SDP}} - \varepsilon) \ge \alpha_{GW} \cdot \mathrm{OPT}(\varphi) - \alpha_{GW}\varepsilon$, where $\alpha_{GW} = \min_{0 < \theta \le \pi} \frac{2}{\pi}\frac{\theta}{1 - \cos\theta} > 0.87856$. The bound applies verbatim to counts of satisfied clauses of an unweighted 2-CNF instance.

## Proof sketch

Represent a negated literal by the negative vector. A two-literal clause scores half the sum of the two agreements with $v_0$ and the disagreement between literals. For nonnegative weights it suffices by linearity to compare each term: the random hyperplane separates $v_i, v_j$ with probability $\theta_{ij}/\pi$ for their angle $\theta_{ij}$, and $\theta/\pi \ge \alpha_{GW}\frac{1 - \cos\theta}{2}$, $1 - \theta/\pi \ge \alpha_{GW}\frac{1 + \cos\theta}{2}$.

## Sources

- M. X. Goemans and D. P. Williamson, "Improved Approximation Algorithms for Maximum Cut and Satisfiability Problems Using Semidefinite Programming", Journal of the ACM 42(6), 1995.
