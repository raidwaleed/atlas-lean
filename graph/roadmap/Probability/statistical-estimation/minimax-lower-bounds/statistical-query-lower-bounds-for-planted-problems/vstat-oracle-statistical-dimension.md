# Statistical dimension with average correlation

Let $D$ be a probability measure on a measurable space $\mathcal{X}$, let $\gamma \in \mathbb{R}$, and let $\mathcal{H}$ be a nonempty finite set, with $|\mathcal{H}|$ members, of probability measures $D'$ on $\mathcal{X}$ that are absolutely continuous with respect to $D$ and whose densities $\tfrac{dD'}{dD}$ satisfy $\tfrac{dD'}{dD} - 1 \in L^2(D)$. The set $\mathcal{H}$ may contain $D$. For a nonempty $\mathcal{H}' \subseteq \mathcal{H}$ let $\rho(\mathcal{H}', D)$ be its [average pairwise correlation](average-pairwise-correlation.md) relative to $D$.

A positive integer $d$ is called *admissible* when every $\mathcal{H}' \subseteq \mathcal{H}$ with $|\mathcal{H}'| \ge |\mathcal{H}|/d$ has $\rho(\mathcal{H}', D) \le \gamma$; such an $\mathcal{H}'$ is nonempty, as $|\mathcal{H}|/d > 0$. The **statistical dimension** of $\mathcal{H}$ relative to $D$ with average correlation $\gamma$, written $\mathrm{SDA}(\mathcal{H}, D, \gamma)$, is the supremum in $\mathbb{N} \cup \{\infty\}$ of the admissible $d$. It is the largest admissible $d$ when there is one, $\infty$ when every positive integer is admissible, and $0$ when no positive integer is admissible. In particular, it is $0$ exactly when $\rho(\mathcal{H}, D) > \gamma$.

See [Statistical dimension with average correlation of a decision problem](statistical-dimension-of-a-decision-problem.md) for the dimension of a decision problem, and [VSTAT oracle](vstat-oracle.md) for the oracle.

## Sources

- V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala, Y. Xiao, "Statistical Algorithms and a Lower Bound for Detecting Planted Cliques", Journal of the ACM 64 (2017), arXiv:1201.1214.
